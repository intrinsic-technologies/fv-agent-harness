import Kernel.Proofs.NicAdminMacWriteRxCheck
import Kernel.Proofs.SysTransitionTrapOrigin

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.NanoTime.Sys (WithControl)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {n i : Nat} {b c : PlatformState} {D : Addr → Prop} {J : Addr → UInt8 → Prop}
  {Kc : Check} {I : Resume.Post} {Q : View → Prop} {x : View}

def CodeCursorXK (D : Addr → Prop) (J : Addr → UInt8 → Prop) (w : InitialWorld)
    (e : PlatformEnv) (sig : SignalSchedule) (Kc : Check) (start : PlatformState)
    (I : Resume.Post) (Q : View → Prop) : Resume.Assertion Nat :=
  fun n i b => CodeCursorX D J w e sig Kc start I Q n i b ∧ Direct.SysTransition.kernelCode b.cpu.CS

theorem codeNormalXK {start : PlatformState} (safe : Direct.HighCert.Protects w J)
    (policy : HighCert.Policy e sig (HighCert.TrapSecure D J w e sig) D I) :
    Resume.Normal e sig (CodeCheck D J w e sig (WithRx Kc)) (Resume.Eligible sig)
      (CodeCursorXK D J w e sig Kc start I Q) (fun n m => n = m+1) (fun n => n = 0) := by
  rintro n i b ⟨⟨h,seg,prior,data,cache,back,inv,x,proof,hx,fr⟩,code⟩ more blocked
  cases proof with
  | done => exact (more rfl).elim
  | @step n x _ pc op site pub skip rx kc ip guard cont =>
    have raised := h.raise (sig i)
    have clear : ¬ Resume.Pending (raiseSignal (sig i) b) :=
      fun p => blocked ⟨p,raised.free,raised.run.movss⟩
    obtain ⟨c,o,step,post,carry⟩ := HighCert.trapOrdinary h clear site ip hx guard
    have live := step.live safe pub
    obtain ⟨inv',rel,frame⟩ := step.result live policy inv fr
    have trace : HighCert.TrapSecure D J w e sig i b c o := .issue step live
    have atSite : b.cpu.RIP = pc := hx.pc.trans ip
    have control : RunControl b := ⟨fun _ => by rw [atSite]; exact site.bytes.1,h.masked⟩
    have safeB : RxEdge i b c o := by
      rcases rx with ne | out
      · exact .inl fun hit => ne (atSite.symm.trans hit)
      · refine .inr ?_
        have r : b.cpu.GPR = x.regs := hx.regs
        change StackCopy.RxOutAt b.cpu.GPR[2]
        rw [r]
        exact out
    exact ⟨n,c,o,rfl,trace.edge,
      ⟨⟨⟨trace,control⟩,kc step,safeB⟩,fun hit => skip (atSite.symm.trans hit)⟩,
      ⟨⟨post,step.segments seg,prior.trans step.kept,data.trans step.data,
        cache.trans step.caches,fun p hp => trace.present p (back p hp),inv',_,
        cont (reading e sig op i b) step.recorded,rel,frame⟩,
        by rw [step.cacheEq.1]; exact code⟩,carry⟩

theorem codePausesXK {start : PlatformState} (handler : Trap.Handler w e sig)
    (policy : HighCert.Policy e sig (HighCert.TrapSecure D J w e sig) D I)
    (pause : ∀ {k a c o}, Trap.Interruption w e sig k a c o → Kc k a c o) :
    Resume.Pauses e sig (CodeCheck D J w e sig (WithRx Kc)) (Resume.Eligible sig)
      (CodeCursorXK D J w e sig Kc start I Q) (fun n => n = 0) := by
  rintro n i b ⟨⟨h,seg,prior,data,cache,back,inv,x,proof,hx,fr⟩,_⟩ more go
  have ip : inText b.cpu.RIP ∧ Registry.PC.skip b ∧
      (b.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc ∨ StackCopy.RxOutAt (regRdx b.cpu)) := by
    cases proof with
    | done => exact (more rfl).elim
    | @step _ _ _ pc _ site _ skip rx _ hpc _ _ =>
      have eq : b.cpu.RIP = pc := hx.pc.trans hpc
      refine ⟨?_,fun hit => skip (eq.symm.trans hit),?_⟩
      · rw [eq]
        exact site.bytes.1
      · rcases rx with ne | out
        · exact .inl fun hit => ne (eq.symm.trans hit)
        · refine .inr ?_
          have r : b.cpu.GPR = _ := hx.regs
          change StackCopy.RxOutAt b.cpu.GPR[2]
          rw [r]
          exact out
  have before : RunControl b := ⟨fun _ => ip.1,h.masked⟩
  obtain ⟨_,d,c,o,r,p⟩ := handler h.toReady seg ip.1 go
  obtain ⟨post,keep,inv',res⟩ := HighCert.Guarded.trapResume p h policy inv
  have mid : d.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc := by
    rw [p.trip.delivery.rip]
    decide
  exact ⟨_,c,Registry.PC.detour p.trip ip.2.1
      ⟨⟨.pause (.enter p),before⟩,pause (.enter p),ip.2.2⟩
      ⟨⟨.pause (.leave p),FaultDispatch.Journal.mid p⟩,pause (.leave p),.inl mid⟩,
    ⟨⟨post,p.segments,prior.trans p.kept,data.trans p.data,cache.trans p.caches,
      fun q hq => keep _ (back q hq),inv',x,proof,hx.trans res,fr.trans p.trip.restore.frame⟩,
      .inl p.cs⟩,p.consumes⟩

theorem followCodeXK (proof : TrapCodeX D J w e sig Kc n x Q)
    (handler : Trap.Handler w e sig) (ready : HighCert.Ready w e b) (seg : Trap.Segments b)
    (same : HighCert.Matches D x (view b)) (fr : Frame (Resume.StableByte w) x.ram b.cpu.external)
    (safe : Direct.HighCert.Protects w J)
    (policy : HighCert.Policy e sig (HighCert.TrapSecure D J w e sig) D I) (inv : I i b)
    (pause : ∀ {k a c o}, Trap.Interruption w e sig k a c o → Kc k a c o)
    (kc : Direct.SysTransition.kernelCode b.cpu.CS) :
    Resume.PlanCost e sig (CodeCheck D J w e sig (WithRx Kc)) n i b
      (fun j c => (I j c ∧ HighCert.TrapResult D w e b Q c) ∧ Direct.SysTransition.kernelCode c.cpu.CS) := by
  have start : CodeCursorXK D J w e sig Kc b I Q n i b :=
    ⟨⟨ready,seg,.refl _,.refl _,.refl _,fun _ h => h,inv,x,proof,same,fr⟩,kc⟩
  refine .segment (Inv := CodeCursorXK D J w e sig Kc b I Q) (G := Resume.Eligible sig)
    (Next := fun n m => n = m+1) (Done := fun n => n = 0) start (codeNormalXK safe policy)
    (codePausesXK handler policy pause) id (fun step => step) (fun done => done) ?_
  rintro _ _ _ rfl ⟨⟨post,sc,kept,data,cache,back,inv',y,fin,rel,frame⟩,kc'⟩
  cases fin with
  | done result => exact ⟨⟨inv',post,sc,kept,data,cache,back,y,result,rel,frame⟩,kc'⟩

variable {a : PlatformState} {C : Prop} {i' : Fin 16} {s ret : Addr} {j : Nat}

theorem writeTrapPlanXK (he : EnvValid c6iMetalLayout e) (hw : valid w)
    (Ci : C → i' ≠ 0) (src : DwordCompare.Write.Source w i' s ret (view a))
    (ready : HighCert.Ready w e a) (seg : Trap.Segments a)
    (kc : Direct.SysTransition.kernelCode a.cpu.CS) :
    ∃ n, 0 < n ∧ Resume.PlanCost e sig (CodeCheck (fun _ => False) (HighCopy.PoolLog w) w e sig
        (WithRx (WithRows (TameKcR C (NonRow PhysKeep) e sig) w e sig j a))) n j a (fun _ c =>
      HighCert.TrapResult (fun _ => False) w e a (DwordCompare.Write.RawPost w (view a) i' s ret) c ∧
        Direct.SysTransition.kernelCode c.cpu.CS) := by
  obtain ⟨n,pos,t⟩ := assembleWriteX (e := e) (sig := sig) src PhysKeep.writeAvoid
    (sys_writeX (C := C) hw Ci src)
  refine ⟨n,pos,Resume.PlanCost.map ((followCodeXK (i := j) t (Trap.handler he)
    ready seg (.refl _) (.refl _) (HighCopy.PoolLog.protects hw) Direct.HighCert.Policy.none trivial
    (fun p => .inl (TameKcR.pause p (fun _ hp => PhysKeep.nmi hp))) kc).weaken
      fun h => ⟨h.1.2,h.2⟩) ?_⟩
  intro _ _ _ _ _ h
  exact ⟨⟨h.1.1,⟨PhysKeep.writeRows hw h.1.1.1 h.1.2.1,h.1.2.2⟩⟩,h.2⟩

end Kernel.Proofs.Direct.SlotModel.SysTransition
