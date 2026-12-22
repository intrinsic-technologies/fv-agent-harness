import Kernel.Proofs.UserCopyTrackTrap
import Kernel.Proofs.SysTransitionTrapOrigin
import Kernel.Proofs.UserCopyCallerCost

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.StackCopy
open X86 X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Execution
set_option autoImplicit false

structure Certifies (test : CopyGuard.Caller.Test) (P : View → Prop) (H : PlatformState → Prop)
    (w : InitialWorld) (D : Addr → Prop) (e : PlatformEnv) (sig : SignalSchedule) : Prop where
  other : ∀ {k : Nat} {a : PlatformState}, awayEntries a.cpu.RIP = true → test e sig k a
  entry : ∀ {k a x}, P x → HighCert.Ready w e a → Direct.HighCert.Matches D x (view a) →
    Frame (Resume.StableByte w) x.ram a.cpu.external → H a →
    a.cpu.RIP ≠ FsRun.lm.blockedRetryPc → test e sig k a

theorem Certifies.apply {test : CopyGuard.Caller.Test} {P : View → Prop}
    {H : PlatformState → Prop} {w : InitialWorld} {D : Addr → Prop}
    {e : PlatformEnv} {sig : SignalSchedule} {k : Nat} {a : PlatformState} {x : View}
    (f : Certifies test P H w D e sig) (site : CopySite P x)
    (ready : HighCert.Ready w e a) (same : Direct.HighCert.Matches D x (view a))
    (fr : Frame (Resume.StableByte w) x.ram a.cpu.external) (state : H a) :
    test e sig k a := by
  have atPc : a.cpu.RIP = x.pc := same.pc
  by_cases hit : x.pc = FsRun.lm.rxCopyEntryPc ∨ x.pc = FsRun.lm.copyFromUserPc ∨
      x.pc = FsRun.lm.copyStrFromUserPc
  · exact f.entry (site.2 hit) ready same fr state fun eq => site.1 (atPc.symm.trans eq)
  apply f.other
  simp only [awayEntries,atPc,Bool.and_eq_true,bne_iff_ne]
  exact ⟨⟨⟨site.1,fun h => hit (.inl h)⟩,fun h => hit (.inr (.inl h))⟩,fun h => hit (.inr (.inr h))⟩

end Kernel.Proofs.Direct.SlotModel.StackCopy

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.NanoTime.Sys (WithControl)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {test : CopyGuard.Caller.Test} {P : View → Prop} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {n i : Nat} {b c : PlatformState} {D : Addr → Prop} {J : Addr → UInt8 → Prop}
  {Kc : Check} {I : Resume.Post} {Q : View → Prop} {x : View}

def CodeCursorU (P : View → Prop) (D : Addr → Prop) (J : Addr → UInt8 → Prop) (w : InitialWorld)
    (e : PlatformEnv) (sig : SignalSchedule) (Kc : Check) (start : PlatformState)
    (I : Resume.Post) (Q : View → Prop) : Resume.Assertion Nat :=
  fun n i b => HighCert.Ready w e b ∧ Trap.Segments b ∧ Kept start b ∧ DataKept start b ∧
    Trap.Caches start b ∧ Direct.HighCert.Backing start.cpu.external b.cpu.external ∧ I i b ∧
    ∃ x, TrapCodeU P D J w e sig Kc n x Q ∧ HighCert.Matches D x (view b) ∧
      Frame (Resume.StableByte w) x.ram b.cpu.external

def CodeCursorUK (keepCode : Prop) (P : View → Prop) (D : Addr → Prop) (J : Addr → UInt8 → Prop) (w : InitialWorld)
    (e : PlatformEnv) (sig : SignalSchedule) (Kc : Check) (start : PlatformState)
    (I : Resume.Post) (Q : View → Prop) : Resume.Assertion Nat :=
  fun n i b => CodeCursorU P D J w e sig Kc start I Q n i b ∧
    (keepCode → Direct.SysTransition.kernelCode b.cpu.CS)

theorem codeNormalUK {keepCode : Prop} {start : PlatformState} (safe : Direct.HighCert.Protects w J)
    (policy : HighCert.Policy e sig (HighCert.TrapSecure D J w e sig) D I)
    (interpret : StackCopy.Certifies test P Trap.Segments w D e sig) :
    Resume.Normal e sig (fun k a c o =>
      CodeCheck D J w e sig (WithRx Kc) k a c o ∧ test e sig k a) (Resume.Eligible sig)
      (CodeCursorUK keepCode P D J w e sig Kc start I Q) (fun n m => n = m+1) (fun n => n = 0) := by
  rintro n i b ⟨⟨h,seg,prior,data,cache,back,inv,x,proof,hx,fr⟩,code⟩ more blocked
  cases proof with
  | done => exact (more rfl).elim
  | @step n x _ pc op site pub skip rx mark kc ip guard cont =>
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
      ⟨⟨⟨⟨trace,control⟩,kc step,safeB⟩,fun hit => skip (atSite.symm.trans hit)⟩,
        interpret.apply mark h hx fr seg⟩,
      ⟨⟨post,step.segments seg,prior.trans step.kept,data.trans step.data,
        cache.trans step.caches,fun p hp => trace.present p (back p hp),inv',_,
        cont (reading e sig op i b) step.recorded,rel,frame⟩,
        by rw [step.cacheEq.1]; exact code⟩,carry⟩

theorem codePausesUK {keepCode : Prop} {start : PlatformState} (handler : Trap.Handler w e sig)
    (policy : HighCert.Policy e sig (HighCert.TrapSecure D J w e sig) D I)
    (pause : ∀ {k a c o}, Trap.Interruption w e sig k a c o → Kc k a c o)
    (interpret : StackCopy.Certifies test P Trap.Segments w D e sig) :
    Resume.Pauses e sig (fun k a c o =>
      CodeCheck D J w e sig (WithRx Kc) k a c o ∧ test e sig k a) (Resume.Eligible sig)
      (CodeCursorUK keepCode P D J w e sig Kc start I Q) (fun n => n = 0) := by
  rintro n i b ⟨⟨h,seg,prior,data,cache,back,inv,x,proof,hx,fr⟩,_⟩ more go
  have checked : test e sig i b := by
    cases proof with
    | done => exact (more rfl).elim
    | step _ _ _ _ mark _ _ _ _ => exact interpret.apply mark h hx fr seg
  have ip : inText b.cpu.RIP ∧ Registry.PC.skip b ∧
      (b.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc ∨ StackCopy.RxOutAt (regRdx b.cpu)) := by
    cases proof with
    | done => exact (more rfl).elim
    | @step _ _ _ pc _ site _ skip rx _ _ hpc _ _ =>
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
  have skipMid : Registry.PC.skip d := by
    unfold Registry.PC.skip
    rw [p.trip.delivery.rip]
    decide
  have checkedMid : test e sig (i+1) d := by
    apply interpret.other
    rw [p.trip.delivery.rip]
    decide
  exact ⟨_,c,p.trip.detour
      ⟨⟨⟨⟨.pause (.enter p),before⟩,pause (.enter p),ip.2.2⟩,ip.2.1⟩,checked⟩
      ⟨⟨⟨⟨.pause (.leave p),FaultDispatch.Journal.mid p⟩,pause (.leave p),.inl mid⟩,skipMid⟩,checkedMid⟩,
    ⟨⟨post,p.segments,prior.trans p.kept,data.trans p.data,cache.trans p.caches,
      fun q hq => keep _ (back q hq),inv',x,proof,hx.trans res,fr.trans p.trip.restore.frame⟩,
      fun _ => .inl p.cs⟩,p.consumes⟩

private theorem followGuarded {keepCode : Prop} (proof : TrapCodeU P D J w e sig Kc n x Q)
    (handler : Trap.Handler w e sig) (ready : HighCert.Ready w e b) (seg : Trap.Segments b)
    (same : HighCert.Matches D x (view b)) (fr : Frame (Resume.StableByte w) x.ram b.cpu.external)
    (safe : Direct.HighCert.Protects w J)
    (policy : HighCert.Policy e sig (HighCert.TrapSecure D J w e sig) D I) (inv : I i b)
    (pause : ∀ {k a c o}, Trap.Interruption w e sig k a c o → Kc k a c o)
    (kc : keepCode → Direct.SysTransition.kernelCode b.cpu.CS)
    (interpret : StackCopy.Certifies test P Trap.Segments w D e sig) :
    CopyGuard.Caller.PlanCost test e sig (CodeCheck D J w e sig (WithRx Kc)) n i b
      (fun j c => (I j c ∧ HighCert.TrapResult D w e b Q c) ∧ (keepCode → Direct.SysTransition.kernelCode c.cpu.CS)) := by
  have start : CodeCursorUK keepCode P D J w e sig Kc b I Q n i b :=
    ⟨⟨ready,seg,.refl _,.refl _,.refl _,fun _ h => h,inv,x,proof,same,fr⟩,kc⟩
  refine Resume.PlanCost.segment (Inv := CodeCursorUK keepCode P D J w e sig Kc b I Q) (G := Resume.Eligible sig)
    (Next := fun n m => n = m+1) (Done := fun n => n = 0) start (codeNormalUK safe policy interpret)
    (codePausesUK handler policy pause interpret) id (fun step => step) (fun done => done) ?_
  rintro _ _ _ rfl ⟨⟨post,sc,kept,data,cache,back,inv',y,fin,rel,frame⟩,kc'⟩
  cases fin with
  | done result => exact ⟨⟨inv',post,sc,kept,data,cache,back,y,result,rel,frame⟩,kc'⟩

theorem followCodeUK (proof : TrapCodeU P D J w e sig Kc n x Q)
    (handler : Trap.Handler w e sig) (ready : HighCert.Ready w e b) (seg : Trap.Segments b)
    (same : HighCert.Matches D x (view b)) (fr : Frame (Resume.StableByte w) x.ram b.cpu.external)
    (safe : Direct.HighCert.Protects w J)
    (policy : HighCert.Policy e sig (HighCert.TrapSecure D J w e sig) D I) (inv : I i b)
    (pause : ∀ {k a c o}, Trap.Interruption w e sig k a c o → Kc k a c o)
    (kc : Direct.SysTransition.kernelCode b.cpu.CS)
    (interpret : StackCopy.Certifies test P Trap.Segments w D e sig) :
    CopyGuard.Caller.PlanCost test e sig (CodeCheck D J w e sig (WithRx Kc)) n i b
      (fun j c => (I j c ∧ HighCert.TrapResult D w e b Q c) ∧ Direct.SysTransition.kernelCode c.cpu.CS) := by
  refine CopyGuard.Caller.PlanCost.weaken
    (followGuarded (keepCode := True) proof handler ready seg same fr safe policy inv pause
      (fun _ => kc) interpret) ?_
  exact fun h => ⟨h.1,h.2 trivial⟩

end Kernel.Proofs.Direct.SlotModel.SysTransition
