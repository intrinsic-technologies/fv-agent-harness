import Kernel.Proofs.ProcessFilesBulk
import Kernel.Proofs.UserCopyTrackFollowTrap

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition.Files
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {P : View → Prop} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {n m : Nat}
  {C : Prop} {K D : Addr → Prop} {J : Addr → UInt8 → Prop} {x : View} {Q R : View → Prop}
  {Kc Kc' : Check}

inductive TrapCodeU (P : View → Prop) (D : Addr → Prop) (J : Addr → UInt8 → Prop) (w : InitialWorld)
    (e : PlatformEnv) (sig : SignalSchedule) (Kc : Check) : Nat → View → (View → Prop) → Prop
  | done {x : View} {Q : View → Prop} : Q x → TrapCodeU P D J w e sig Kc 0 x Q
  | step {n : Nat} {x : View} {Q : View → Prop} {pc : Addr} {op : Form} :
      HighCert.Origin D J x pc op → HighCert.PublicAt w D x op →
      pc ≠ KernelLinkMap.pinned.execCloexecPc → StackCopy.RxSiteAt pc x →
      StackCopy.Files.CopySite P x →
      (∀ {k a c o}, HighCert.TrapWitness D J w e sig k a c o x pc op → Kc k a c o) →
      x.pc = pc → op.guard x →
      (∀ sample, HighCert.Journal J (op.eval x sample).write →
        TrapCodeU P D J w e sig Kc n ((op.eval x sample).apply x) Q) →
      TrapCodeU P D J w e sig Kc (n+1) x Q

theorem fileTrapCode (h : HighCert.FileTrack P w C K D J n x Q) :
    TrapCodeU P D J w e sig (TameKcS C K D J w e sig) n x Q := by
  induction h with
  | done p => exact .done p
  | @issue n z _ pc op site ip g st t _ ih =>
    have o : HighCert.Origin D J z pc op := .direct site
    refine .step o ((Direct.HighCert.Public.direct site.stable).atView o.stable) t.1.1.1 t.1.2 t.2
      (fun step => ⟨⟨⟨fun p v mem => by
          obtain ⟨_,issued,_⟩ := step.bus
          rw [issued.log] at mem
          exact st _ p v mem,step.mxKeeps t.1.1.2⟩,fun _ => trap_readsDirect step site⟩,
        fun _ => .inr (.inl ⟨z,pc,op,step,site⟩)⟩)
      ip g fun sample _ => ih sample
  | @memory n z _ pc op site pub slot off ip g logz st t _ ih =>
    have o : HighCert.Origin D J z pc op := .memory site logz
    refine .step o (pub.atView site.stable) t.1.1.1 t.1.2 t.2
      (fun step => ⟨⟨⟨fun p v mem => by
          obtain ⟨_,issued,_⟩ := step.bus
          rw [issued.log] at mem
          exact st _ p v mem,step.mxKeeps t.1.1.2⟩,
        fun c => trap_readsMemory step site fun _ _ _ => (slot c _).page⟩,
        fun c => .inl fun _ hb act => step.protectedStep site (slot c) (off c) hb act⟩)
      ip g fun sample _ => ih sample

end Kernel.Proofs.Direct.SlotModel.SysTransition.Files

namespace Kernel.Proofs.Direct.SlotModel.SysTransition.Files
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.NanoTime.Sys (WithControl)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

open Kernel.Proofs.Direct.ProcessFiles.Ordinary (test)
variable {P : View → Prop} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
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
    (policy : HighCert.Policy e sig (HighCert.TrapSecure D J w e sig) D I) :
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
        fun eq => mark (hx.pc.symm.trans eq)⟩,
      ⟨⟨post,step.segments seg,prior.trans step.kept,data.trans step.data,
        cache.trans step.caches,fun p hp => trace.present p (back p hp),inv',_,
        cont (reading e sig op i b) step.recorded,rel,frame⟩,
        by rw [step.cacheEq.1]; exact code⟩,carry⟩

theorem codePausesUK {keepCode : Prop} {start : PlatformState} (handler : Trap.Handler w e sig)
    (policy : HighCert.Policy e sig (HighCert.TrapSecure D J w e sig) D I)
    (pause : ∀ {k a c o}, Trap.Interruption w e sig k a c o → Kc k a c o) :
    Resume.Pauses e sig (fun k a c o =>
      CodeCheck D J w e sig (WithRx Kc) k a c o ∧ test e sig k a) (Resume.Eligible sig)
      (CodeCursorUK keepCode P D J w e sig Kc start I Q) (fun n => n = 0) := by
  rintro n i b ⟨⟨h,seg,prior,data,cache,back,inv,x,proof,hx,fr⟩,_⟩ more go
  have checked : test e sig i b := by
    cases proof with
    | done => exact (more rfl).elim
    | step _ _ _ _ mark _ _ _ _ => exact fun eq => mark (hx.pc.symm.trans eq)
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
    unfold test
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
    (kc : keepCode → Direct.SysTransition.kernelCode b.cpu.CS) :
    CopyGuard.Caller.PlanCost test e sig (CodeCheck D J w e sig (WithRx Kc)) n i b
      (fun j c => (I j c ∧ HighCert.TrapResult D w e b Q c) ∧ (keepCode → Direct.SysTransition.kernelCode c.cpu.CS)) := by
  have start : CodeCursorUK keepCode P D J w e sig Kc b I Q n i b :=
    ⟨⟨ready,seg,.refl _,.refl _,.refl _,fun _ h => h,inv,x,proof,same,fr⟩,kc⟩
  refine Resume.PlanCost.segment (Inv := CodeCursorUK keepCode P D J w e sig Kc b I Q) (G := Resume.Eligible sig)
    (Next := fun n m => n = m+1) (Done := fun n => n = 0) start (codeNormalUK safe policy)
    (codePausesUK handler policy pause) id (fun step => step) (fun done => done) ?_
  rintro _ _ _ rfl ⟨⟨post,sc,kept,data,cache,back,inv',y,fin,rel,frame⟩,kc'⟩
  cases fin with
  | done result => exact ⟨⟨inv',post,sc,kept,data,cache,back,y,result,rel,frame⟩,kc'⟩

theorem followCodeUK (proof : TrapCodeU P D J w e sig Kc n x Q)
    (handler : Trap.Handler w e sig) (ready : HighCert.Ready w e b) (seg : Trap.Segments b)
    (same : HighCert.Matches D x (view b)) (fr : Frame (Resume.StableByte w) x.ram b.cpu.external)
    (safe : Direct.HighCert.Protects w J)
    (policy : HighCert.Policy e sig (HighCert.TrapSecure D J w e sig) D I) (inv : I i b)
    (pause : ∀ {k a c o}, Trap.Interruption w e sig k a c o → Kc k a c o)
    (kc : Direct.SysTransition.kernelCode b.cpu.CS) :
    CopyGuard.Caller.PlanCost test e sig (CodeCheck D J w e sig (WithRx Kc)) n i b
      (fun j c => (I j c ∧ HighCert.TrapResult D w e b Q c) ∧ Direct.SysTransition.kernelCode c.cpu.CS) := by
  refine CopyGuard.Caller.PlanCost.weaken
    (followGuarded (keepCode := True) proof handler ready seg same fr safe policy inv pause
      (fun _ => kc)) ?_
  exact fun h => ⟨h.1,h.2 trivial⟩

end Kernel.Proofs.Direct.SlotModel.SysTransition.Files

namespace Kernel.Proofs.Direct.SlotModel.HighCert
open Kernel.Spec.World
set_option autoImplicit false
variable {P : View → Prop} {w : InitialWorld} {C : Prop} {K K' D : Addr → Prop}
  {J : Addr → UInt8 → Prop} {n : Nat} {x : View} {Q : View → Prop}

omit [Kernel.Proofs.NetworkConfig] in
theorem ATrackUS.mono (h : ATrackUS P w C K D J n x Q) (sub : ∀ p, K' p → K p) :
    ATrackUS P w C K' D J n x Q := by
  induction h with
  | done p => exact .done p
  | issue s eq g st t _ ih => exact .issue s eq g (fun q p v mem hk => st q p v mem (sub p hk)) t ih
  | memory s pub slot off eq g log st t _ ih =>
    exact .memory s pub slot off eq g log (fun q p v mem hk => st q p v mem (sub p hk)) t ih

omit [Kernel.Proofs.NetworkConfig] in
theorem FileTrack.mono (h : FileTrack P w C K D J n x Q) (sub : ∀ p, K' p → K p) :
    FileTrack P w C K' D J n x Q := by
  induction h with
  | done p => exact .done p
  | issue s eq g st t _ ih => exact .issue s eq g (fun q p v mem hk => st q p v mem (sub p hk)) t ih
  | memory s pub slot off eq g log st t _ ih =>
    exact .memory s pub slot off eq g log (fun q p v mem hk => st q p v mem (sub p hk)) t ih

end Kernel.Proofs.Direct.SlotModel.HighCert
