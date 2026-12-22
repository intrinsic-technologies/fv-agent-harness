import Kernel.Proofs.FamilyForkTrack
import Kernel.Proofs.SlotAnnotTrack
import Kernel.Proofs.HighCertBook
import Kernel.Proofs.RegistryPCSpan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.HighCert
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

inductive FTrackL (w : InitialWorld) (C : Prop) (D : Addr → Prop) (J : Addr → UInt8 → Prop)
    (K : Addr → Prop) : Nat → View → (View → Prop) → Prop
  | done {x : View} {Q : View → Prop} : Q x → FTrackL w C D J K 0 x Q
  | issue {n : Nat} {x : View} {Q : View → Prop} {pc : Addr} {op : Form} :
      SlotModel.Site pc op → pc ≠ KernelLinkMap.pinned.execCloexecPc →
      (∀ s, (op.book s).MXCSR = s.MXCSR) → x.pc = pc → op.guard x →
      (∀ sample p v, (p,v) ∈ (op.eval x sample).write.journal → ¬ K p) →
      (∀ sample, FTrackL w C D J K n ((op.eval x sample).apply x) Q) →
      FTrackL w C D J K (n+1) x Q
  | memory {n : Nat} {x : View} {Q : View → Prop} {pc : Addr} {op : Form} :
      Site D pc op → Public w op → (C → ∀ y, SlotModel.SysTransition.PrivateLocal op y) →
      pc ≠ KernelLinkMap.pinned.execCloexecPc → (∀ s, (op.book s).MXCSR = s.MXCSR) →
      x.pc = pc → op.guard x →
      (∀ sample p v, (p,v) ∈ (op.eval x sample).write.journal → ¬ Workspace p → J p v) →
      (∀ sample p v, (p,v) ∈ (op.eval x sample).write.journal → ¬ K p) →
      (∀ sample, FTrackL w C D J K n ((op.eval x sample).apply x) Q) →
      FTrackL w C D J K (n+1) x Q

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {C : Prop} {D : Addr → Prop} {J : Addr → UInt8 → Prop} {K : Addr → Prop}
  {n k : Nat} {x : View} {pc : Addr} {Q R : View → Prop}

omit [Kernel.Proofs.NetworkConfig] in
theorem FTrackL.bind (h : FTrackL w C D J K n x Q) (next : ∀ y, Q y → FTrackL w C D J K k y R) :
    FTrackL w C D J K (n+k) x R := by
  induction h with
  | done p => simpa using next _ p
  | issue site skip mx eq g st _ ih =>
    rw [Nat.add_right_comm]
    exact .issue site skip mx eq g st (fun sample => ih sample next)
  | memory site pub priv skip mx eq g log st _ ih =>
    rw [Nat.add_right_comm]
    exact .memory site pub priv skip mx eq g log st (fun sample => ih sample next)

omit [Kernel.Proofs.NetworkConfig] in
theorem FTrackL.weaken (h : FTrackL w C D J K n x Q) (f : ∀ y, Q y → R y) :
    FTrackL w C D J K n x R := by
  simpa using h.bind (k := 0) (fun y q => .done (f y q))

def LoggedCheck (C : Prop) (K : Addr → Prop) (w : InitialWorld) (e : PlatformEnv)
    (sig : SignalSchedule) : Check :=
  fun k a c o => AnnotCheck C K w e sig k a c o ∧ Kernel.Proofs.Registry.PC.skip a ∧
    c.cpu.MXCSR = a.cpu.MXCSR

theorem Witness.logged {i : Nat} {a c : PlatformState} {o : StepObs} {op : Form}
    (step : Witness D J w e sig i a c o x pc op) (skip : pc ≠ KernelLinkMap.pinned.execCloexecPc)
    (mx : ∀ s, (op.book s).MXCSR = s.MXCSR) :
    Kernel.Proofs.Registry.PC.skip a ∧ c.cpu.MXCSR = a.cpu.MXCSR :=
  ⟨fun hr => skip ((step.same.pc.trans step.ip).symm.trans hr),step.mxcsrOf mx⟩

theorem FTrackL.code (h : FTrackL w C D J K n x Q) (safe : Protects w J) :
    KernelCode D J w e sig (LoggedCheck C K w e sig) n x Q := by
  induction h with
  | done p => exact .done p
  | @issue n x _ pc op s skip mx eq g st _ ih =>
    let origin : Origin D J x pc op := .direct s
    have pub : PublicAt w D x op :=
      (Kernel.Proofs.Direct.HighCert.Public.direct s.stable).atView origin.stable
    exact .step origin
      (fun step => ⟨⟨⟨step.live safe pub,fun _ => SlotModel.SysTransition.readsDirect step s⟩,
        fun p v mem => by
          obtain ⟨_,issued,_⟩ := step.bus
          rw [issued.log] at mem
          exact st _ p v mem⟩,step.logged skip mx⟩)
      eq g (fun sample _ => ih sample)
  | @memory n x _ pc op site pub priv skip mx eq g log st _ ih =>
    let origin : Origin D J x pc op := .memory site log
    have pubAt : PublicAt w D x op := pub.atView site.stable
    exact .step origin
      (fun step => ⟨⟨⟨step.live safe pubAt,fun c =>
        SlotModel.SysTransition.readsMemory step site (fun _ _ _ => priv c _)⟩,
        fun p v mem => by
          obtain ⟨_,issued,_⟩ := step.bus
          rw [issued.log] at mem
          exact st _ p v mem⟩,step.logged skip mx⟩)
      eq g (fun sample _ => ih sample)

theorem LoggedCheck.pause {i : Nat} {a c : PlatformState} {o : StepObs}
    (p : KernelPauseStep w e sig i a c o) (st : StoresAvoid K e sig i a)
    (skip : Kernel.Proofs.Registry.PC.skip a) : LoggedCheck C K w e sig i a c o :=
  ⟨AnnotCheck.pause p st,skip,by first | exact p.slot.mxcsr | exact p.slot.mxcsr.symm⟩

end Kernel.Proofs.Direct.SlotModel.HighCert
