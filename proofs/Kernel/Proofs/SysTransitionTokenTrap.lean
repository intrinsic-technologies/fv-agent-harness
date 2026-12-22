import Kernel.Proofs.SysTransitionTokenTrack
import Kernel.Proofs.VisitTokenTrap
import Kernel.Proofs.VisitTokenKeep

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition.Token
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000

variable {w scope : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {n : Nat} {K : Addr → Prop} {J : Addr → UInt8 → Prop} {x : View} {Q : View → Prop}

abbrev ServiceCode (K : Addr → Prop) (J : Addr → UInt8 → Prop)
    (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) :=
  TrapCode (CopyGuard.Entry 0) (fun _ => False) J w e sig
    (TameKcS ((0 : Fin 16) ≠ 0) K (fun _ => False) J w e sig)

/-- The footprint used to generate the caller stamps does not enter the execution theorem.
The actual world indexes every trap witness. The physical lift checks the service page table. -/
theorem Stamped.trapCode (h : Stamped scope K J n x Q) : ServiceCode K J w e sig n x Q := by
  induction h with
  | done p => exact .done p
  | issue site ip g st t _ ih =>
    refine .step (.direct site) t.1.1.1 t.1.2 t.2
      (fun step => ⟨⟨⟨fun p v mem => by
          obtain ⟨_,issued,_⟩ := step.bus
          rw [issued.log] at mem
          exact st _ p v mem,step.mxKeeps t.1.1.2⟩,
        fun c => (c rfl).elim⟩,fun c => (c rfl).elim⟩) ip g fun sample _ => ih sample
  | memory site _ _ _ ip g log st t _ ih =>
    refine .step (.memory site log) t.1.1.1 t.1.2 t.2
      (fun step => ⟨⟨⟨fun p v mem => by
          obtain ⟨_,issued,_⟩ := step.bus
          rw [issued.log] at mem
          exact st _ p v mem,step.mxKeeps t.1.1.2⟩,
        fun c => (c rfl).elim⟩,fun c => (c rfl).elim⟩) ip g fun sample _ => ih sample

theorem totalTrapWith (hw : valid w) (entry : Entry x) (sys : System x.ram)
    (free : ∀ p, K p → ¬ StackCopy.KStack p) (low : ∀ p, K p → p.toNat < 2^32)
    (logged : ∀ p v, Log x p v → J p v) :
    ∃ n, ServiceCode K J w e sig n x (Outcome x) := by
  obtain ⟨_,n,proof⟩ := totalStamped hw entry sys free low logged
  exact ⟨n,Stamped.trapCode proof⟩

end Kernel.Proofs.Direct.SlotModel.SysTransition.Token
