import Kernel.Proofs.RunNmiSequence

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunIngress
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 340000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {rx : Rx}
  {x y b a : PlatformState} {k j n : Nat} {I : Invariant} {i : Fin 16} {ip : Addr}

theorem pauseRegs (p : RunNmi.UserPauses i w e sig k x j a) :
    k ≤ j ∧ a.cpu.GPR = x.cpu.GPR ∧ a.cpu.CPL = x.cpu.CPL := by
  induction p with
  | nil => exact ⟨Nat.le_refl _,rfl,rfl⟩
  | cons trip _ ih =>
    exact ⟨Nat.le_trans (Nat.le_add_right _ 2) ih.1,
      ih.2.1.trans trip.trip.restore.resumes.2.2.1,ih.2.2.trans trip.trip.restore.resumes.1⟩

end Kernel.Proofs.Direct.RunIngress
