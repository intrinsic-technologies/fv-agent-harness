import Kernel.Proofs.Loop

namespace Kernel.Proofs.Direct.SlotModel.HighCert
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}

theorem bump_msb {j : Nat} (h : j < 0x1001) : (bump j).msb = false := by
  rw [BitVec.msb_eq_decide]
  unfold bump
  simp
  omega

end Kernel.Proofs.Direct.SlotModel.HighCert
