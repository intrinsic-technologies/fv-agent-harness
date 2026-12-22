import Kernel.Proofs.ProcRecoveryScanGeneric

namespace Kernel.Proofs.Direct.ProcRecovery.Scan
open X86.Machine X86Proofs Kernel.Proofs.KernelObjects.ElfLoader Kernel.Spec.Elf
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

instance (src : Addr) (m : Ram) (k : Nat) : Decidable (rowStops src m k) := by
  unfold rowStops
  infer_instance

def loopG (src : Addr) (m : Ram) : Nat → Nat × Bool
  | 0 => (0,false)
  | k+1 => if (loopG src m k).2 = true then loopG src m k
      else ((loopG src m k).1 + rowCostG src m k, decide (rowStops src m k))

variable {s ret src info entry : Addr} {n : BitVec 16} {m : Ram} {x z : View}

end Kernel.Proofs.Direct.ProcRecovery.Scan
