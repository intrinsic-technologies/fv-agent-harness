import Kernel.Proofs.RandomRunSlotReply

namespace Kernel.Proofs.Direct.SlotModel.RandomRun
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.RandomRun (capped capped_bound protectedByCall protectedByReturn outsideBuffer)
open Kernel.Proofs.Direct.Schedule (procTF procTF_nat stackTF cell)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

def CallerBytes (p : Addr) : Prop :=
  Window 0x20d1f0 (32+912*16) p ∨ Window 0x62a980 8 p ∨ Window 0x123ff18 232 p

variable {w : InitialWorld} {e : PlatformEnv} {i : Fin 16} {x y : View} {b c : PlatformState}
variable {p : Addr} {m n : Ram} {v : Addr} {j : Nat}

end Kernel.Proofs.Direct.SlotModel.RandomRun
