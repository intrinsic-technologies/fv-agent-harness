import Kernel.Proofs.HighCopySlot
import Kernel.Proofs.HighCopyArgs

namespace Kernel.Proofs.Direct.SlotModel
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

slot_rule HighCopy.tx_store
slot_rule HighCopy.Args.low_high

namespace HighCopy
open Direct.HighCopy (kva slot_region module_read high_stable input_stable kva_high cost Post)

variable {s ret d a : Addr} {n : Nat} {x : View} {m : Ram} {u : Fin 16}

end HighCopy

end Kernel.Proofs.Direct.SlotModel
