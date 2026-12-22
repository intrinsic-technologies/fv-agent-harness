import Kernel.Proofs.UserAllocRunBrkEntry
import Kernel.Proofs.UserAllocRunSpan
import Kernel.Proofs.UserMapRunPagePost

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc.Brk
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Direct.UserAlloc (indexOf4K cursor4K kept)
open Kernel.Proofs.Direct.UserMap (Mapped Small LayoutWords layoutArea pte MapPost)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

def saveRequest (x : View) := memStore (stack x) 0x123fee0 x.regs[6]

variable {s : Fin 16} {x y z : View} {i : Nat} {m : Ram} {ret : Addr}

end Kernel.Proofs.Direct.SlotModel.UserAlloc.Brk
