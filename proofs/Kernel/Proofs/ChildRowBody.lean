import Kernel.Proofs.ByteFrame

namespace Kernel.Proofs.Direct.ChildRow
set_option autoImplicit false

def Body (p : Fin 16) (a : Addr) : Prop := Window (0x212960 + 4120 * p.val + 12) 4108 a

end Kernel.Proofs.Direct.ChildRow
