import Kernel.Proofs.ChildRow
import Kernel.Proofs.FsRunBootPipes
import Kernel.Proofs.LoaderSpanRelocate
import Kernel.Proofs.Loop

namespace Kernel.Proofs.Direct.ChildKeep
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open ChildRow (base word)
set_option autoImplicit false
set_option maxRecDepth 8192

def Headers (a : Addr) : Prop := ∃ q : Fin 16, Window (0x212960 + 4120*q.val) 12 a

variable {m n r : Ram} {p : Fin 16} {s : TraceStates} {a b : Nat}

end Kernel.Proofs.Direct.ChildKeep
