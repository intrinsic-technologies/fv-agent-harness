import Kernel.Proofs.ProcessFileBytesSpec

namespace Kernel.Proofs.Direct.ProcessFileBytes
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
set_option autoImplicit false

def Backward (s : TraceStates) (i j : Nat) : Prop :=
  ∀ u, ∀ pos < Files.size (s j).cpu.external u, Stable s i j u pos

end Kernel.Proofs.Direct.ProcessFileBytes
