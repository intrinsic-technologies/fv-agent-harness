import Kernel.Proofs.ProcessOutVectorInvariant

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside
open X86.Machine
set_option autoImplicit false

def LiftRecords (P : Ram → Prop) : Prop :=
  ScalarMoves (fun m n => P m → P n) →
  (∀ {m n : Ram}, Frame FsRun.Records m n → P m → P n) →
  VectorMoves P

end Kernel.Proofs.Direct.ProcessOutside
