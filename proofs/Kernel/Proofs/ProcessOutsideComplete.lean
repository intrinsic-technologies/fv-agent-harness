import Kernel.Proofs.ProcessOutsideAllRows
import Kernel.Proofs.ProcessRegularObjectProof

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles
set_option autoImplicit false

theorem outsideUpdates : OutsideUpdates :=
  ProcessOutside.outsideOfRegular regularObjects

end Kernel.Proofs.Direct.ProcessFiles
