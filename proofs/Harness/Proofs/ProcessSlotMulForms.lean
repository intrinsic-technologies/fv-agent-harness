import Harness.Proofs.ProcessSlotMulFormLoad
import Harness.Proofs.ProcessSlotMulFormRegStep

set_option autoImplicit false

namespace Harness.Proofs.ProcessSlotTransport

theorem mulRegTransport : MulRegTransport :=
  mulRegTransportOfPin Kernel.Proofs.Direct.pin_eq_pinned

end Harness.Proofs.ProcessSlotTransport
