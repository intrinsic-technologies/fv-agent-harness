import Harness.Proofs.ProcessSlotMulFormStep
import Harness.Proofs.ProcessSlotStore
import Kernel.Proofs.MulFormBus
import Harness.Proofs.ProcessPinned

set_option autoImplicit false

namespace Harness.Proofs.ProcessSlotTransport
open Kernel.Proofs.Direct (pin_eq_pinned)
open Kernel.Proofs.Direct.UserStepBus (imul_r64_m64_imm32)

theorem imulLoadImmStep : ImulLoadImmStep :=
  imulLoadImmStepOf slotSpan imul_r64_m64_imm32

end Harness.Proofs.ProcessSlotTransport
