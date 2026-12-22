import Harness.Proofs.ProcessSlotStore
import Harness.Proofs.ProcessSlotWriteAlu32
import Kernel.Proofs.WriteAlu32Bus

set_option autoImplicit false
namespace Harness.Proofs.ProcessSlotTransport

theorem writeAlu32Step : WriteAlu32Step :=
  writeAlu32StepOfBus Kernel.Proofs.Direct.UserStepBus.writeAlu32Bus slotSpan storeStep

theorem writeAlu32Transport : WriteAlu32Transport :=
  writeAlu32TransportOfStep writeAlu32Step

end Harness.Proofs.ProcessSlotTransport
