import Harness.Proofs.ProcessSlotStore
import Harness.Proofs.ProcessSlotWriteAlu
import Kernel.Proofs.WriteAluBus

set_option autoImplicit false
namespace Harness.Proofs.ProcessSlotTransport

theorem writeAluStep : WriteAluStep :=
  writeAluStepOfBus Kernel.Proofs.Direct.UserStepBus.writeAluBus slotSpan storeStep

theorem writeAluTransport : WriteAluTransport :=
  writeAluTransportOfStep writeAluStep

end Harness.Proofs.ProcessSlotTransport
