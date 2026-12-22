import Harness.Proofs.ProcessSlotStoreSim
import Harness.Proofs.ProcessSlotStore
import Kernel.Proofs.UserStepBusStoreCases

set_option autoImplicit false
namespace Harness.Proofs.ProcessSlotTransport

theorem storeSteps : StoreSteps :=
  storeStepsOf Kernel.Proofs.Direct.UserStepBus.storeForms slotSpan pureStoreRegs storeStep

theorem storeTransport : StoreTransport := storeTransportOf storeSteps

end Harness.Proofs.ProcessSlotTransport
