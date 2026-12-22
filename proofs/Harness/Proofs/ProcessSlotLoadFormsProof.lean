import Harness.Proofs.ProcessSlotLoadFormsGuest
import Harness.Proofs.ProcessSlotStore
import Kernel.Proofs.UserStepBusLoadFormsBus

namespace Harness.Proofs.ProcessSlotTransport

theorem loadForms : LoadForms :=
  loadFormsOfSpan slotSpan Kernel.Proofs.Direct.UserStepBus.loadBusForms

theorem loadTransport : LoadTransport := loadTransportOfSteps loadForms

end Harness.Proofs.ProcessSlotTransport
