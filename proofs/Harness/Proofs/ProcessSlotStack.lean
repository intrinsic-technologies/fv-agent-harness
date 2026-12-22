import Harness.Proofs.ProcessSlotStackStep
import Harness.Proofs.ProcessSlotStore
import Kernel.Proofs.UserStepBusPushStep
import Kernel.Proofs.UserStepBusPopStep

set_option autoImplicit false
namespace Harness.Proofs.ProcessSlotTransport
open Kernel.Proofs.Direct.UserStepBus (push_r64 push_r64_rex pop_r64 pop_r64_rex)

private theorem stackBusRules : StackForm.BusRules where
  push := by
    intro inst live i x A op hop
    exact push_r64 (live := live) (i := i) x A op hop
  pushRex := by
    intro inst live i x A rex op hr hop
    exact push_r64_rex (live := live) (i := i) x A rex op hr hop
  pop := by
    intro inst live i x A op hop
    exact pop_r64 (live := live) (i := i) x A op hop
  popRex := by
    intro inst live i x A rex op hr hop
    exact pop_r64_rex (live := live) (i := i) x A rex op hr hop

theorem stackStep : StackStep :=
  stackStepOfRules stackBusRules slotSpan storeStep stepOfRaw

theorem stackTransport : StackTransport :=
  stackTransportOfStep stackStep

end Harness.Proofs.ProcessSlotTransport
