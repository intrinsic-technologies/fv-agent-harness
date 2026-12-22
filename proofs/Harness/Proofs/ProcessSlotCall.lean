import Harness.Proofs.ProcessSlotCallRel
import Harness.Proofs.ProcessSlotCallIndirect
import Harness.Proofs.ProcessSlotCallTransport

set_option autoImplicit false

namespace Harness.Proofs.ProcessSlotTransport

theorem callTransport : SlotTransportFor callForm :=
  callTransportOfSteps callRelStep callIndirectStep

end Harness.Proofs.ProcessSlotTransport
