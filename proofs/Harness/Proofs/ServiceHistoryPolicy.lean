import Harness.Spec.Service.HistoryModel
import Harness.Spec.Service.HistorySegment
import Harness.Proofs.Controller.OwnerService
import Harness.Proofs.FamilyChoice

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

namespace JobChannel.HTTPS.Agent.ServiceElf.History
open _root_.JobChannel.Harness Provider

theorem firstLength : firstBytes.length = 596 := by decide +kernel
theorem controllerLength : controllerEnd.length = 1864 := by decide +kernel
theorem providerLength : providerEnd.length = 1960 := by decide +kernel

end JobChannel.HTTPS.Agent.ServiceElf.History
