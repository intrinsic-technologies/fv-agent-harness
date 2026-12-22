import Harness.Proofs.Controller.PackedEntry
import Harness.Proofs.Controller.UtfCode

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
namespace JobChannel.Controller.Built

theorem utf (ed : Edition) : utfCode.found (image ed) := by
  apply sectionAt
  cases ed <;> exact of_decide_eq_true (by kernel_rfl)

end JobChannel.Controller.Built
