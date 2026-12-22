import Harness.Proofs.Controller.PackedEntry
import Harness.Proofs.Controller.ParseCode

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
namespace JobChannel.Controller.Built

theorem parser (ed : Edition) : parseCode.found (image ed) := by
  cases ed with
  | compact t => exact regionOfTemplate (.compact t) .primeCounting (parseCode) rfl
  | extended t => exact regionOfTemplate (.extended t) .tokenDenial (parseCode) rfl

end JobChannel.Controller.Built
