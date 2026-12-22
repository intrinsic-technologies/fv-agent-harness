import Harness.Proofs.Controller.PackedEntry
import Harness.Proofs.Controller.DriveCode

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
namespace JobChannel.Controller.Built

theorem dispatch (ed : Edition) : dispatchCode.found (image ed) := by
  cases ed with
  | compact t => exact regionOfTemplate (.compact t) .primeCounting (dispatchCode) rfl
  | extended t => exact regionOfTemplate (.extended t) .tokenDenial (dispatchCode) rfl

theorem record (ed : Edition) : (recordCode ed).found (image ed) := by
  cases ed with
  | compact t => exact regionOfTemplate (.compact t) .primeCounting (recordCode .primeCounting) rfl
  | extended t => exact regionOfTemplate (.extended t) .tokenDenial (recordCode .tokenDenial) rfl

theorem escape (ed : Edition) : (escapeCode ed).found (image ed) := by
  cases ed with
  | compact t => exact regionOfTemplate (.compact t) .primeCounting (escapeCode .primeCounting) rfl
  | extended t => exact regionOfTemplate (.extended t) .tokenDenial (escapeCode .tokenDenial) rfl

end JobChannel.Controller.Built
