import Harness.Proofs.HighMainRejectStart
import Harness.Proofs.HighMainRejectBack
import Harness.Proofs.HighMainFrame
import Harness.Proofs.HighMainCalls

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain

theorem failureEntry : ProtectedFailureStart :=
  protectedFailureStart eraseBody protectedFrame

theorem failureReturn : ProtectedFailureBack :=
  protectedFailureBack protectedFrame

theorem cleanupPath : ProtectedLeave :=
  protectedLeave eraseBody protectedFrame

theorem rejectGuest : RejectStart :=
  rejectStart calls failureEntry

theorem invalidGuest : InvalidStart :=
  invalidStart calls failureEntry

theorem failureGuest : FailureBack :=
  failureBack failureReturn

theorem leaveGuest : Leave :=
  leave cleanupPath

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain
