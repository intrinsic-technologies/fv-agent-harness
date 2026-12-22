import Harness.Proofs.HighMainClock
import Harness.Proofs.HighMainPost
import Harness.Proofs.HighMainCalls
import Harness.Proofs.HighMainFrame
import Harness.Proofs.HighAdmit
import Harness.Proofs.HighText
import Harness.Proofs.ProcessHighDeliverProtectedQuote

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain

open History.Machine (protectedText protectedQuoted)

theorem clockGuest : RequestClock :=
  requestClock frame calls

theorem admissionGuest : ProtectedAdmitWalk :=
  protectedAdmitWalk protectedText (protectedQuoted protectedText)

theorem postGuest : RequestPost :=
  requestPost calls (ProtectedAdmitWalk.admitWalk admissionGuest)

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain
