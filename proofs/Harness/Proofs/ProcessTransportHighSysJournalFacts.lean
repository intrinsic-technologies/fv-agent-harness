import Harness.Proofs.ProcessTransportHighSysMove
import Harness.Proofs.ProcessTransportHighSysObserve
import Harness.Proofs.ProcessTransportHighSysRead
import Harness.Proofs.ProcessTransportHighSysWrite
import Harness.Proofs.HighMainCert
import Harness.Proofs.Guarantees.OnlineHistoryTaken
import Harness.Proofs.Guarantees.OnlineHistorySent

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighSys
open _root_.Harness.Proofs.ServiceObservable

theorem portStep : Step :=
  step HighMain.enter HighMain.guard HighMain.count

theorem portMove : Move :=
  move HighMain.toSyscall portStep

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighSys
