import Harness.Proofs.ProcessTransportHighSysJournalFacts
import Harness.Proofs.ProcessTransportHighSysProtected
import Harness.Proofs.ProcessTransportHighSysStage
import Harness.Proofs.ProcessServiceCallsDispatch

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighSys

theorem protectedPortStep : ProtectedStep :=
  protectedStep HighMain.protectedEnter HighMain.protectedGuard HighMain.protectedCount

theorem protectedPortMove : ProtectedMove :=
  protectedMove HighMain.protectedToSyscall protectedPortStep

theorem servicePipeStage : PipeStage :=
  pipeStage ServiceTrace.dispatch

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighSys
