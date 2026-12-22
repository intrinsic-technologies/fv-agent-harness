import Harness.Proofs.HighMainWriteJournalFacts
import Harness.Proofs.HighMainWriteTrace
import Harness.Proofs.ProcessTransportHighSysFacts

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain

open _root_.Harness.Proofs.ProcessScrub (ProtectedThrough)

theorem failureWriteOfCalls (calls : ServiceCalls) : FailureWrite :=
  failureWrite HighSys.portMove portRequest calls HighSys.linkedCalls

theorem replyWriteOfCalls (calls : ServiceCalls) (clean : Cleanup) : ReplyWrite :=
  replyWrite protectedFrame HighSys.portMove portRequest calls HighSys.linkedCalls clean

theorem WriteTrace.inputs (walk : ProtectedThrough) : WriteTrace.Inputs :=
  ⟨walk,HighSys.protectedPortMove,portRequest,HighSys.servicePipeStage⟩

theorem failureWriteOfWalk (walk : ProtectedThrough) : FailureWriteTrace :=
  failureWriteTrace (WriteTrace.inputs walk)

theorem replyWriteOfWalk (walk : ProtectedThrough) (clean : ServiceTrace.Cleanup) :
    ReplyWriteTrace :=
  replyWriteTrace (WriteTrace.inputs walk) (protectedWriteSetup protectedFrame) clean

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain
