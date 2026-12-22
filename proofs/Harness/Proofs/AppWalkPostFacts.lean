import Harness.Proofs.AppWalkTraceFacts
import Harness.Proofs.HighMainRejectPost
import Harness.Proofs.ProcessSlotServiceStack
import Harness.Proofs.ProcessScrubQuiet
import Harness.Proofs.ProcessTransportAppEntryTraceClock
import Harness.Proofs.ServiceHighPostTrace

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppWalk
open _root_.Harness.Proofs.ProcessScrub (serviceQuiet)

theorem postOfTrace (entry : AppEntry.StartThroughHistory) (configure : ConfigureThrough)
    (invoke : TlsTraceOnline) (buffer : ProtectedBufferGuest)
    (send : HighPost.TraceSend) (response : HighPost.TraceResponse)
    (finish : HighPost.TraceFinish) : ServiceTrace.Post := by
  intro r k t j z root caller s loop wire run edge rest supply loaded posting sp reach
  exact HighPost.tracePost ServiceStack.posting serviceQuiet
    (traceStartOfCalls entry configure invoke) AppEntry.turnThrough buffer send response
    HighMain.postErasesAtTrace finish run edge rest supply loaded posting sp reach

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppWalk
