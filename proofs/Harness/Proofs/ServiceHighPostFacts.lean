import Harness.Proofs.AppWalkPostFacts
import Harness.Proofs.Guarantees.TlsJournalTraceSpec
import Harness.Proofs.HighHttpRegular
import Harness.Proofs.HighLinesGetLine
import Harness.Proofs.ProcessAppSendRegularPath
import Harness.Proofs.ProcessAppSendTrace
import Harness.Proofs.ProcessServiceCallsClockProof
import Harness.Proofs.ProcessServiceCallsDispatch
import Harness.Proofs.ProcessTransportAppEntryHistory
import Harness.Proofs.ProcessTransportAppFinishTrace
import Harness.Proofs.ProcessTransportAppReadProtected
import Harness.Proofs.ProcessTransportBufferPrivate
import Harness.Proofs.ServiceWallTimeStackProtection

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPost
open _root_.Harness.Proofs.ProcessScrub
  (certQuiet serviceQuiet ProtectedThrough protectedThrough ServiceThrough serviceThrough
    serviceCallThrough)

theorem postOfCalls (initPath : Init.SequenceThrough) (configure : ConfigureThrough)
    (close : AppFinish.CleanClose) (startup : TlsTraceOffline) (online : TlsTraceOnline)
    (parse : HighHttp.ProtectedParser) : ServiceTrace.Post := by
  have one : ServiceThrough := serviceThrough ServiceTrace.advanceThrough serviceQuiet
  have walk : ProtectedThrough := protectedThrough ServiceTrace.advanceThrough certQuiet
  have step : AppSend.RegularStep :=
    AppSend.regularStep (serviceCallThrough ServiceTrace.advanceThrough serviceQuiet)
  have entry : AppEntry.StartThroughHistory :=
    AppEntry.startThroughHistory walk ServiceTrace.clockThrough
      (wallTimeThrough walk ServiceTrace.dispatch) (AppSend.regularPath one) step startup initPath
  have send : TraceSend := AppSend.traceSend step AppRead.protectedClock online
  have response : TraceResponse := HighHttp.traceResponse (AppRead.regularWalkOfTls online)
    HighLines.protectedReads parse
  have finish : TraceFinish :=
    AppFinish.traceFinish startup online AppRead.protectedClock close
  intro r k t j z root caller s loop wire run edge rest supply loaded posting sp reach
  exact AppWalk.postOfTrace entry configure online ServiceElf.Buffer.Certified.protectedBufferGuest
    send response finish run edge rest supply loaded posting sp reach

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPost
