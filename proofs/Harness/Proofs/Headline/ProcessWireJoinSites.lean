import Harness.Proofs.Headline.ProcessWireJoinRanges
import Harness.Proofs.PrimitivePCSpec
import Harness.Proofs.ProcessTransportBufferSpec
import Harness.Proofs.ProcessTransportConnectSites
import Harness.Proofs.ProcessTransportSendSites
import Harness.Proofs.ProcessTransportPollSites
import Harness.Proofs.ProcessTransportCloseSitesInterface
import Harness.Proofs.ProcessTransportBioXport
import Harness.Proofs.ProcessTransportRecvForms
import Harness.Proofs.ProcessTransportFormAckSpec
import Harness.Proofs.PushSitesSpec
import Harness.Proofs.ServiceWallTimeSites
import Harness.Proofs.ServiceObservableCalendarSites
import Harness.Proofs.ProcessTransportEntropySites
import Harness.Proofs.ProcessTransportAppEntrySites
import Harness.Proofs.ProcessTransportFormInitSpec
import Harness.Proofs.ProcessTransportAppHandshakeSpec
import Harness.Proofs.ProcessTransportSendRoutineSpec
import Harness.Proofs.Transport.ReceiveRoutine
import Harness.Proofs.ProcessAppSendSpec
import Harness.Proofs.ProcessTransportAppReadSites
import Harness.Proofs.ProcessTransportAppFinishSites
import Harness.Proofs.ProcessScrubSites
import Harness.Proofs.ProcessTransportHighSites

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport

theorem serviceFormsOfSites
    (primitive : PrimitiveSites) (buffers : BufferSites)
    (connect : ConnectSites) (send : SendSites) (sendCall : SendCallSites)
    (poll : PollForms) (available : PollAvailableForms) (close : NetCloseSites)
    (xportSend : XportSendSites) (push : PushSite)
    (xportRecv : XportRecvCoverage) (ack : AckForms)
    (time : WallTimeSites) (calendar : CalendarSites) (entropy : EntropySites)
    (entry : AppEntrySites) (init : InitCallsCoverage) (handshake : HandshakeSites)
    (sendBlock : SendBlockSites) (receiveBlock : ReceiveBlockSites)
    (secureSend : AppSendForms) (secureRead : AppReadSites) (finish : AppFinishSites)
    (finishClose : FinishCloseSites) (erase : EraseSites)
    (application : HighSites)
    (stream : InitStreamCoverage) (config : InitConfigCoverage) (roots : InitRootsCoverage) :
    ServiceForms := by
  intro r k t p view
  obtain ⟨first,reverseMove,strings⟩ := primitive p view
  obtain ⟨openNet,configure⟩ := connect p view
  obtain ⟨random,fill⟩ := entropy p view
  obtain ⟨turn,options⟩ := entry p view
  obtain ⟨stop,cleanup⟩ := finish p view
  have ackSites := ack p view
  exact ExecutesForms.ofServiceRanges
    (.startup first reverseMove strings (buffers p view) ackSites)
    (.network openNet (fun i => send (i := i) p view) (poll p view)
      (fun i => close (i := i) p view) (fun i => xportSend (i := i) p view)
      (fun i => push (i := i) p view) (fun i => xportRecv (i := i) p view)
      (fun i => sendCall (i := i) p view) ackSites)
    (.setup (time p view) (calendar p view) random (available p view) turn
      (fun i => init (i := i) p view) options configure (handshake p view) fill)
    (.callbacks (fun i => sendBlock (i := i) p view) (fun i => receiveBlock (i := i) p view)
      (secureSend p view) (secureRead p view) stop (fun i => finishClose (i := i) p view)
      cleanup (erase p view))
    (application p view)
    (fun i => stream (i := i) p view) (fun i => config (i := i) p view)
    (fun i => roots (i := i) p view)

end JobChannel.HTTPS.Agent.ServiceElf.Transport
