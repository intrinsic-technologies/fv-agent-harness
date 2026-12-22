import Harness.Proofs.ServiceHighPostPrivateEntry
import Harness.Proofs.ServiceHighPostPrivateHeader
import Harness.Proofs.ServiceHighPostPrivateMoves
import Harness.Proofs.ServiceHighPostTraceEdges
import Harness.Proofs.ServiceHighPostTraceRun

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPost
open _root_.Harness.Proofs.ProcessScrub
  (ServiceQuiet CertQuiet certLow serviceThrough serviceCallThrough ProtectedThrough protectedThrough)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

theorem privateEntry : PrivateEntry := by
  intro s key body ready
  obtain ⟨u,entry,a,push,path⟩ := Private.enterStart ready
  exact ⟨u,a,entry,push,path⟩

theorem privateReturn : PrivateReturn := by
  intro s root here ptr low up
  exact Private.epilogue (root := root) here ptr low up

theorem privateHeader (g : ProtectedBufferGuest) : PrivateHeader := by
  intro s root key body q yes
  exact Private.headerEntry g q yes

theorem privateMoves : PrivateMoves where
  turn q yes := Private.turnEntry q yes
  body q yes := Private.bodyEntry q yes
  response ready q yes delta := Private.responseEntry ready q yes delta
  failed q site no zero := Private.failed q site no zero
  parsed frame := Private.parsed frame

theorem tracePost (stack : ServiceStack.PostingStack) (quiet : ServiceQuiet)
    (start : AppWalk.TraceStart) (turn : AppEntry.TurnThrough)
    (buffer : ProtectedBufferGuest) (send : TraceSend) (response : TraceResponse)
    (erase : HighMain.ProtectedPostErases) (finish : TraceFinish) : ServiceTrace.Post := by
  have cert : CertQuiet := by
    intro r j s u here step
    exact quiet here step.service (certLow step)
  have advance : ServiceTrace.AdvanceThrough := ServiceTrace.advanceThrough
  have walk : ProtectedThrough := protectedThrough advance cert
  have edges := Trace.endpoints (serviceThrough advance quiet) walk
    (serviceCallThrough advance quiet)
  intro r k t j z root caller s loop wire run edge rest supply loaded posting sp reach
  exact Trace.post stack ⟨edges,cert,privateEntry,privateMoves,privateHeader buffer,privateReturn,
    start,turn,send,response,erase,finish⟩ run edge rest supply loaded posting sp reach

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPost
