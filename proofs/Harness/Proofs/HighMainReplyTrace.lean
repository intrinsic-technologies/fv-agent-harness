import Harness.Proofs.HighMainReplyResult
import Harness.Proofs.HighMainReplyFinish
import Harness.Proofs.HighMainWriteTraceSpec
import Harness.Proofs.HighMainProtectedSpec
import Harness.Proofs.ProcessServiceCallsLive
import Harness.Proofs.ProcessTlsEntrySpEdges

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain
open History.Machine (ProtectedDeliver ProtectedFinished)
open _root_.Harness.Proofs.ProcessScrub (ProtectedThrough)
open _root_.Harness.Spec.Headline
open ServiceTrace (Stage Live)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

private theorem replyWalk {r : KernelRun} {k t i : Nat} {s u : Slot.CPU} {Q : Nat → Prop}
    (through : ProtectedThrough) (run : ServiceTrace.Run r k t) (live : Live r k t i s)
    (walk : ProtectedWalk s u) (stable : Stable s u)
    (endpoint : ∀ {j}, Boundary r (j+1) u → TlsEntrySp.Observation r j)
    (next : ∀ l, Live r k t l u → Stage r k t l Q) : Stage r k t i Q := by
  refine ServiceTrace.regularBind
    (through run.horizon run.view run.forms walk live.lo live.hi live.here endpoint) ?_
  intro l lo hi steps here
  exact next l (live.transport lo hi steps here (stable.scratch live.scratch))

private theorem replyCleanup {r : KernelRun} {k t i rc : Nat} {s root : Slot.CPU}
    {Q : Nat → Prop} (cleanup : ServiceTrace.Cleanup) (run : ServiceTrace.Run r k t)
    (live : Live r k t i s) (exit : Code.Cleaning root s rc) : Stage r k t i Q := by
  obtain ⟨a,ka,ai,arrived,_⟩ := live.launch
  exact ServiceTrace.Terminal.finish (cleanup run live.toVisit ⟨a,ka,ai,arrived⟩ exit)

theorem replyTraceOfGuest (invoke : ProtectedReplyCall) (result : ProtectedReplyResult)
    (finish : ProtectedReplyFinish) (deliver : ProtectedDeliver) (through : ProtectedThrough)
    (write : ReplyWriteTrace) (reject : ServiceTrace.Rejected) (cleanup : ServiceTrace.Cleanup) :
    ServiceTrace.Reply := by
  intro r k t i z root s loop raw run live rest _ loaded response _
  obtain ⟨a,start,call⟩ := invoke response
  obtain ⟨b,body,inside⟩ := deliver (call.site History.Machine.Delivery.found) call.args
    (call.loaded loaded) call.sentinel call.invoked.frame.bank.top
  obtain ⟨_,_,_,_,u,_,_,_,_,_,back,stable,outcome⟩ := result response call body
  refine replyWalk through run live (start.join (inside.join back)) stable ?_ ?_
  · intro tick dest
    split at outcome
    · obtain ⟨_,_,here,_⟩ := outcome
      exact TlsEntrySp.Observation.offset dest here.ip
    · exact TlsEntrySp.Observation.offset dest outcome.1.ip
  intro j atOutput
  split at outcome
  · exact ServiceTrace.Terminal.finish (reject run atOutput outcome)
  rename_i nonempty
  obtain ⟨here,out,ptr,len,bound,data⟩ := outcome
  refine ServiceTrace.Through.bind
    (write run atOutput (stable.rest rest) out here ptr len bound data nonempty) ?_
  rintro l _ _ _ ⟨w,atDone,rest',out',check⟩
  obtain ⟨v,after,kept,next⟩ := finish out' check
  refine replyWalk through run atDone after kept ?_ ?_
  · intro tick dest
    split at next
    · exact TlsEntrySp.Observation.offset dest next.here.ip
    · exact TlsEntrySp.Observation.offset dest next.2.top.ip
  intro m last
  split at next
  · exact replyCleanup cleanup run last next
  exact .inr ⟨m,Nat.le_refl _,last.hi,ServiceTrace.During.empty,
    v,Code.updated loop (History.reply Decode.fn loop.history raw).1,last,kept.rest rest',next⟩

theorem replyTrace (calls : ProtectedCalls) (deliver : ProtectedDeliver)
    (check : ProtectedFinished) (through : ProtectedThrough)
    (write : ReplyWriteTrace) (reject : ServiceTrace.Rejected) (cleanup : ServiceTrace.Cleanup) :
    ServiceTrace.Reply :=
  replyTraceOfGuest (protectedReplyCall calls) protectedReplyResult
    (protectedReplyFinish calls check) deliver through write reject cleanup

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain
