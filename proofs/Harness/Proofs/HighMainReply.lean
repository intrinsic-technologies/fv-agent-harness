import Harness.Proofs.HighMainReplyResult
import Harness.Proofs.HighMainReplyFinish
import Harness.Proofs.HighMainWriteSpec
import Harness.Proofs.HighMainStable

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain
open History.Machine (HighDeliver HighFinished)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

theorem replyOfGuest (invoke : ReplyCall) (result : ReplyResult) (finish : ReplyFinish)
    (deliver : HighDeliver) (write : ReplyWrite) (reject : Rejected) (cleanup : Cleanup) :
    Reply := by
  intro r k n t z root s loop raw run link rest _ loaded response _
  obtain ⟨a,start,call⟩ := invoke response
  obtain ⟨b,body,inside⟩ := deliver (call.site History.Machine.Delivery.found) call.args
    (call.loaded loaded) call.sentinel call.invoked.frame.bank.top
  obtain ⟨_,_,x,y,u,test,_,branch,_,tail,stable,outcome⟩ := result response call body
  have sim : Simulates r k t :=
    fun {_ _} edge => run.horizon.simulates run.view run.forms edge
  have before := start.join (inside.join (.cons test (.cons branch tail)))
  rcases link.walk run.horizon sim before with cut | ⟨i,le,atOutput⟩
  · exact .inl cut
  split at outcome
  · exact .inl (reject run atOutput outcome)
  rename_i nonempty
  obtain ⟨here,out,ptr,len,bound,data⟩ := outcome
  rcases write run atOutput (stable.rest rest) out here ptr len bound data nonempty with
    cut | ⟨j,w,lt,atDone,rest',out',check⟩
  · exact .inl cut
  obtain ⟨v,after,kept,next⟩ := finish out' check
  rcases atDone.walk run.horizon sim after with cut | ⟨m,later,last⟩
  · exact .inl cut
  split at next
  · exact .inl (cleanup run last next)
  exact .inr ⟨m,v,Nat.lt_of_le_of_lt le (Nat.lt_of_lt_of_le lt later),last,kept.rest rest',next⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain
