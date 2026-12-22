import Harness.Proofs.ProcessTransportPollTailCheck
import Harness.Proofs.ProcessTransportPollTailTimer
import Harness.Proofs.ProcessTransportPollTailPush
import Harness.Proofs.ProcessTransportPollError

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1700000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView Kernel.Spec.PacketFilter
open Kernel.Spec.Platform
open _root_.Harness.Proofs.Headline.Transport
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer JobChannel.Broker.Linked
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {k n t d j : Nat} {s root : Slot.CPU} {cfg : FilterConfig}
    {z₀ z : Socket} {vs : List CoreTransfer.Word}

namespace Tail

private theorem Context.timeout (c : Context r k t d j root vs) (h : Linked r k n t cfg z s)
    (q : Point root s cfg z₀ z 0xb36 (d+26) (pcAt j :: vs)) (live : z.phase = .online) :
    Result r k n t j root vs cfg z₀ := by
  obtain ⟨a,reset,qa⟩ := q.rewind live
  refine c.follow h reset ?_
  intro m ha
  have rewound : Linked r k m t cfg (pollOnce cfg z .timeout) a :=
    ⟨ha.toBoundary,ha.toAtCut.rewind live,ha.bound⟩
  obtain ⟨b,update,qb⟩ := qa.backoff
  refine c.follow rewound update (fun hb => c.secondClock hb qb ?_)
  intro e u hu qu
  obtain ⟨v,path,qv⟩ := qu.setDeadline
  exact c.follow hu path (fun hv => c.retry hv qv live)

private theorem Context.deadline (c : Context r k t d j root vs) (h : Linked r k n t cfg z s)
    (q : Point root s cfg z₀ z 0xad0 (d+26) (pcAt j :: vs)) (live : z.phase = .online) :
    Result r k n t j root vs cfg z₀ := by
  obtain ⟨a,check,qa⟩ := q.checkDeadline
  refine c.follow h check ?_
  intro m ha
  rcases qa with skip | due
  · exact c.leave ha skip
  obtain ⟨b,path,qb⟩ := due.checkRetries
  refine c.follow ha path ?_
  intro e hb
  rcases qb with exhausted | retry
  · obtain ⟨v,w,failed⟩ := retryFailure exhausted
    exact c.follow hb w (fun hv => c.error hv failed)
  · exact c.timeout hb retry live

theorem Context.finish (c : Context r k t d j root vs) (h : Linked r k n t cfg z s)
    (q : Point root s cfg z₀ z 0xab9 (d+26) (pcAt j :: vs)) :
    Result r k n t j root vs cfg z₀ := by
  obtain ⟨a,check,qa⟩ := q.checkFlight
  refine c.follow h check ?_
  intro m ha
  rcases qa with skip | ⟨sample,live⟩
  · exact c.leave ha skip
  · exact c.firstClock ha sample (fun hb qb => c.deadline hb qb live)

end Tail

theorem tailCall (p : Horizon r k t) (run : Simulates r k t) (view : ViewAt r k t)
    (dispatch : Dispatches r k t) (ret : SendReturns r t) : TailCall r k t cfg := by
  intro n d j root s vs z₀ z h frame exit limit safe
  have c : Tail.Context r k t d j root vs := ⟨p,run,view,dispatch,ret,frame,limit,safe⟩
  rcases exit with ready | failed
  · exact c.finish h ready
  · exact c.error h failed

theorem tailReplay : TailReplay := by
  intro r k t cfg p run view dispatch ret
  exact tailCall p run view dispatch ret

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll
