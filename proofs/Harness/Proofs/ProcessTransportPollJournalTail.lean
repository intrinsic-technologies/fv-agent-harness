import Harness.Proofs.ProcessTransportPollJournalCalls
import Harness.Proofs.ProcessTransportPollTailCheck
import Harness.Proofs.ProcessTransportPollTailTimer
import Harness.Proofs.ProcessTransportPollJournalTailPush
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

variable {r : KernelRun} {origin k n t d j : Nat} {s root : Slot.CPU} {cfg : FilterConfig}
    {z₀ z : Socket} {vs : List CoreTransfer.Word}

namespace JournalTail

private theorem Context.timeout (c : Context r k t d j root vs) (h : JournalLinked origin r k n t cfg z s)
    (q : Point root s cfg z₀ z 0xb36 (d+26) (pcAt j :: vs)) (live : z.phase = .online) :
    Result origin r k n t j root vs cfg z₀ := by
  obtain ⟨a,reset,qa⟩ := q.rewind live
  refine c.follow h reset qa.journalTarget ?_
  intro m ha
  have rewound : JournalLinked origin r k m t cfg (pollOnce cfg z .timeout) a :=
    ha.model qa.reach
  obtain ⟨b,update,qb⟩ := qa.backoff
  refine c.follow rewound update qb.journalTarget (fun hb => c.secondClock hb qb ?_)
  intro e u hu qu
  obtain ⟨v,path,qv⟩ := qu.setDeadline
  exact c.follow hu path qv.journalTarget (fun hv => c.retry hv qv live)

private theorem Context.deadline (c : Context r k t d j root vs) (h : JournalLinked origin r k n t cfg z s)
    (q : Point root s cfg z₀ z 0xad0 (d+26) (pcAt j :: vs)) (live : z.phase = .online) :
    Result origin r k n t j root vs cfg z₀ := by
  obtain ⟨a,check,qa⟩ := q.checkDeadline
  have dest : JournalTarget a.RIP := by
    rcases qa with skip | due
    · exact skip.journalTarget
    · exact due.journalTarget
  refine c.follow h check dest ?_
  intro m ha
  rcases qa with skip | due
  · exact c.leave ha skip
  obtain ⟨b,path,qb⟩ := due.checkRetries
  have retryDest : JournalTarget b.RIP := by
    rcases qb with exhausted | retry
    · exact exhausted.journalTarget
    · exact retry.journalTarget
  refine c.follow ha path retryDest ?_
  intro e hb
  rcases qb with exhausted | retry
  · obtain ⟨v,w,failed⟩ := retryFailure exhausted
    exact c.follow hb w failed.journalTarget (fun hv => c.error hv failed)
  · exact c.timeout hb retry live

theorem Context.finish (c : Context r k t d j root vs) (h : JournalLinked origin r k n t cfg z s)
    (q : Point root s cfg z₀ z 0xab9 (d+26) (pcAt j :: vs)) :
    Result origin r k n t j root vs cfg z₀ := by
  obtain ⟨a,check,qa⟩ := q.checkFlight
  have dest : JournalTarget a.RIP := by
    rcases qa with skip | ⟨sample,_⟩
    · exact skip.journalTarget
    · exact sample.journalTarget
  refine c.follow h check dest ?_
  intro m ha
  rcases qa with skip | ⟨sample,live⟩
  · exact c.leave ha skip
  · exact c.firstClock ha sample (fun hb qb => c.deadline hb qb live)

end JournalTail

theorem journalTailCall (p : Horizon r k t) (run : Simulates r k t) (view : ViewAt r k t)
    (dispatch : Dispatches r k t) : JournalTailCall r k t cfg := by
  intro origin n d j root s vs z₀ z h frame exit limit safe target
  have c : JournalTail.Context r k t d j root vs :=
    ⟨p,run,view,dispatch,frame,limit,safe,target⟩
  rcases exit with ready | failed
  · exact c.finish h ready
  · exact c.error h failed

theorem journalCalls (p : Horizon r k t) (run : Simulates r k t) (view : ViewAt r k t)
    (dispatch : Dispatches r k t) :
    JournalOpeningCall r k t cfg ∧ JournalOnlineCall r k t cfg :=
  journalCallsOfTail (cfg := cfg) p run view dispatch journalSendSegment
    (journalTailCall (cfg := cfg) p run view dispatch)

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll
