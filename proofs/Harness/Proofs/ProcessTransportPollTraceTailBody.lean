import Harness.Proofs.ProcessTransportPollTraceTailPush
import Harness.Proofs.ProcessTransportPollProtectedError

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll
open Kernel.Spec.PacketFilter
open _root_.Harness.Proofs.Headline.Transport
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer JobChannel.Broker.Linked
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

namespace TraceTail
attribute [local instance] SiteScope.noFill

variable {r : KernelRun} {k n t d j : Nat} {s root : Slot.CPU} {cfg : FilterConfig}
    {z₀ z : Socket} {vs : List CoreTransfer.Word}

private theorem Context.timeout (c : Context r k t d j root vs) (h : Tick r k n t s)
    (q : Point root s cfg z₀ z 0xb36 (d+26) (pcAt j :: vs)) (live : z.phase = .online) :
    Result r k n t j root vs cfg z₀ := by
  obtain ⟨a,reset,rewound,qa⟩ := q.traceRewind live
  obtain ⟨b,update,backoff,qb⟩ := qa.traceBackoff
  refine c.follow h (reset.join update) (rewound.join backoff)
    (by rw [q.pos.ip]; decide) (by rw [qb.pos.ip]; decide) ?_
  intro m hb
  refine c.secondClock hb qb ?_
  intro e u hu qu
  obtain ⟨v,path,stable,qv⟩ := qu.traceSetDeadline
  exact c.follow hu path stable (by rw [qu.pos.ip]; decide) (by rw [qv.pos.ip]; decide)
    (fun hv => c.retry hv qv live)

private theorem Context.deadline (c : Context r k t d j root vs) (h : Tick r k n t s)
    (q : Point root s cfg z₀ z 0xad0 (d+26) (pcAt j :: vs)) (live : z.phase = .online) :
    Result r k n t j root vs cfg z₀ := by
  obtain ⟨a,check,stable,qa⟩ := q.traceDeadline
  rcases qa with skip | due
  · exact c.follow h check stable (by rw [q.pos.ip]; decide) (by rw [skip.pos.ip]; decide)
      (fun ha => c.leave ha skip)
  obtain ⟨b,path,updated,qb⟩ := due.traceRetries
  rcases qb with exhausted | retry
  · obtain ⟨v,w,kept,failed⟩ := Poll.Trace.retryFailureStable exhausted
    obtain ⟨_,_,_,frame⟩ := failed.here.frame
    have top : 0x100060130 ≤ (stackPtr root).toNat := Nat.le_trans (by decide) q.high
    exact c.follow h ((check.join path).join w) ((stable.join updated).join (kept.mono top))
      (by rw [q.pos.ip]; decide) (by rw [frame.rip]; decide) (fun hv => c.error hv failed)
  · exact c.follow h (check.join path) (stable.join updated) (by rw [q.pos.ip]; decide)
      (by rw [retry.pos.ip]; decide) (fun hb => c.timeout hb retry live)

theorem Context.finish (c : Context r k t d j root vs) (h : Tick r k n t s)
    (q : Point root s cfg z₀ z 0xab9 (d+26) (pcAt j :: vs)) :
    Result r k n t j root vs cfg z₀ := by
  obtain ⟨a,check,stable,qa⟩ := q.traceFlight
  rcases qa with skip | ⟨sample,live⟩
  · exact c.follow h check stable (by rw [q.pos.ip]; decide) (by rw [skip.pos.ip]; decide)
      (fun ha => c.leave ha skip)
  · exact c.follow h check stable (by rw [q.pos.ip]; decide) (by rw [sample.pos.ip]; decide)
      (fun ha => c.firstClock ha sample (fun hb qb => c.deadline hb qb live))

end TraceTail

theorem traceTailCallAboveOf (active : TracePushOnline) (idle : TracePushIdle) :
    TraceTailCallAbove := by
  intro r k n t d j root s vs cfg z₀ z run kn nt start _ frame exit limit safe target room
  have c : TraceTail.Context r k t d j root vs :=
    ⟨run,active,idle,frame,limit,safe,target,room⟩
  have h : TraceTail.Tick r k n t s := ⟨kn,nt,start⟩
  rcases exit with ready | failed
  · exact c.finish h ready
  · exact c.error h failed

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll
