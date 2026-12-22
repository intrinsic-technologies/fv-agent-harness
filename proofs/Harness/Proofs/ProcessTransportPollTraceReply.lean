import Harness.Proofs.ProcessTransportPollTraceWalk
import Harness.Proofs.ProcessTransportPollProtectedReplyBack

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll.Trace
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView Kernel.Spec.PacketFilter
open Kernel.Spec.Platform
open _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Proofs.ProcessScrub (HelperStep HelperCut CertQuiet)
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {k i t d j count : Nat} {root s u : Slot.CPU}
    {cfg : FilterConfig} {z₀ z : Socket} {peer : Peer} {vs : List CoreTransfer.Word}

theorem Replay.emit (e : Replay r k t root) (ki : k ≤ i) (it : i ≤ t)
    (before : Boundary r i s) (q : ReadyReply root s cfg z₀ z (d+26) count vs) :
    Progress r k i t (stackPtr root).toNat cfg (Outcome root cfg z₀ (d+26) count vs) := by
  obtain ⟨_,_,_,frame⟩ := q.here.frame
  obtain ⟨peer,params⟩ := q.peer
  have room := e.room
  have depth := q.here.depth
  obtain ⟨a,path,call⟩ := replyCall (n := d+25) stablePush frame (by omega)
  obtain ⟨aa,ra,sa,pa,args,stamp⟩ := call.ready q.reach q.socket params q.route q.access q.seq
  refine Guarded.bind (e.follow ki it before (path.mono (by omega))
    (by rw [frame.rip]; decide) (by rw [call.frame.rip]; decide)) ?_
  intro j ij jt _ atSend
  have slots := call.depth
  refine ServiceTrace.Through.bind (e.send (d := d+6) (j := 0xaaf) e.run
    (Nat.le_trans ki ij) jt atSend q.reach call.frame aa ra stamp args
    (replySegment peer q.phase) (by decide) (by decide) (by decide) (by omega)) ?_
  rintro l jl lt _ ⟨_,b,ok,atReturn,reach,sent,transmit,sentAbove⟩
  obtain ⟨u,rest,result⟩ := replyBack call sa q.reach pa sent
  rcases e.network (by omega) lt atReturn rest (by rw [sent.frame.rip]; decide)
      (by rw [result.ip]; split <;> decide) with cut | ⟨m,lm,mt,steps,clean,above,last⟩
  · exact .inl cut
  have published : Reach cfg (replied cfg z peer ok) := reach
  refine .inr ⟨m,lm,mt,steps,transmit.join clean,
    (sentAbove.mono (show (stackPtr a).toNat ≤ (stackPtr root).toNat by omega)).join above,u,replied cfg z peer ok,last,published,?_⟩
  cases ok with
  | false => exact .inr (.inr (q.failed result))
  | true => exact .inl (q.success result published)

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll.Trace
