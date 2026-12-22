import Harness.Proofs.ProcessTransportSend
import Harness.Proofs.ProcessTransportPollReplyBack

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView Kernel.Spec.PacketFilter
open Kernel.Spec.Platform
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer JobChannel.Broker.Linked
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {k n t d : Nat} {s : Slot.CPU} {cfg : FilterConfig}
    {z : Socket} {peer : Peer} {vs : List CoreTransfer.Word}

theorem linkedReply (h : Linked r k n t cfg z s) (p : Horizon r k t)
    (run : Simulates r k t) (view : ViewAt r k t) (dispatch : Dispatches r k t)
    (ret : SendReturns r t) (frame : Launch.Machine.Frame s 0xaa1 (d+20) vs)
    (access : GlobalAccess s) (route : SendRoute s cfg)
    (sock : SocketAt s {z with phase := .online}) (params : PeerAt s peer)
    (seq : dword s 7 = z.q.nxt.toBitVec) (phase : z.phase = .sentSyn ∨ z.phase = .online) :
    WireFromTls r t ∨ ∃ m u, ∃ ok : Bool, n < m ∧
      Linked r k m t cfg (replied cfg z peer ok) u ∧
      ReplyBack s u cfg z peer ok ∧ InsideBio r (k+n) (k+m) := by
  obtain ⟨a,call⟩ := replyCall (n := d+19) frame
  obtain ⟨aa,ra,sa,pa,args,stamp⟩ := call.ready h.reach sock params route access seq
  rcases h.walkBio p run call.walk with done | ⟨j,nj,start,before⟩
  · exact .inl done
  rcases start.sendSegment (d := d) (j := 0xaaf) p run view dispatch ret call.frame
      aa ra stamp args (replySegment peer phase) with done | ⟨l,b,ok,jl,link,mid,sent⟩
  · exact .inl done
  obtain ⟨u,path,result⟩ := call.back sa h.reach pa sent
  rcases link.walkBio p run path with done | ⟨m,lm,last,after⟩
  · exact .inl done
  exact .inr ⟨m,u,ok,by omega,last,result,before.join (mid.join after)⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll
