import Harness.Proofs.ProcessTransportJournalSendSpec
import Harness.Proofs.ProcessTransportCursorJournalWalk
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

variable {r : KernelRun} {origin k n t d : Nat} {s : Slot.CPU} {cfg : FilterConfig}
    {z : Socket} {peer : Peer} {vs : List CoreTransfer.Word}

theorem journalReply (h : JournalLinked origin r k n t cfg z s) (p : Horizon r k t)
    (run : Simulates r k t) (view : ViewAt r k t) (dispatch : Dispatches r k t)
    (send : JournalSendSegment) (frame : Launch.Machine.Frame s 0xaa1 (d+20) vs)
    (access : GlobalAccess s) (route : SendRoute s cfg)
    (sock : SocketAt s {z with phase := .online}) (params : PeerAt s peer)
    (seq : dword s 7 = z.q.nxt.toBitVec) (phase : z.phase = .sentSyn ∨ z.phase = .online) :
    JournalCut r origin t ∨ ∃ m u, ∃ ok : Bool, n < m ∧
      JournalLinked origin r k m t cfg (replied cfg z peer ok) u ∧
      ReplyBack s u cfg z peer ok ∧ NoSend r (k+n) (k+m) := by
  obtain ⟨a,call⟩ := replyCall (n := d+19) frame
  obtain ⟨aa,ra,sa,pa,args,stamp⟩ := call.ready h.reach sock params route access seq
  rcases h.walkQuiet p run call.walk (by rw [call.frame.rip]; decide) with done | ⟨j,nj,start,before⟩
  · exact .inl done
  rcases send (d := d) (j := 0xaaf) start p run view dispatch call.frame
      aa ra stamp args (replySegment peer phase) (by decide) (by decide) (by decide) with
    done | ⟨l,b,ok,jl,link,mid,sent⟩
  · exact .inl done
  obtain ⟨u,path,result⟩ := call.back sa h.reach pa sent
  rcases link.walkQuiet p run path (by rw [result.ip]; split <;> decide) with
    done | ⟨m,lm,last,after⟩
  · exact .inl done
  exact .inr ⟨m,u,ok,by omega,last,result,before.join (mid.join after)⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll
