import Harness.Proofs.ProcessTransportPollAckCall
import Harness.Proofs.ProcessTransportCursorJournalNetwork

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open Kernel.Spec.PacketFilter
open _root_.Harness.Proofs.Headline.Transport (Socket)
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {start k n t depth : Nat} {s : Slot.CPU}
    {cfg : FilterConfig} {z : Socket} {vs : List Word}

theorem JournalLinked.onAckQuiet (h : JournalLinked start r k n t cfg z s)
    (p : Horizon r k t) (view : ViewAt r k t) (run : Simulates r k t)
    (dispatch : Dispatches r k t) (frame : Launch.Machine.Frame s 0x9e4 (depth+10) vs)
    (access : GlobalAccess s) (socket : SocketAt s z) (online : z.phase = .online)
    (ack : UInt32) (arg : dword s 7 = ack.toBitVec) :
    JournalCut r start t ∨ ∃ m u, n ≤ m ∧ JournalLinked start r k m t cfg (_root_.Harness.Proofs.Headline.Transport.onAck z ack) u ∧
      AfterAck s (depth+10) vs cfg (_root_.Harness.Proofs.Headline.Transport.onAck z ack) u ∧ NoSend r (k+n) (k+m) := by
  have route := pollAckCall (physicalEnv r k t) frame access socket online h.reach ack arg
  rcases route with ⟨u,walk,post⟩ | ⟨x,y,a,walk,call,cont⟩
  · have dest : JournalTarget u.RIP := by rw [post.frame.rip]; decide
    rcases h.walkQuiet p run walk dest with done | ⟨m,le,last,quiet⟩
    · exact .inl done
    · exact .inr ⟨m,u,le,last.model post.reach,post,quiet⟩
  · have request : JournalTarget a.RIP := by rw [call.request.pos.ip]; decide
    rcases h.walkQuiet p run (walk.join call.cert) request with done | ⟨j,nj,atClock,first⟩
    · exact .inl done
    rcases atClock.clockQuiet p view dispatch call with done | ⟨l,b,v,jl,back,edge,resp,mid⟩
    · exact .inl done
    obtain ⟨u,tail,post⟩ := cont b v edge resp
    have dest : JournalTarget u.RIP := by rw [post.frame.rip]; decide
    rcases back.walkQuiet p run tail dest with done | ⟨m,lm,last,after⟩
    · exact .inl done
    · exact .inr ⟨m,u,by omega,last.model post.reach,post,first.join (mid.join after)⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport
