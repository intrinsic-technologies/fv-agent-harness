import Harness.Proofs.ProcessTransportBioInterior
import Harness.Proofs.ProcessTransportCursorClock
import Harness.Proofs.ProcessTransportPollAckCall

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open Kernel.Spec.PacketFilter
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable [zone : SiteScope]
variable {r : KernelRun} {k n t depth : Nat} {s : Slot.CPU}
  {cfg : FilterConfig} {z : Socket} {vs : List Word}

theorem Linked.ackRouteQuiet (h : Linked r k n t cfg z s) (p : Horizon r k t)
    (view : ViewAt r k t) (run : Simulates r k t) (dispatch : Dispatches r k t)
    {Q : Slot.CPU → Prop} (route : AckRoute (physicalEnv r k t) s Q) :
    WireFromTls r t ∨ ∃ m u, n ≤ m ∧ Linked r k m t cfg z u ∧ Q u ∧ InsideBio r (k+n) (k+m) := by
  rcases route with ⟨u,w,post⟩ | ⟨x,y,a,w,call,cont⟩
  · rcases h.walkBio p run w with done | ⟨m,le,last,q⟩
    · exact .inl done
    · exact .inr ⟨m,u,le,last,post,q⟩
  · rcases h.walkBio p run (w.join call.cert) with done | ⟨j,nj,atClock,q₁⟩
    · exact .inl done
    rcases atClock.clockBio p view dispatch call with done | ⟨l,b,v,jl,back,edge,resp,q₂⟩
    · exact .inl done
    obtain ⟨u,tail,post⟩ := cont b v edge resp
    rcases back.walkBio p run tail with done | ⟨m,lm,last,q₃⟩
    · exact .inl done
    · exact .inr ⟨m,u,by omega,last,post,q₁.join (q₂.join q₃)⟩

theorem Linked.onAckQuiet (h : Linked r k n t cfg z s) (p : Horizon r k t)
    (view : ViewAt r k t) (run : Simulates r k t) (dispatch : Dispatches r k t)
    (frame : Launch.Machine.Frame s 0x9e4 (depth+10) vs) (access : GlobalAccess s)
    (socket : SocketAt s z) (online : z.phase = .online)
    (ack : UInt32) (arg : dword s 7 = ack.toBitVec) :
    WireFromTls r t ∨ ∃ m u, n ≤ m ∧ Linked r k m t cfg
      (_root_.Harness.Proofs.Headline.Transport.onAck z ack) u ∧
      AfterAck s (depth+10) vs cfg (_root_.Harness.Proofs.Headline.Transport.onAck z ack) u ∧
      InsideBio r (k+n) (k+m) := by
  have route := pollAckCall (physicalEnv r k t) frame access socket online h.reach ack arg
  rcases h.ackRouteQuiet p view run dispatch route with done | ⟨m,u,le,last,post,q⟩
  · exact .inl done
  · exact .inr ⟨m,u,le,⟨last.toBoundary,last.toAtCut.ack online ack,last.bound⟩,post,q⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport
