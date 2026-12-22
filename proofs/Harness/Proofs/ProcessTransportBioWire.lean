import Harness.Proofs.ProcessTransportBioCallback
import Harness.Proofs.ProcessTransportCursorClock
import Harness.Proofs.ProcessTransportCursorDispatch

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Bio
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open Kernel.Spec.PacketFilter (FilterConfig)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

attribute [local irreducible] _root_.Harness.Spec.Runtime.Run.state

variable {r : KernelRun} {k n t : Nat} {root : Slot.CPU}
    {cfg : FilterConfig} {z : Socket} {peer : Peer} {bs rest : Bytes}

theorem Offered.wire (h : Offered root bs)
    (state : Sending root cfg z peer (stackPtr root).toNat (gpr root 6) bs rest 0)
    (link : Linked r k n t cfg z root) (p : Horizon r k t) (run : Simulates r k t)
    (view : ViewAt r k t)
    (push : Callee r k t cfg 0xceb 0xc9f) (poll : Callee r k t cfg 0x75d 0xcbb) :
    Answered (physicalEnv r k t) r k n t cfg z root bs rest := by
  obtain ⟨a,b,x,req⟩ := ask (n := 38) h.frame
  rcases link.walkBio p run req.path with done | ⟨i,le,here,q⟩
  · exact .inl done
  rcases here.clockBio p view (p.dispatches view) req.call with done | ⟨j,y,reading,lt,next,edge,resp,last⟩
  · exact .inl done
  exact h.afterClock state req edge resp (Nat.lt_of_le_of_lt le lt) (q.join last) next p run push poll

theorem Offered.deadWire (h : Offered root bs) (access : GlobalAccess root) (dead : Dead root)
    (link : Linked r k n t cfg z root) (p : Horizon r k t) (run : Simulates r k t)
    (view : ViewAt r k t) :
    WireFromTls r t ∨ ∃ j u, n < j ∧ Linked r k j t cfg z u ∧ NoSend r (k+n) (k+j) ∧ Stopped root u := by
  obtain ⟨a,b,x,req⟩ := ask (n := 38) h.frame
  rcases link.walkQuiet p run req.path with done | ⟨i,le,here,q⟩
  · exact .inl done
  rcases here.clockQuiet p view (p.dispatches view) req.call with done | ⟨j,y,reading,lt,next,edge,resp,last⟩
  · exact .inl done
  exact h.deadAfterClock access dead req edge resp (Nat.lt_of_le_of_lt le lt) (q.join last) next p run

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Bio
