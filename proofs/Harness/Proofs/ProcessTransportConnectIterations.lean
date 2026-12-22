import Harness.Proofs.ProcessTransportConnectPublish
import Harness.Proofs.ProcessTransportConnectPolling

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec.Guarantees Kernel.Spec.PacketFilter
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open ServiceElf.Ops Http.Cpu Secure
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
local notation "Fr" => Launch.Machine.Frame

variable {r : KernelRun} {k n t : Nat} {cfg : FilterConfig} {z : Socket}
    {s root : Slot.CPU} {pad : Word}

theorem Linked.connectIteration (h : Linked r k n t cfg z s) (p : Horizon r k t)
    (run : Simulates r k t) (view : ViewAt r k t) (dispatch : Dispatches r k t)
    (ret : SendReturns r t) (atS : ConnectPoint root s pad cfg z 0x36c) :
    PollPath r k t cfg (∃ m u z', n < m ∧ Linked r k m t cfg z' u ∧
      NoSend r (k+n) (k+m) ∧ Poll.Preserved z z' ∧
      (ConnectBack root u cfg z' ∨ ConnectPoint root u pad cfg z' 0x36c)) := by
  rcases h.connectToPoll p run view dispatch ret atS with done|⟨l,v,y,lt,here,pre,same,choice⟩
  · exact .cut done
  rcases choice with exit|⟨syn,point⟩
  · exact .returned ⟨l,v,y,lt,here,pre,same,.inl exit⟩
  rcases here.connectPollCall p run point with done|⟨i,a,lo,ask,mid,enter,w⟩
  · exact .cut done
  refine .opening ask enter.frame w syn ?_
  intro j b z' hi reply resp q
  rcases reply.connectAfterPoll p run point enter resp with done|⟨m,u,le,last,post,out⟩
  · exact .cut done
  exact .returned ⟨m,u,z',by omega,last,pre.join (mid.join (q.join post)),same.trans resp.same,out⟩

theorem Linked.closeIteration (h : Linked r k n t cfg z s) (p : Horizon r k t)
    (run : Simulates r k t) (view : ViewAt r k t) (dispatch : Dispatches r k t)
    (atS : ClosePoint root s pad cfg z 0xbd7) :
    PollPath r k t cfg (∃ m u z', n < m ∧ Linked r k m t cfg z' u ∧
      NoSend r (k+n) (k+m) ∧ Poll.Preserved z z' ∧
      (ClosePoint root u pad cfg z' 0xbea ∨ ClosePoint root u pad cfg z' 0xbd7)) := by
  rcases h.closeTick p run view dispatch atS with done|⟨l,v,lt,pre,choice⟩
  · exact .cut done
  rcases choice with ⟨last,exit⟩|⟨a,ask,point,enter,w⟩
  · exact .returned ⟨l,v,z,lt,last,pre,.refl z,.inl exit⟩
  refine .online ask enter.frame w ?_
  intro j b z' hi reply resp q
  rcases reply.closeAfterPoll p run point enter resp with done|⟨m,u,le,last,post,out⟩
  · exact .cut done
  exact .returned ⟨m,u,z',by omega,last,pre.join (q.join post),resp.same,out⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport
