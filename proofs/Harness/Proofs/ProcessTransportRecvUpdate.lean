import Harness.Proofs.ProcessTransportBioInterior
import Harness.Proofs.ProcessTransportRecvControl
import Harness.Proofs.ProcessTransportRecvLink
import Harness.Proofs.ProcessTransportPollSend

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Recv
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Spec.Headline (WireFromTls)
open Kernel.Spec.PacketFilter (FilterConfig)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {k n t : Nat} {cfg : FilterConfig}
    {s u : Slot.CPU} {z : Socket} {p : Peer} {vs : List Word} {ok : Bool}

theorem Updated.ofSend (ret : SendResult s u 0xed6 vs cfg ok)
    (reach : Reach cfg z) (net : NetworkAt s cfg z p) (online : z.phase = .online) :
    Updated s u vs cfg z (if ok then xportRecv cfg z p.rcvNxt p.window else z) p := by
  have post := ret.control reach net.sock online p.rcvNxt p.window false
  refine ⟨ret.frame,ret.sp,ret.saved,ret.writes.poll,?_,
    ⟨p,post,ret.peer net.peer,ret.route,ret.access⟩,ret.dead⟩
  cases ok
  · exact .inl rfl
  · exact .inr rfl

theorem Updated.returned (link : Linked r k n t cfg z s) (net : NetworkAt s cfg z p)
    (online : z.phase = .online)
    (send : WireFromTls r t ∨ ∃ m u, ∃ ok : Bool, n < m ∧
      Linked r k m t cfg (if ok then _root_.Harness.Proofs.Headline.Transport.step cfg z
        (.update p.rcvNxt p.window) else z) u ∧ InsideBio r (k+n) (k+m) ∧
      SendResult s u 0xed6 vs cfg ok) :
    WireFromTls r t ∨ ∃ m u z', n ≤ m ∧ Linked r k m t cfg z' u ∧
      Updated s u vs cfg z z' p ∧ NoSend r (k+n) (k+m) := by
  rcases send with done | ⟨m,v,success,lt,last,quiet,ret⟩
  · exact .inl done
  · exact .inr ⟨m,v,_,Nat.le_of_lt lt,last,.ofSend ret link.reach net online,quiet.toNoSend⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Recv
