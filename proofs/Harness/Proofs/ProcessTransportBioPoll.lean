import Harness.Proofs.ProcessTransportBioIteration
import Harness.Proofs.ProcessTransportPollResult

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Bio
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open _root_.Harness.Spec.Headline (WireFromTls)
open _root_.Harness.Proofs.Headline.Transport
open Kernel.Spec.PacketFilter (FilterConfig)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3
local notation "Fr" => Launch.Machine.Frame

attribute [local irreducible] _root_.Harness.Spec.Runtime.Run.state

variable {r : KernelRun} {k n t : Nat} {cfg : FilterConfig}
    {s a u : Slot.CPU} {z z' : Socket} {peer : Peer}
    {cut used j retPc : Nat} {ptr : Word} {bs rest : Bytes}

theorem Called.online (h : Called a s cfg z peer cut ptr bs rest used 35 j retPc)
    (back : Poll.Online s u retPc [] cfg z z') :
    ∃ p, SameOffer z z' ∧ Resumed a u cfg z' p cut ptr bs rest used retPc := by
  obtain ⟨p,remote⟩ := back.peer
  have writes : SendWrites s u (stackPtr s).toNat 280 :=
    ⟨⟨back.writes.change,fun x le lt => back.writes.gap x le (by omega)⟩,
      back.writes.guard⟩
  exact ⟨p,⟨back.same.seed,back.same.prior,back.same.input⟩,
    h.resume (atFrame back.frame) back.sp back.saved writes (by decide)
      back.route back.socket remote back.online back.reach back.same.pending back.failed⟩

theorem Callee.ofOnline
    (run : ∀ {n : Nat} {s : Slot.CPU} {z : Socket} {peer : Peer},
      Linked r k n t cfg z s → Fr s j 35 [pcAt retPc] →
      GlobalAccess s → SendRoute s cfg → SocketAt s z → PeerAt s peer →
      z.phase = .online → Reach cfg z →
      WireFromTls r t ∨ ∃ m u z', n ≤ m ∧ Linked r k m t cfg z' u ∧
        Poll.Online s u retPc [] cfg z z' ∧ InsideBio r (k+n) (k+m)) :
    Callee r k t cfg j retPc := by
  intro a s n z peer cut ptr bs rest used h link
  have st := h.state
  rcases run link h.frame st.access st.route st.socket st.link st.pending.online
      st.pending.reach with done | ⟨m,u,z',le,after,back,quiet⟩
  · exact .inl done
  obtain ⟨p,same,resume⟩ := h.online back
  exact .inr ⟨m,u,z',p,le,after,quiet,same,resume⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Bio
