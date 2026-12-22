import Harness.Proofs.HighMainGuestSpec
import Harness.Proofs.HighMainSpec
import Harness.Proofs.ProcessTransportCursorPreserve

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain

open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open AppWalk (Resting)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {s t u : Slot.CPU} {r : KernelRun} {k : Nat} {z : Socket}

theorem Stable.trans (a : Stable s t) (b : Stable t u) : Stable s u :=
  fun x hx => (b x hx).trans (a x hx)

theorem Stable.ofMem (h : t.external = s.external) : Stable s t :=
  fun _ _ => by rw [h]

theorem Stable.above {lo hi : Nat} (ch : Binary.Change s t lo hi)
    (high : 0x100de7db0 ≤ lo) : Stable s t :=
  fun x hx => ch.other x (.inl (by omega))

theorem Stable.transport (h : Stable s t) : SameTransport s t := by
  intro x hx
  apply h
  left
  rcases hx with h | h
  · exact Nat.lt_of_lt_of_le h.2 (by decide)
  · exact Nat.lt_of_lt_of_le h.2 (by decide)

theorem Stable.scrubbed (h : Stable s t) (clean : Secure.Scrubbed s.external) :
    Secure.Scrubbed t.external :=
  ⟨(h Secure.verifiedAddr (.inl (by decide))).trans clean.1,
    (h Secure.connectedAddr (.inl (by decide))).trans clean.2.1,
    (h Secure.startedAddr (.inl (by decide))).trans clean.2.2.1,
    fun i hi => (h _ (.inl (Nat.lt_of_lt_of_le (Code.arenaAddress hi) (by decide)))).trans (clean.2.2.2 i hi)⟩

theorem Stable.rest (h : Stable s t) (before : Resting r k z s) : Resting r k z t := by
  have same := h.transport
  refine ⟨?_,before.idle,h.scrubbed before.cleared,?_⟩
  · refine ⟨(same.load Global.net_stats 64 (by decide)).trans before.socket.tx,
      ?_,fun ne => False.elim (ne before.idle),fun ne => False.elim (ne before.idle),
      ?_,?_⟩
    · unfold StateAt
      rw [same.load Global.state 32 (by decide)]
      exact before.socket.state
    · rw [before.idle]
      simp
    · rw [before.idle]
      simp
  · intro active
    apply (before.address active).kept (n := 6) (by exact Nat.le_refl _)
    intro i hi
    apply h
    right
    rw [History.Machine.addr Secure.accessAddr i (by change 0x100de79a4 + i < 2^64; omega)]
    change 0x100de79a4 ≤ 0x100de79a4 + i ∧ 0x100de79a4 + i < 0x100de7db0
    omega

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain
