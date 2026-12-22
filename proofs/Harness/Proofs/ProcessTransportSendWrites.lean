import Harness.Proofs.ProcessTransportPacketChange

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 650000

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t u : X86.State σ} {top depth lo hi l h : Nat}

structure SendWrites (s t : X86.State σ) (top depth : Nat) : Prop extends
    PacketChange s t 0x10002e000 0x100060128 (top-depth) top where
  guard : ∀ x : Word, ((0x10002e010 ≤ x.toNat ∧ x.toNat < 0x10002e078) ∨
      (0x100060118 ≤ x.toNat ∧ x.toNat < 0x100060128)) →
    PhysicalMemory.read t.external x = PhysicalMemory.read s.external x

theorem SendWrites.join (a : SendWrites s t top depth) (b : SendWrites t u top depth) :
    SendWrites s u top depth :=
  ⟨a.toPacketChange.join b.toPacketChange,fun x ok => (b.guard x ok).trans (a.guard x ok)⟩

theorem SendWrites.still (eq : t.external = s.external) : SendWrites s t top depth :=
  ⟨.still eq,fun _ _ => by rw [eq]⟩

theorem SendWrites.stack (d : Binary.Change s t lo hi)
    (high : 0x100060128 ≤ lo) (start : top-depth ≤ lo) (stop : hi ≤ top) :
    SendWrites s t top depth := by
  refine ⟨⟨d.expand (by omega) stop,?_⟩,?_⟩
  · intro x _ lt
    exact d.other x (.inl (by omega))
  · intro x guard
    exact d.other x (.inl (by omega))

theorem SendWrites.region (d : Binary.Change s t lo hi)
    (high : 0x100060128 ≤ top)
    (area : (0x10002e000 ≤ lo ∧ hi ≤ 0x10002e010) ∨
      (0x10002e078 ≤ lo ∧ hi ≤ 0x100060118)) :
    SendWrites s t top depth := by
  refine ⟨⟨d.expand (by omega) (by omega),?_⟩,?_⟩
  · intro x ge _
    exact d.other x (.inr (by omega))
  · intro x guard
    exact d.other x (by omega)

theorem SendWrites.packet (d : PacketChange s t lo hi l h)
    (start : top-depth ≤ l) (stop : h ≤ top)
    (lower : 0x10002e078 ≤ lo) (upper : hi ≤ 0x100060118)
    (high : 0x100060128 ≤ l) : SendWrites s t top depth := by
  refine ⟨⟨d.toChange.expand (by omega) stop,?_⟩,?_⟩
  · intro x ge lt
    exact d.gap x (by omega) (by omega)
  · intro x guard
    rcases guard with before|after
    · exact d.other x (.inl (by omega))
    · exact d.gap x (by omega) (by omega)

theorem SendWrites.expand (a : SendWrites s t h l)
    (start : top-depth ≤ h-l) (stop : h ≤ top) :
    SendWrites s t top depth :=
  ⟨⟨a.toChange.expand (Nat.le_refl _) stop,
    fun x ge lt => a.gap x ge (Nat.lt_of_lt_of_le lt start)⟩,a.guard⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport
