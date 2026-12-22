import Harness.Proofs.ProcessTransportCopy

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 650000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t u : X86.State σ}
    {i j n a b lo hi l h : Nat} {vs : List Word} {bs : Bytes}

structure PacketChange (s t : X86.State σ) (lo hi l h : Nat) : Prop
    extends Binary.Change s t lo h where
  gap : ∀ x : Word, hi ≤ x.toNat → x.toNat < l →
    PhysicalMemory.read t.external x = PhysicalMemory.read s.external x

theorem PacketChange.join (one : PacketChange s t lo hi l h)
    (two : PacketChange t u lo hi l h) : PacketChange s u lo hi l h :=
  ⟨one.toChange.then two.toChange,fun x le lt => (two.gap x le lt).trans (one.gap x le lt)⟩

theorem PacketChange.expand (one : PacketChange s t lo hi l h)
    (start : a ≤ lo) (stop : hi ≤ b) : PacketChange s t a b l h :=
  ⟨one.toChange.expand start (Nat.le_refl _),
    fun x le lt => one.gap x (Nat.le_trans stop le) lt⟩

theorem PacketChange.still (same : t.external = s.external) : PacketChange s t lo hi l h :=
  ⟨.still same,fun _ _ _ => by rw [same]⟩

theorem PacketChange.stack (ch : Binary.Change s t l h) (le : lo ≤ l) :
    PacketChange s t lo hi l h :=
  ⟨ch.expand le (Nat.le_refl _),fun x _ lt => ch.other x (.inl lt)⟩

theorem PacketChange.packet (ch : Binary.Change s t lo hi) (le : hi ≤ h) :
    PacketChange s t lo hi l h :=
  ⟨ch.expand (Nat.le_refl _) le,fun x ge _ => ch.other x (.inr ge)⟩

theorem Copied.change (copy : Copied s t i n vs bs) {dst : Word}
    (dest : gpr s 7 = dst) (fit : dst.toNat + bs.length ≤ (stackPtr s).toNat-16) :
    PacketChange s t dst.toNat (dst.toNat+bs.length)
      ((stackPtr s).toNat-16) (stackPtr s).toNat := by
  obtain ⟨_,d,e⟩ := copy.delta
  rw [dest] at e
  exact (PacketChange.stack d (by omega)).join (PacketChange.packet e (by omega))

end JobChannel.HTTPS.Agent.ServiceElf.Transport
