import Harness.Proofs.ProcessTransportPollResult
import Harness.Proofs.ProcessTransportPollWrites

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t u : X86.State σ}
    {top depth top' depth' lo hi base : Nat}

theorem Writes.join (a : Writes s t top depth) (b : Writes t u top depth) :
    Writes s u top depth :=
  ⟨a.change.then b.change,fun x h l => (b.gap x h l).trans (a.gap x h l),
    fun x h => (b.guard x h).trans (a.guard x h)⟩

theorem Writes.still (mem : t.external = s.external) : Writes s t top depth :=
  ⟨.still mem,by intro x _ _; rw [mem],by intro x _; rw [mem]⟩

theorem Writes.grow (d : Writes s t top depth) (above : top ≤ top')
    (below : top' + depth ≤ top + depth') : Writes s t top' depth' :=
  ⟨d.change.expand (Nat.le_refl _) above,fun x h l => d.gap x h (by omega),d.guard⟩

def NetWrite (lo hi : Nat) : Prop :=
  0x10002e000 ≤ lo ∧ hi ≤ 0x100060118 ∧ (hi ≤ 0x10002e010 ∨ 0x10002e078 ≤ lo)

instance (lo hi : Nat) : Decidable (NetWrite lo hi) := by
  unfold NetWrite
  infer_instance

theorem Writes.net (d : Binary.Change s t lo hi) (high : floor ≤ top)
    (allowed : NetWrite lo hi := by decide) : Writes s t top depth := by
  unfold NetWrite at allowed
  unfold floor at high
  exact ⟨d.expand allowed.1 (by omega),fun x h _ => d.other x (by omega),
    fun x h => d.other x (by omega)⟩

theorem Writes.stack (d : Binary.Change s t lo hi) (heap : floor ≤ lo)
    (endAt : hi ≤ top) (space : top ≤ lo + depth) : Writes s t top depth := by
  unfold floor at heap
  exact ⟨d.expand (by omega) endAt,fun x _ h => d.other x (by omega),
    fun x h => d.other x (by omega)⟩

theorem Writes.ack (d : AckWrites s t top base) (space : top ≤ base + depth) :
    Writes s t top depth := by
  refine ⟨d.change.expand (by decide) (Nat.le_refl _),?_,?_⟩
  · intro x _ _
    apply d.other
    unfold AckRange floor
    omega
  · intro x _
    apply d.other
    unfold AckRange floor
    omega

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll
