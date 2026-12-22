import Harness.Proofs.ServiceHttpEntry
import Harness.Proofs.ServiceHttpTake

set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs

variable {σ : Type} [PhysicalMemory σ] {s t u : X86.State σ}
    {pos i j lo hi : Nat} {xs ys : Bytes} {bs : List Bytes}

structure RawWrites (s t : X86.State σ) (pos : Nat) (xs : Bytes) : Prop where
  fit : xs ≠ [] → pos + xs.length ≤ bodyMax
  bytes : Resident t.external (bump rawPtr pos) xs
  keep : ∀ i, i < bodyMax → i < pos ∨ pos + xs.length ≤ i →
    PhysicalMemory.read t.external (bump rawPtr i) = PhysicalMemory.read s.external (bump rawPtr i)

theorem rawAddress (h : i < bodyMax) : (bump rawPtr i).toNat = rawPtr.toNat+i := by
  unfold bodyMax at h
  rw [bump,BitVec.toNat_add_of_lt] <;>
    simp only [show rawPtr.toNat = 0x100fe7db0 by rfl,BitVec.toNat_ofNat] <;> omega

theorem RawWrites.empty (h : ∀ i, i < bodyMax →
    PhysicalMemory.read t.external (bump rawPtr i) = PhysicalMemory.read s.external (bump rawPtr i)) :
    RawWrites s t pos [] := ⟨fun eq => False.elim (eq rfl),.nil,fun i lt _ => h i lt⟩

theorem RawWrites.same (h : RawWrites s t pos []) (i : Nat) (lt : i < bodyMax) :
    PhysicalMemory.read t.external (bump rawPtr i) = PhysicalMemory.read s.external (bump rawPtr i) :=
  h.keep i lt (by simp only [List.length_nil]; omega)

theorem RawWrites.fromKeep (h : ∀ a : Word, rawPtr.toNat ≤ a.toNat → a.toNat < 0x1013e7db0 →
    PhysicalMemory.read t.external a = PhysicalMemory.read s.external a) :
    RawWrites s t pos [] := by
  apply RawWrites.empty
  intro i lt
  apply h
  · rw [rawAddress lt]; omega
  · rw [rawAddress lt]
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left lt _) (by decide)

theorem RawWrites.concat (a : RawWrites s t pos xs) (b : RawWrites t u (pos+xs.length) ys) :
    RawWrites s u pos (xs ++ ys) := by
  refine ⟨?_,?_,?_⟩
  · intro ne
    by_cases empty : ys = []
    · rw [empty,List.append_nil] at ne ⊢
      exact a.fit ne
    rw [List.length_append,← Nat.add_assoc]
    exact b.fit empty
  · apply Resident.append
    · intro j lt
      have bound := a.fit (by intro e; simp [e] at lt)
      rw [← bump_add,b.keep _ (by omega) (.inl (by omega)),bump_add]
      exact a.bytes j lt
    · rw [← bump_add]; exact b.bytes
  · intro i lt off
    rw [List.length_append] at off
    rw [b.keep i lt (by omega),a.keep i lt (by omega)]

theorem RawWrites.before (a : RawWrites s t 0 []) (b : RawWrites t u pos xs) :
    RawWrites s u pos xs :=
  ⟨b.fit,b.bytes,fun i lt off => (b.keep i lt off).trans (a.same i lt)⟩

theorem RawWrites.after (a : RawWrites s t pos xs) (b : RawWrites t u 0 []) :
    RawWrites s u pos xs := by
  simpa using a.concat (RawWrites.empty (pos := pos+xs.length) b.same)

def RawResult (s t : X86.State σ) (blocks : List Bytes) : Prop :=
  ∃ written, RawWrites s t 0 written ∧ written.Sublist blocks.flatten

theorem RawResult.around (h : RawResult s t bs) {v : X86.State σ}
    (before : RawWrites u s 0 []) (after : RawWrites t v 0 []) : RawResult u v bs := by
  obtain ⟨written,w,src⟩ := h
  exact ⟨written,(before.before w).after after,src⟩

theorem InputDelta.rawWrites [Bindings] [Translate_Linear_To_Physical.Semantics σ]
    [Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
    (d : InputDelta s t lo hi) (le : lo ≤ rawPtr.toNat) : RawWrites s t 0 [] :=
  .fromKeep fun x left => d.keep x (Nat.le_trans le left)

end JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
