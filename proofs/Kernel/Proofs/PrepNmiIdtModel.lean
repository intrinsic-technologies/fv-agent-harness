import Kernel.Proofs.PrepNmiIdtBytes
import Kernel.Proofs.ByteFrame

noncomputable section

namespace Kernel.Proofs.Direct.PrepNmi.Idt
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

variable {m r : Ram}

theorem initial (h : Bytes m 0x1201000 4096 (fun _ => 0)) : Filled 0 m := by
  refine ⟨fun _ lt => False.elim (by omega),?_⟩
  intro p lo hi
  have eq : BitVec.ofNat 64 (0x1201000 + (p.toNat - 0x1201000)) = p := by
    rw [Nat.add_sub_cancel' (by omega : 0x1201000 ≤ p.toNat)]
    simp
  have val := h (p.toNat - 0x1201000) (by omega)
  rw [eq] at val
  exact val

private def writeDesc (m : Ram) (v : Fin 32) :=
  let a := 0x1201000#64 + BitVec.ofNat 64 (16 * v.val)
  ramWriteU64 (ramWriteU64 m a (words v).1) (a+8) (words v).2

private def modelPage (m : Ram) :=
  (List.finRange 32).foldl writeDesc (ramWriteZeros m 0x1201000 4096)

private def modelTail (m : Ram) :=
  let m := ramWriteZeros m 0x1202000 104
  let m := ramWriteU64 m 0x1202004 0x1240000
  let m := ramWriteU64 m 0x1202024 0x1220000
  let m := ramWriteU64 m 0x120202c 0x1209000
  let m := ramWriteU16 m 0x1202066 0x68
  Nat.fold 8193 (fun i _ acc =>
    PhysicalMemory.write acc (0x1202068#64 + BitVec.ofNat 64 i) 0xff) m

private theorem writeDesc_eq (m : Ram) (v : Fin 32) :
    writeDesc m v =
      ramWriteU64 (ramWriteU64 m (dest v) (words v).1) (dest v + 8) (words v).2 := by
  unfold writeDesc dest
  rw [BitVec.ofNat_add]

private theorem write_current (m : Ram) (v : Fin 32) : Entry (writeDesc m v) v (words v) := by
  have lo := dest_nat v
  have hi := upper_nat v
  rw [writeDesc_eq]
  have hf := Frame.u64 (ramWriteU64 m (dest v) (words v).1) (words v).2
    (show Apart (fun p => p.toNat < (dest v + 8).toNat) (dest v + 8) 8 from
      ⟨by omega,fun _ h => .inl h⟩)
  refine ⟨(written_word _ _ _).frame hf ?_,written_word _ _ _⟩
  intro j hj
  rw [addr_sum _ _ (by omega)]
  omega

private theorem write_keep (m : Ram) (i : Fin 32) {P : Addr → Prop}
    (sep : Apart P (dest i) 16) : Frame P m (writeDesc m i) := by
  rw [writeDesc_eq]
  exact (Frame.u64 _ _ (sep.first 8 (by decide))).trans
    (Frame.u64 _ _ (sep.sub 8 8 (by decide) (by decide)))

private theorem write_other {i v : Fin 32} (ne : i ≠ v) (h : Entry m v (words v)) :
    Entry (writeDesc m i) v (words v) := by
  let P := fun p : Addr => (dest v).toNat ≤ p.toNat ∧ p.toNat < (dest v).toNat + 16
  have iv := dest_nat i
  have vv := dest_nat v
  have sep : Apart P (dest i) 16 := by
    refine ⟨by omega,fun p hp => ?_⟩
    unfold P at hp
    omega
  exact h.frame (write_keep _ _ sep) fun _ lo hi => ⟨lo,hi⟩

private theorem installed_entry (m : Ram) (v : Fin 32) (xs : List (Fin 32))
    (h : v ∈ xs ∨ Entry m v (words v)) : Entry (xs.foldl writeDesc m) v (words v) := by
  induction xs generalizing m with
  | nil => exact h.resolve_left (by simp)
  | cons i xs ih =>
    apply ih
    by_cases eq : i = v
    · subst i
      exact .inr (write_current _ _)
    · rcases h with hit | haveEntry
      · exact .inl ((List.mem_cons.mp hit).resolve_left (Ne.symm eq))
      · exact .inr (write_other eq haveEntry)

private theorem model_complete (m : Ram) : Complete (modelPage m) := by
  constructor
  · intro v
    exact installed_entry _ v (List.finRange 32) (.inl (List.mem_finRange v))
  · let P := fun p : Addr => 0x1201200 ≤ p.toNat
    have hf : Frame P (ramWriteZeros m 0x1201000 4096) (modelPage m) := by
      apply Frame.list
      intro i _ t
      have := dest_nat i
      exact write_keep t i ⟨by omega,fun _ hp => .inr (by unfold P at hp; omega)⟩
    intro p lo hi
    rw [hf p lo,writeZeros_eq,peek_put _ _ _ _ _ (by decide)]
    exact ite_eq_left ⟨show 0x1201000 ≤ p.toNat by omega,hi⟩

private theorem above {a : Addr} {n : Nat}
    (h : 0x1202000 ≤ a.toNat ∧ a.toNat + n ≤ 2^64) : Apart page a n :=
  ⟨h.2,fun _ hp => .inl (Nat.lt_of_lt_of_le hp.2 h.1)⟩

private theorem untouched (m : Ram) : Frame page m (modelTail m) := by
  unfold modelTail
  apply Frame.addFold
  · intro i hi r
    have sep : Apart page 0x1202068 8193 := above (by decide)
    exact Frame.write _ _ _ ((sep.sub i 1 (by decide) hi).not_mem (by decide))
  apply Frame.add16 (above (by decide))
  iterate 3 apply Frame.add64 (above (by decide))
  exact Frame.zeros _ (above (by decide))

theorem tables_complete (m : Ram) : Complete (Descriptors.tables m) := by
  unfold Descriptors.tables
  exact (model_complete _).frame (untouched _)

private theorem compare_word {a w : Addr} (h : WordAt m a w) (k : WordAt r a w)
    {p : Addr} (lo : a.toNat ≤ p.toNat) (hi : p.toNat < a.toNat + 8) : peek m p = peek r p := by
  have eq : a + BitVec.ofNat 64 (p.toNat - a.toNat) = p := by
    calc
      _ = BitVec.ofNat 64 a.toNat + BitVec.ofNat 64 (p.toNat - a.toNat) := by simp
      _ = p := by rw [← BitVec.ofNat_add,Nat.add_sub_cancel' lo]; simp
  have len : p.toNat - a.toNat < 8 := by omega
  exact eq ▸ (h _ len).trans (k _ len).symm

theorem Complete.compare (h : Complete m) (k : Complete r) :
    Frame (Window 0x1201000 4096) r m := by
  intro p hp
  unfold Window at hp
  by_cases pad : 0x1201200 ≤ p.toNat
  · exact (h.padding p pad hp.2).trans (k.padding p pad hp.2).symm
  let v : Fin 32 := ⟨(p.toNat - 0x1201000) / 16,by omega⟩
  have off : v.val = (p.toNat - 0x1201000) / 16 := rfl
  have lo := dest_nat v
  have hi := upper_nat v
  by_cases first : p.toNat < (dest v).toNat + 8
  · exact compare_word (h.entry v).1 (k.entry v).1 (by omega) first
  · exact compare_word (h.entry v).2 (k.entry v).2 (by omega) (by omega)

theorem Complete.tables (h : Complete m) (r : Ram) :
    Frame (Window 0x1201000 4096) (Descriptors.tables r) m :=
  h.compare (tables_complete r)

end Kernel.Proofs.Direct.PrepNmi.Idt
