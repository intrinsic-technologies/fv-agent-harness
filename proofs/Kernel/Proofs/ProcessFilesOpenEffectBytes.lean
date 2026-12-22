import Kernel.Proofs.ProcessFilesOpenEffectCopySpec
import Kernel.Proofs.FamilyPathsMkdirNameLoop

namespace Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen.Effect
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees.ProcessView.Files
open Kernel.Proofs.KernelObjects.Ramfs (inodeAddr_bounds)
open Paths (nameByte nameUpdate)
open Resolve (nameField)
open Direct.ProcessPath (Name)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {m n : Ram} {i j k : Nat} {a : List UInt8}

theorem copiedEarlier (hi : i < 256) (copy : Copied i j m n) (lt : k < j) :
    memLoad n (nameField i + bump k) 8 = memLoad m (nameField i + bump k) 8 := by
  induction copy with
  | stop bound _ =>
    have := inodeAddr_bounds hi
    have := Resolve.field_toNat hi (k := k) (by omega)
    have := Resolve.field_toNat hi (k := _) (Nat.lt_of_le_of_lt bound (by decide : 60 < 64))
    apply read_past
    unfold Separate
    omega
  | step bound _ _ ih =>
    have := inodeAddr_bounds hi
    have := Resolve.field_toNat hi (k := k) (by omega)
    have := Resolve.field_toNat hi (k := _) (Nat.lt_trans bound (by decide : 60 < 64))
    rw [ih (by omega)]
    apply read_past
    unfold Separate
    omega

theorem sourceKept (hi : i < 256) (hj : j < 60) (src : Name m 0x629400 a)
    (v : BitVec 8) : Name (nameUpdate m i j v) 0x629400 a := by
  have eq (k : Nat) (hk : k ≤ a.length) :
      memLoad (nameUpdate m i j v) (0x629400 + BitVec.ofNat 64 k) 8 =
        memLoad m (0x629400 + BitVec.ofNat 64 k) 8 := by
    have := inodeAddr_bounds hi
    have := Resolve.field_toNat hi (k := j) (by omega)
    have := src.bound
    apply read_past
    unfold Separate
    rw [addr_sum 0x629400 k (by simp only [BitVec.reduceToNat]; omega)]
    simp only [BitVec.reduceToNat]
    omega
  exact ⟨src.nonempty,src.bound,src.clean,fun k hk => (eq k (by omega)).trans (src.bytes k hk),
    (eq a.length (by omega)).trans src.nul⟩

theorem sourceAt (src : Name m 0x629400 a) (lt : j < a.length) :
    nameByte m j = a[j].toBitVec ∧ nameByte m j ≠ 0 := by
  have eq : nameByte m j = a[j].toBitVec := by
    unfold nameByte
    rw [BitVec.add_comm]
    exact src.bytes j lt
  refine ⟨eq,fun zero => src.clean ?_⟩
  have h : a[j] = 0 := UInt8.toBitVec_inj.mp (eq.symm.trans zero)
  exact h ▸ List.getElem_mem (l := a) lt

theorem copiedSuffix (hi : i < 256) (copy : Copied i j m n)
    (src : Name m 0x629400 a) (lo : j ≤ a.length) :
    memLoad n (nameField i + bump a.length) 8 = 0 ∧
    ∀ k, j ≤ k → ∀ h : k < a.length, memLoad n (nameField i + bump k) 8 = a[k].toBitVec := by
  induction copy with
  | @stop m j bound last =>
    have eq : j = a.length := by
      rcases last with h | h
      · have := src.bound
        omega
      · exact Nat.le_antisymm lo (Nat.le_of_not_gt fun lt => (sourceAt src lt).2 h)
    subst j
    exact ⟨read_back m (nameField i + bump a.length) (0#8) (by decide) (by decide),
      fun k hk h => by omega⟩
  | @step m n j bound ne rest ih =>
    have lt : j < a.length := by
      apply Nat.lt_of_le_of_ne lo
      intro eq
      apply ne
      unfold nameByte
      rw [BitVec.add_comm,eq]
      exact src.nul
    obtain ⟨nul,copied⟩ := ih (sourceKept hi bound src _) lt
    refine ⟨nul,?_⟩
    intro k le hk
    rcases Nat.eq_or_lt_of_le le with eq | strict
    · subst k
      exact (copiedEarlier hi rest (Nat.lt_succ_self j)).trans
        ((read_back m (nameField i + bump j) (nameByte m j) (by decide) (by decide)).trans
          (sourceAt src lt).1)
    exact copied k strict hk

theorem copiedAt (hi : i < 256) (copy : Copied i 0 m n) (src : Name m 0x629400 a) :
    nameAt n ⟨i,hi⟩ a := by
  have cell (k : Nat) :
      memLoad n (nameField i + bump k) 8 =
        (ramReadByte n (inode ⟨i,hi⟩ + BitVec.ofNat 64 (40+k))).toBitVec := by
    rw [BitVec.ofNat_add,← BitVec.add_assoc,memLoad_8] <;> rfl
  obtain ⟨nul,copied⟩ := copiedSuffix hi copy src (Nat.zero_le _)
  refine ⟨src.bound,src.clean,UInt8.toBitVec_inj.mp ((cell a.length).symm.trans nul),?_⟩
  intro k hk
  exact UInt8.toBitVec_inj.mp ((cell k).symm.trans (copied k (Nat.zero_le _) hk))

theorem copySemantics : CopySemantics := by
  intro m n i a hi copy src
  exact copiedAt hi copy src

end Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen.Effect
