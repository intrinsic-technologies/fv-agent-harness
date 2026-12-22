import Kernel.Proofs.KernelObjects.ElfLoader

namespace Kernel.Proofs.Direct.ProcRecovery

open X86.Machine X86Proofs X86Proofs.Refine Kernel.Proofs.KernelObjects.ElfLoader
set_option autoImplicit false

def HeaderAccepted (m : Ram) (ph size : Word) : Prop :=
  let filesz := phFilesz m ph
  let memsz := phMemsz m ph
  let off := phOff m ph
  let va := phVa m ph
  condHolds 7 (cmpSpec filesz memsz) = false ∧
  (testFlags (memsz &&& memsz)).ZF.getD false = false ∧
  condHolds 2 (subSpec size off).2 = false ∧
  condHolds 7 (cmpSpec filesz (size - off)) = false ∧
  condHolds 2 (cmpSpec (0xfffffffefe000000 + va) 0xfffffffffe000000) = false ∧
  condHolds 7 (cmpSpec memsz (userMmapBase - va)) = false

private theorem no_ja (x y : Word) :
    condHolds 7 (cmpSpec x y) = false ↔ x.toNat ≤ y.toNat := by
  rw [condHolds_7, cmpSpec_CF, cmpSpec_ZF, toNat_lt_or_beq]
  simp

private theorem no_jb (va : Word) :
    condHolds 2 (cmpSpec (0xfffffffefe000000 + va) 0xfffffffffe000000) = false ↔
      userVaBase.toNat ≤ va.toNat ∧ va.toNat < userMmapBase.toNat := by
  rw [condHolds_2, cmpSpec_CF, decide_eq_false_iff_not, BitVec.add_comm,
    ← check_phdr_va_range_iff]
  rfl

theorem headerAccepted_iff (m : Ram) (ph size : Word) :
    HeaderAccepted m ph size ↔ PhdrValid m ph size := by
  unfold HeaderAccepted PhdrValid
  dsimp only
  rw [no_jb]
  simp only [no_ja, BitVec.and_self, testFlags_ZF, beq_eq_false_iff_ne,
    condHolds_2, subSpec_CF, decide_eq_false_iff_not, Nat.not_lt]
  constructor
  · rintro ⟨sz, nz, off, file, ⟨lo, hi⟩, room⟩
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr off)] at file
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (Nat.le_of_lt hi))] at room
    exact ⟨sz, by bv_omega, off, file, lo, hi, room⟩
  · rintro ⟨sz, nz, off, file, lo, hi, room⟩
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr off),
      BitVec.toNat_sub_of_le (BitVec.le_def.mpr (Nat.le_of_lt hi))]
    exact ⟨sz, by bv_omega, off, file, ⟨lo, hi⟩, room⟩

theorem HeaderAccepted.segment_end {m : Ram} {ph size : Word}
    (h : HeaderAccepted m ph size) :
    let va := phVa m ph
    let len := phMemsz m ph
    (len + va).toNat = va.toNat + len.toNat ∧
    userVaBase.toNat < (len + va).toNat ∧
    (len + va).toNat ≤ userMmapBase.toNat := by
  obtain ⟨_, nz, _, _, lo, hi, fit⟩ := (headerAccepted_iff m ph size).mp h
  obtain ⟨_, _, _, eq, _, top, _⟩ := va_page_start_bounds nz lo hi fit
  exact ⟨eq, by rw [eq]; omega, top⟩

end Kernel.Proofs.Direct.ProcRecovery
