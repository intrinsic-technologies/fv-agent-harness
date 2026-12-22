import Kernel.Proofs.KernelTables.ImageElf

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Kernel.Proofs.KernelObjects.ElfLoader

open X86 X86.Machine X86Proofs X86Proofs.Refine

theorem phdr_base_comm (i : Nat) :
    BitVec.ofNat 64 (56 * i) + elfPhdrsAddr = elfPhdrsAddr + BitVec.ofNat 64 (56 * i) :=
  BitVec.add_comm _ _

theorem va_page_start_bounds {va memsz : Word}
    (hmz : 0 < memsz.toNat)
    (hlo : userVaBase.toNat ≤ va.toNat)
    (hhi : va.toNat < userMmapBase.toNat)
    (hend : memsz.toNat ≤ userMmapBase.toNat - va.toNat) :
    let ps : Word := va &&& (0xfffffffffffff000 : Word)
    let se : Word := memsz + va
    ps.toNat % 4096 = 0 ∧
    userVaBase.toNat ≤ ps.toNat ∧
    ps.toNat ≤ va.toNat ∧
    se.toNat = va.toNat + memsz.toNat ∧
    ps.toNat < se.toNat ∧
    se.toNat ≤ userMmapBase.toNat ∧
    se.toNat - ps.toNat ≤ 4096 * 8192 := by
  dsimp only
  rw [bv64_and_page_mask]
  simp only [userVaBase, userMmapBase] at hlo hhi hend ⊢
  bv_omega

theorem map_step_bounds {a se : Word}
    (hmod : a.toNat % 4096 = 0)
    (hlo : userVaBase.toNat ≤ a.toNat)
    (hlt : a.toNat < se.toNat)
    (hhi : se.toNat ≤ userMmapBase.toNat) :
    let a' : Word := a + (0x1000 : Word)
    a'.toNat = a.toNat + 4096 ∧
    a'.toNat % 4096 = 0 ∧
    userVaBase.toNat ≤ a'.toNat := by
  dsimp only
  simp only [userVaBase, userMmapBase] at hlo hhi ⊢
  bv_omega

theorem copy_cur_bounds {va memsz done : Word}
    (hlo : userVaBase.toNat ≤ va.toNat)
    (hhi : va.toNat < userMmapBase.toNat)
    (hend : memsz.toNat ≤ userMmapBase.toNat - va.toNat)
    (hdone : done.toNat < memsz.toNat) :
    let cur : Word := done + va
    userVaBase.toNat ≤ cur.toNat ∧ cur.toNat < userMmapBase.toNat ∧
    (memsz - done).toNat = memsz.toNat - done.toNat := by
  dsimp only
  simp only [userVaBase, userMmapBase] at hlo hhi hend ⊢
  bv_omega

theorem copy_chunk1_bounds (cur remW : Word) (hrem : 0 < remW.toNat) :
    let pageRem : Word := (0x1000 : Word) -
      BitVec.setWidth 64 (BitVec.setWidth 32 cur &&& (0xfff : BitVec 32))
    let c1 : Word := if (!((cmpSpec pageRem remW).CF)) = true then remW else pageRem
    0 < c1.toNat ∧ c1.toNat ≤ 4096 - cur.toNat % 4096 ∧ c1.toNat ≤ remW.toNat := by
  dsimp only
  have hmod : (BitVec.setWidth 64 (BitVec.setWidth 32 cur &&& (0xfff : BitVec 32))).toNat =
      cur.toNat % 4096 := by
    have h4095 : (0xfff : BitVec 32).toNat = 2 ^ 12 - 1 := by decide
    have h1 : (BitVec.setWidth 32 cur &&& (0xfff : BitVec 32)).toNat = cur.toNat % 4096 := by
      rw [BitVec.toNat_and, h4095, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_setWidth]
      have hdiv : 2 ^ 12 ∣ 2 ^ 32 := ⟨2 ^ 20, by decide⟩
      rw [Nat.mod_mod_of_dvd _ hdiv]
    rw [BitVec.toNat_setWidth, h1, Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))]
  have hpr : ((0x1000 : Word) - BitVec.setWidth 64 (BitVec.setWidth 32 cur &&& (0xfff : BitVec 32))).toNat =
      4096 - cur.toNat % 4096 := by
    have hlt4k : cur.toNat % 4096 < 4096 := Nat.mod_lt _ (by decide)
    have h4k : (0x1000 : Word).toNat = 4096 := by decide
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega)), h4k, hmod]
  simp only [refine_norm]
  split
  · rename_i hge
    exact ⟨hrem, by omega, Nat.le_refl _⟩
  · rename_i hlt
    have hlt4k : cur.toNat % 4096 < 4096 := Nat.mod_lt _ (by decide)
    exact ⟨by omega, by omega, by omega⟩

theorem copy_chunk2_bounds {c1 filesz done : Word}
    (hc1 : 0 < c1.toNat) (hfd : done.toNat < filesz.toNat) :
    let fRem : Word := filesz - done
    let c2 : Word := if (cmpSpec c1 fRem).CF = true then c1 else fRem
    0 < c2.toNat ∧ c2.toNat ≤ c1.toNat ∧ c2.toNat ≤ filesz.toNat - done.toNat ∧ c2 ≠ 0 := by
  dsimp only
  have hfr : (filesz - done).toNat = filesz.toNat - done.toNat := BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega))
  simp only [refine_norm]
  split
  · rename_i hlt
    exact ⟨hc1, Nat.le_refl _, by omega, fun h => by rw [h] at hc1; exact absurd hc1 (by decide)⟩
  · rename_i hge
    have hpos : 0 < (filesz - done).toNat := by omega
    exact ⟨hpos, by omega, by omega, fun h => by rw [h] at hpos; exact absurd hpos (by decide)⟩

theorem copy_done_step {done chunk memsz : Word}
    (hdone : done.toNat < memsz.toNat) (hc_pos : 0 < chunk.toNat)
    (hc_le : chunk.toNat ≤ memsz.toNat - done.toNat) :
    (done + chunk).toNat = done.toNat + chunk.toNat ∧
    (done + chunk).toNat ≤ memsz.toNat ∧
    memsz.toNat - (done + chunk).toNat < memsz.toNat - done.toNat := by
  have hm := memsz.isLt
  have hadd : (done + chunk).toNat = done.toNat + chunk.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  exact ⟨hadd, by omega, by omega⟩

end Kernel.Proofs.KernelObjects.ElfLoader
