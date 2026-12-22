import X86Proofs.Refine.Lemma.Norm
import X86Proofs.Instructions.Branch.Cond

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Kernel.Proofs.KernelObjects.ElfLoader

open X86 X86.Machine X86Proofs X86Proofs.Refine

abbrev Word := BitVec 64

abbrev elfEhdrAddr : Word := 0x629580

abbrev elfPhdrsAddr : Word := 0x6295c0

abbrev negEnoexec : Word := 0xfffffffffffffff8
abbrev negEnomem  : Word := 0xfffffffffffffff4

abbrev userVaBase   : Word := 0x100000000
abbrev userMmapBase : Word := 0x102000000

def elfSrcKind (m : Ram) (s : Word) : BitVec 32 := memLoad m s 32
def elfSrcIno  (m : Ram) (s : Word) : BitVec 32 := memLoad m (s + 4) 32
def elfSrcPa   (m : Ram) (s : Word) : Word      := memLoad m (s + 8) 64
def elfSrcSize (m : Ram) (s : Word) : Word      := memLoad m (s + 16) 64

def phType   (m : Ram) (ph : Word) : BitVec 32 := memLoad m ph 32
def phOff    (m : Ram) (ph : Word) : Word      := memLoad m (ph + 8) 64
def phVa     (m : Ram) (ph : Word) : Word      := memLoad m (ph + 16) 64
def phFilesz (m : Ram) (ph : Word) : Word      := memLoad m (ph + 32) 64
def phMemsz  (m : Ram) (ph : Word) : Word      := memLoad m (ph + 40) 64

def PhdrValid (m : Ram) (ph fsize : Word) : Prop :=
  let off := phOff m ph
  let va := phVa m ph
  let filesz := phFilesz m ph
  let memsz := phMemsz m ph
  filesz.toNat ≤ memsz.toNat ∧
  0 < memsz.toNat ∧
  off.toNat ≤ fsize.toNat ∧
  filesz.toNat ≤ fsize.toNat - off.toNat ∧
  userVaBase.toNat ≤ va.toNat ∧
  va.toNat < userMmapBase.toNat ∧
  memsz.toNat ≤ userMmapBase.toNat - va.toNat

def EhdrMagicValid (m : Ram) : Prop :=
  memLoad m elfEhdrAddr 8 = 0x7f ∧
  memLoad m (elfEhdrAddr + 1) 8 = 0x45 ∧
  memLoad m (elfEhdrAddr + 2) 8 = 0x4c ∧
  memLoad m (elfEhdrAddr + 3) 8 = 0x46 ∧
  memLoad m (elfEhdrAddr + 4) 8 = 0x02 ∧
  memLoad m (elfEhdrAddr + 5) 8 = 0x01 ∧
  memLoad m (elfEhdrAddr + 16) 16 = 0x0002 ∧
  memLoad m (elfEhdrAddr + 18) 16 = 0x003e ∧
  memLoad m (elfEhdrAddr + 54) 16 = 0x0038 ∧
  1 ≤ (memLoad m (elfEhdrAddr + 56) 16).toNat ∧
  (memLoad m (elfEhdrAddr + 56) 16).toNat ≤ 16

def ValidatedPhdrs (m : Ram) (phnum : Nat) (fsize : Word) : Prop :=
  1 ≤ phnum ∧ phnum ≤ 16 ∧
  ∀ i : Nat, i < phnum →
    let ph := elfPhdrsAddr + BitVec.ofNat 64 (56 * i)
    phType m ph ≠ 2 ∧ phType m ph ≠ 3 ∧ (phType m ph = 1 → PhdrValid m ph fsize)

def ValidatedElf (m : Ram) (fsize info : Word) : Prop :=
  EhdrMagicValid m ∧
  ∃ phnum : Nat,
    ValidatedPhdrs m phnum fsize ∧
    memLoad m (info + 16) 32 = BitVec.ofNat 32 phnum ∧
    userVaBase.toNat ≤ (memLoad m info 64).toNat ∧
    (memLoad m info 64).toNat < userMmapBase.toNat ∧
    (memLoad m (info + 8) 64).toNat % 4096 = 0 ∧
    userVaBase.toNat < (memLoad m (info + 8) 64).toNat ∧
    (memLoad m (info + 8) 64).toNat ≤ userMmapBase.toNat

theorem check_phdr_va_range_iff (va : Word) :
    ¬ ((va + 0xfffffffefe000000 : Word) < 0xfffffffffe000000) ↔
      userVaBase.toNat ≤ va.toNat ∧ va.toNat < userMmapBase.toNat := by
  simp only [userVaBase, userMmapBase]
  bv_omega

theorem setWidth8_mergeGPR8 (v : BitVec 8) (x : Word) :
    (mergeGPR 8 v x).setWidth 8 = v := by
  rw [setWidth_mergeGPR v x (Nat.le_refl _) (by decide), BitVec.setWidth_eq]

theorem bv32_and_neg2 (x : BitVec 32) :
    (x &&& (0xfffffffe : BitVec 32)) = (x >>> 1) <<< 1 := by
  have hmask : (0xfffffffe : BitVec 32) = ~~~(1 : BitVec 32) := by decide
  rw [hmask]
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp only [BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_shiftLeft,
    BitVec.getElem_ushiftRight]
  cases i with
  | zero => simp
  | succ j =>
    have h1 : (1 : BitVec 32)[j + 1] = false := by
      change Nat.testBit 1 (j + 1) = false
      apply Nat.testBit_lt_two_pow
      calc 1 < 2 ^ 1 := by decide
        _ ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hlt : ¬ (j + 1 < 1) := by omega
    have hadd : 1 + (j + 1 - 1) = j + 1 := by omega
    rw [h1, hadd, BitVec.getLsbD_eq_getElem hi]
    simp only [Bool.not_false, Bool.and_true, hlt, decide_false, Bool.true_and]

theorem bv64_and_page_mask (x : Word) :
    (x &&& (0xfffffffffffff000 : Word)) = (x >>> 12) <<< 12 := by
  have hmask : (0xfffffffffffff000 : Word) = ~~~(0xfff : Word) := by decide
  rw [hmask]
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp only [BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_shiftLeft,
    BitVec.getElem_ushiftRight]
  by_cases hlt : i < 12
  · have h1 : (0xfff : Word)[i] = true := by
      change Nat.testBit (2 ^ 12 - 1) i = true
      rw [Nat.testBit_two_pow_sub_one]
      exact decide_eq_true hlt
    rw [h1]
    simp only [Bool.not_true, Bool.and_false, hlt, decide_true, Bool.false_and]
  · have hge : 12 ≤ i := by omega
    have h1 : (0xfff : Word)[i] = false := by
      change Nat.testBit 4095 i = false
      apply Nat.testBit_lt_two_pow
      calc 4095 < 2 ^ 12 := by decide
        _ ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hge
    have hadd : 12 + (i - 12) = i := by omega
    rw [h1, hadd, BitVec.getLsbD_eq_getElem hi]
    simp only [Bool.not_false, Bool.and_true, hlt, decide_false, Bool.true_and]

theorem type_dyn_or_interp_iff (t : BitVec 32) :
    (t &&& (0xfffffffe : BitVec 32)) = 2 ↔ t = 2 ∨ t = 3 := by
  rw [bv32_and_neg2]
  bv_omega

theorem brk_align_bounds {b : Word} (hlo : userVaBase.toNat < b.toNat)
    (hhi : b.toNat ≤ userMmapBase.toNat) :
    let a : Word := (b + 0xfff) &&& 0xfffffffffffff000
    a.toNat % 4096 = 0 ∧ userVaBase.toNat < a.toNat ∧ a.toNat ≤ userMmapBase.toNat := by
  dsimp only
  rw [bv64_and_page_mask]
  simp only [userVaBase, userMmapBase] at hlo hhi ⊢
  bv_omega

theorem oob_flag_or_eq_zero_iff (sz off len : Word) :
    ((if (sz - off).toNat < len.toNat then (1 : BitVec 8) else 0) |||
      (if sz.toNat < off.toNat then (1 : BitVec 8) else 0)) = 0 ↔
    off.toNat ≤ sz.toNat ∧ len.toNat ≤ sz.toNat - off.toNat := by
  by_cases h1 : sz.toNat < off.toNat <;> by_cases h2 : (sz - off).toNat < len.toNat
  · simp only [h1, h2, ↓reduceIte]; exact ⟨fun h => absurd h (by decide), fun h => by omega⟩
  · simp only [h1, h2, ↓reduceIte]; exact ⟨fun h => absurd h (by decide), fun h => by omega⟩
  · simp only [h1, h2, ↓reduceIte]; exact ⟨fun h => absurd h (by decide), fun h => by exfalso; bv_omega⟩
  · simp only [h1, h2, ↓reduceIte]; exact ⟨fun _ => ⟨by omega, by bv_omega⟩, fun _ => by decide⟩

theorem phnum_range_iff_eval (ph : BitVec 16) :
    ¬ ((BitVec.setWidth 16 (BitVec.setWidth 32 (BitVec.setWidth 64 ph - 17))).toNat < (65520 : BitVec 16).toNat) ↔
      1 ≤ ph.toNat ∧ ph.toNat ≤ 16 := by
  bv_omega

theorem phdrs_byte_len (ph : BitVec 16) (_hlo : 1 ≤ ph.toNat) (hhi : ph.toNat ≤ 16) :
    BitVec.setWidth 64 (BitVec.setWidth 16 (BitVec.setWidth 32 (BitVec.setWidth 64 ph) * 56)) =
      BitVec.ofNat 64 (56 * ph.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_mul, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (a := ph.toNat) (b := 2 ^ 64) (by omega),
      Nat.mod_eq_of_lt (a := ph.toNat) (b := 2 ^ 32) (by omega),
      show (56 : BitVec 32).toNat = 56 by decide,
      Nat.mod_eq_of_lt (a := ph.toNat * 56) (b := 2 ^ 32) (by omega),
      Nat.mod_eq_of_lt (a := ph.toNat * 56) (b := 2 ^ 16) (by omega),
      Nat.mod_eq_of_lt (a := ph.toNat * 56) (b := 2 ^ 64) (by omega),
      Nat.mod_eq_of_lt (a := 56 * ph.toNat) (b := 2 ^ 64) (by omega)]
  omega

theorem phdr_addr_toNat {i : Nat} {d : Word} {n : Nat} (hi : i < 16) (hd : d.toNat + n ≤ 56) :
    (BitVec.ofNat 64 (56 * i) + d).toNat = 56 * i + d.toNat := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (a := 56 * i) (b := 2 ^ 64) (by omega)]
  exact Nat.mod_eq_of_lt (by omega)

theorem phdr_next_eq (i : Nat) :
    elfPhdrsAddr + BitVec.ofNat 64 (56 * i) + 56 = elfPhdrsAddr + BitVec.ofNat 64 (56 * (i + 1)) := by
  have h : BitVec.ofNat 64 (56 * i) + (56 : Word) = BitVec.ofNat 64 (56 * (i + 1)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mul_add, Nat.mul_one]
    rw [show (56 : Word).toNat = 56 by decide, Nat.mod_add_mod]
  rw [BitVec.add_assoc, h]

theorem loop_step_cmp_iff {phnum i rem' : Nat} (hph : phnum ≤ 16) (hsum : i + (rem' + 1) = phnum) :
    ((0 : Word) - BitVec.ofNat 64 phnum + BitVec.ofNat 64 (i + 1) + 1 = 1) ↔ rem' = 0 := by
  bv_omega

theorem phdr_toNat_eq {i : Nat} {d : Word} {n : Nat} (hi : i < 16) (hd : d.toNat + n ≤ 56) :
    (elfPhdrsAddr + BitVec.ofNat 64 (56 * i) + d).toNat = 0x6295c0 + 56 * i + d.toNat := by
  rw [BitVec.add_assoc, BitVec.toNat_add, phdr_addr_toNat hi hd, show elfPhdrsAddr.toNat = 0x6295c0 by decide]
  exact (Nat.mod_eq_of_lt (a := 0x6295c0 + (56 * i + d.toNat)) (b := 2 ^ 64) (by omega)).trans (by omega)

theorem phdr0_toNat_eq {i : Nat} (hi : i < 16) :
    (elfPhdrsAddr + BitVec.ofNat 64 (56 * i)).toNat = 0x6295c0 + 56 * i := by
  have h := phdr_toNat_eq (i := i) (d := 0) (n := 0) hi (by decide)
  rw [show (elfPhdrsAddr + BitVec.ofNat 64 (56 * i) + 0 : Word) =
    elfPhdrsAddr + BitVec.ofNat 64 (56 * i) by bv_omega] at h
  simpa using h

theorem validate_ok_flag_iff (nload eok : BitVec 32) (dil : BitVec 8)
    (hdil : dil = 0 ∨ dil = 1) :
    ((((if nload = 0 then (1 : BitVec 8) else 0) ||| dil |||
       (if eok = 0 then (1 : BitVec 8) else 0)) &&& (1 : BitVec 8)) = 0) ↔
    (nload ≠ 0 ∧ dil = 0 ∧ eok ≠ 0) := by
  rcases hdil with rfl | rfl <;> by_cases h1 : nload = 0 <;> by_cases h2 : eok = 0 <;>
    simp only [h1, h2, ↓reduceIte, ne_eq, not_true_eq_false, not_false_eq_true,
      and_true, and_false, false_and, true_and, iff_false, iff_true] <;> decide

theorem validatedElf_entry_brk_bounds {m : Ram} {fsize info : Word}
    (hv : ValidatedElf m fsize info) :
    userVaBase.toNat ≤ (memLoad m info 64).toNat ∧
    (memLoad m info 64).toNat < userMmapBase.toNat ∧
    (memLoad m (info + 8) 64).toNat % 4096 = 0 ∧
    userVaBase.toNat < (memLoad m (info + 8) 64).toNat ∧
    (memLoad m (info + 8) 64).toNat ≤ userMmapBase.toNat := by
  obtain ⟨_, _, _, _, h1, h2, h3, h4, h5⟩ := hv
  exact ⟨h1, h2, h3, h4, h5⟩

end Kernel.Proofs.KernelObjects.ElfLoader
