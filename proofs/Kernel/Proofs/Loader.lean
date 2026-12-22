import Kernel.Proofs.Memory
import Kernel.Proofs.Chunks

noncomputable section

namespace Kernel.Proofs.Direct
open X86.Machine Kernel.Spec.Layout Kernel.Spec.Elf Kernel.Spec.PinnedKernel
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

def segment (bytes : ByteArray) (ph : Elf64Phdr) (m : Ram) : Ram :=
  let r := put m ph.pPaddr ph.pFilesz (fun i => baByte bytes (ph.pOffset+i))
  put r (ph.pPaddr+ph.pFilesz) (ph.pMemsz-ph.pFilesz) (fun _ => 0)

theorem load_one {b : ByteArray} {r : PhysRange} {n i : Nat} {p : Elf64Phdr}
    (m : Ram) (hi : i < n) (header : parsePhdr b i = p) (load : p.isLoad = true)
    (space : p.pFilesz ≤ p.pMemsz) (file : p.pOffset + p.pFilesz ≤ b.size)
    (lo : r.base.toNat ≤ p.pPaddr) (upper : p.pPaddr + p.pMemsz ≤ r.base.toNat + r.size) :
    loadElf64Phdrs b r n i m = loadElf64Phdrs b r n (i+1) (segment b p m) := by
  subst p
  conv => lhs; unfold loadElf64Phdrs
  simp only [hi, ↓reduceDIte, load, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte, Nat.not_lt.mpr space, Nat.not_lt.mpr file, Nat.not_lt.mpr lo,
    Nat.not_lt.mpr upper, decide_false, Bool.or_self]
  simp only [segment, put, BitVec.ofNat_add, BitVec.add_assoc]

structure SameHeaders (b : ByteArray) : Prop where
  size : b.size = 69456
  identity :
      (baByte b 0 != 0x7F || baByte b 1 != 0x45 || baByte b 2 != 0x4C || baByte b 3 != 0x46 ||
       baByte b 4 != 2 || baByte b 5 != 1 || baByte b 6 != 1 || baU16LE b 18 != 62 ||
       baU16LE b 54 != 56) = false
  entry : elfEntry b = 0x200020
  count : elfPhCount b = 3
  phoff : baU64LE b 32 = 64
  text : parsePhdr b 0 = textSeg
  ro : parsePhdr b 1 = roSeg
  data : parsePhdr b 2 = dataSeg

def loadSegments (b : ByteArray) (m : Ram) : Ram :=
  segment b dataSeg (segment b roSeg (segment b textSeg m))

theorem SameHeaders.load {b : ByteArray} (h : SameHeaders b) (m : Ram) :
    loadElf64 b c6iMetalLayout.kernelCode m = some (loadSegments b m, 0x200020#64) := by
  unfold loadElf64
  rw [h.size, h.identity]
  simp only [h.entry, h.count, h.phoff,
    show ¬ (69456 < 64) by decide, Bool.false_eq_true, ↓reduceIte,
    show ((3 == 0) || decide (64 + 3 * 56 > 69456)) = false by decide]
  rw [load_one _ (by decide) h.text (by decide) (by decide)
        (by rw [h.size]; decide) (by decide) (by decide),
      load_one _ (by decide) h.ro (by decide) (by decide)
        (by rw [h.size]; decide) (by decide) (by decide),
      load_one _ (by decide) h.data (by decide) (by decide)
        (by rw [h.size]; decide) (by decide) (by decide)]
  unfold loadElf64Phdrs
  rw [dite_eq_right (by decide)]
  rfl

variable [Kernel.Proofs.NetworkConfig]

theorem pinnedHeaders : SameHeaders image :=
  ⟨image_size, image_identity, image_entry, image_count, image_phoff, image_text, image_ro, image_data⟩

def loaded (m : Ram) : Ram :=
  segment image dataSeg (segment image roSeg (segment image textSeg m))

theorem load_selected (m : Ram) :
    loadElf64 image c6iMetalLayout.kernelCode m = some (loaded m, 0x200020#64) :=
  pinnedHeaders.load m

omit [Kernel.Proofs.NetworkConfig] in
theorem peek_segment (b : ByteArray) (s : Elf64Phdr) (m : Ram) (a : Addr)
    (h₁ : s.pFilesz ≤ s.pMemsz) (h₂ : s.pPaddr + s.pMemsz ≤ 2^64) :
    peek (segment b s m) a =
      if s.pPaddr ≤ a.toNat ∧ a.toNat < s.pPaddr + s.pFilesz then
        some (baByte b (s.pOffset + (a.toNat-s.pPaddr)))
      else if s.pPaddr + s.pFilesz ≤ a.toNat ∧ a.toNat < s.pPaddr + s.pMemsz then
        some 0
      else peek m a := by
  unfold segment
  rw [peek_put _ _ _ _ _ (by omega), peek_put _ _ _ _ _ (by omega)]
  split
  · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  · rw [ite_eq_right (c := s.pPaddr + s.pFilesz ≤ a.toNat ∧
         a.toNat < s.pPaddr + s.pMemsz) (by omega)]

def inText (p : Addr) : Prop := 0x200000 ≤ p.toNat ∧ p.toNat < 0x20bd97
def inRO (p : Addr) : Prop := 0x20c000 ≤ p.toNat ∧ p.toNat < 0x20c578
def inData (p : Addr) : Prop := 0x20d000 ≤ p.toNat ∧ p.toNat < 0x20d210
def inBSS (p : Addr) : Prop := 0x20d210 ≤ p.toNat ∧ p.toNat < 0x62a9f0

def atPhysical (p : Addr) := baByte image (p.toNat - 0x1ff000)

omit [Kernel.Proofs.NetworkConfig] in
theorem peek_loadSegments (b : ByteArray) (m : Ram) (p : Addr) (h : inText p ∨ inRO p ∨ inData p) :
    peek (loadSegments b m) p = some (baByte b (p.toNat - 0x1ff000)) := by
  unfold loadSegments
  rw [peek_segment _ _ _ _ (by decide) (by decide),
      peek_segment _ _ _ _ (by decide) (by decide),
      peek_segment _ _ _ _ (by decide) (by decide)]
  simp only [inText, inRO, inData] at *
  repeat' split
  all_goals first | omega | (apply congrArg some; apply congrArg (baByte b); omega)

theorem peek_loaded_file (m : Ram) (p : Addr) (h : inText p ∨ inRO p ∨ inData p) :
    peek (loaded m) p = some (atPhysical p) :=
  peek_loadSegments image m p h

omit [Kernel.Proofs.NetworkConfig] in
theorem loadSegments_frame (b : ByteArray) (m : Ram) :
    Frame (fun p => ¬ (inText p ∨ inRO p ∨ inData p ∨ inBSS p)) m (loadSegments b m) := by
  intro p h
  unfold loadSegments
  rw [peek_segment _ _ _ _ (by decide) (by decide),
      peek_segment _ _ _ _ (by decide) (by decide),
      peek_segment _ _ _ _ (by decide) (by decide)]
  simp only [inText, inRO, inData, inBSS] at *
  repeat' split
  all_goals first | omega | rfl

theorem loaded_frame (m : Ram) :
    Frame (fun p => ¬ (inText p ∨ inRO p ∨ inData p ∨ inBSS p)) m (loaded m) :=
  loadSegments_frame image m

end Kernel.Proofs.Direct
