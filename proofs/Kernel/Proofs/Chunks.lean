import Kernel.Proofs.NetworkConfig
import Kernel.Spec.PinnedKernel

namespace Kernel.Proofs.Direct

open Kernel.Spec.Statement Kernel.Spec.Elf Kernel.Spec.PinnedKernel
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

private theorem append_fold (xs : List (Array UInt8)) (acc : Array UInt8) :
    xs.foldl Array.append acc = acc ++ xs.foldl Array.append #[] := by
  induction xs generalizing acc with
  | nil => exact Array.append_empty.symm
  | cons a xs ih =>
    simp only [List.foldl_cons]
    change xs.foldl Array.append (acc ++ a) = acc ++ xs.foldl Array.append (#[] ++ a)
    rw [Array.empty_append, ih (acc ++ a), ih a, Array.append_assoc]

private theorem concat_cons (a : Array UInt8) (xs : List (Array UInt8)) :
    (concatChunks (a :: xs)).data = a ++ (concatChunks xs).data := by
  change xs.foldl Array.append (#[] ++ a) = a ++ xs.foldl Array.append #[]
  rw [Array.empty_append, append_fold xs a]

theorem concat_size (xs : List (Array UInt8)) :
    (concatChunks xs).size = (xs.map Array.size).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change (concatChunks (a :: xs)).data.size = _
    rw [concat_cons, Array.size_append]
    change a.size + (concatChunks xs).size = _
    rw [ih, List.map_cons, List.sum_cons]

def byteAt : List (Array UInt8) → Nat → UInt8
  | [], _ => 0
  | a :: xs, i => if h : i < a.size then a[i] else byteAt xs (i-a.size)

private theorem split_byte (a b : Array UInt8) (i : Nat) :
    baByte ⟨a ++ b⟩ i = if h : i < a.size then a[i] else baByte ⟨b⟩ (i-a.size) := by
  change (if h : i < (a ++ b).size then (a ++ b)[i] else 0) =
    (if h : i < a.size then a[i] else if h : i-a.size < b.size then b[i-a.size] else 0)
  by_cases ha : i < a.size
  · rw [dite_eq_left ha, dite_eq_left (by rw [Array.size_append]; omega), Array.getElem_append_left ha]
  · rw [dite_eq_right ha]
    by_cases hb : i-a.size < b.size
    · rw [dite_eq_left hb, dite_eq_left (by rw [Array.size_append]; omega),
          Array.getElem_append_right (by omega)]
    · rw [dite_eq_right hb, dite_eq_right (by rw [Array.size_append]; omega)]

theorem concat_byte (xs : List (Array UInt8)) (i : Nat) :
    baByte (concatChunks xs) i = byteAt xs i := by
  induction xs generalizing i with
  | nil =>
    rw [byteAt, baByte, dite_eq_right (show ¬ i < (concatChunks []).size from Nat.not_lt_zero i)]
  | cons a xs ih =>
    have h : concatChunks (a :: xs) = ⟨a ++ (concatChunks xs).data⟩ :=
      congrArg ByteArray.mk (concat_cons a xs)
    rw [h, split_byte, byteAt]
    split
    · rfl
    · exact ih _

def chunks : List (Array UInt8) := [
  elfChunk0, elfChunk1, elfChunk2, elfChunk3, elfChunk4, elfChunk5, elfChunk6, elfChunk7,
  elfChunk8, elfChunk9, elfChunk10, elfChunk11, elfChunk12, elfChunk13, elfChunk14, elfChunk15,
  elfChunk16, elfChunk17, elfChunk18, elfChunk19, elfChunk20, elfChunk21, elfChunk22, elfChunk23,
  elfChunk24, elfChunk25, elfChunk26, elfChunk27, elfChunk28, elfChunk29, elfChunk30, elfChunk31,
  elfChunk32, elfChunk33, elfChunk34, elfChunk35, elfChunk36, elfChunk37, elfChunk38, elfChunk39,
  elfChunk40, elfChunk41, elfChunk42, elfChunk43, elfChunk44, elfChunk45, elfChunk46, elfChunk47,
  elfChunk48, elfChunk49, elfChunk50, elfChunk51, elfChunk52, elfChunk53, elfChunk54, elfChunk55,
  elfChunk56, elfChunk57, elfChunk58, elfChunk59, elfChunk60, elfChunk61, elfChunk62, elfChunk63,
  elfChunk64, elfChunk65, elfChunk66, elfChunk67, elfChunk68, elfChunk69, elfChunk70, elfChunk71,
  elfChunk72, elfChunk73, elfChunk74, elfChunk75, elfChunk76, elfChunk77, elfChunk78, elfChunk79,
  elfChunk80, elfChunk81, elfChunk82, elfChunk83, elfChunk84, elfChunk85, elfChunk86, elfChunk87,
  elfChunk88, elfChunk89, elfChunk90, elfChunk91, elfChunk92, elfChunk93, elfChunk94, elfChunk95,
  elfChunk96, elfChunk97, elfChunk98, elfChunk99, elfChunk100, elfChunk101, elfChunk102, elfChunk103,
  elfChunk104, elfChunk105, elfChunk106, elfChunk107, elfChunk108, elfChunk109, elfChunk110, elfChunk111,
  elfChunk112, elfChunk113, elfChunk114, elfChunk115, elfChunk116, elfChunk117, elfChunk118, elfChunk119,
  elfChunk120, elfChunk121, elfChunk122, elfChunk123, elfChunk124, elfChunk125, elfChunk126, elfChunk127,
  elfChunk128, elfChunk129, elfChunk130, elfChunk131, elfChunk132, elfChunk133, elfChunk134, elfChunk135
]

def baseImage : ByteArray := pinnedKernelBytes

theorem baseImage_size : baseImage.size = 69456 := by
  change (concatChunks chunks).size = _
  rw [concat_size]
  decide +kernel

theorem baseImage_byte (i : Nat) : baByte baseImage i = byteAt chunks i :=
  concat_byte chunks i

abbrev textSeg : Elf64Phdr :=
  ⟨1, 5, 0x1000, 0x200000, 0x200000, 0xbd97, 0xbd97⟩
abbrev roSeg : Elf64Phdr :=
  ⟨1, 4, 0xd000, 0x20c000, 0x20c000, 0x578, 0x578⟩
abbrev dataSeg : Elf64Phdr :=
  ⟨1, 6, 0xe000, 0x20d000, 0x20d000, 0x210, 0x41d9f0⟩

def get2 (f : Nat → UInt8) (n : Nat) :=
  (f n).toNat + (f (n+1)).toNat * 256

def get4 (f : Nat → UInt8) (n : Nat) :=
  get2 f n + get2 f (n+2) * 65536

def get8 (f : Nat → UInt8) (n : Nat) :=
  get4 f n + get4 f (n+4) * 4294967296

def badIdent (f : Nat → UInt8) : Bool :=
  f 0 != 0x7F || f 1 != 0x45 || f 2 != 0x4C || f 3 != 0x46 ||
  f 4 != 2 || f 5 != 1 || f 6 != 1 || get2 f 18 != 62 || get2 f 54 != 56

def phdr (f : Nat → UInt8) (i : Nat) : Elf64Phdr :=
  let k := get8 f 32 + i*56
  ⟨get4 f k, get4 f (k+4), get8 f (k+8), get8 f (k+16), get8 f (k+24),
   get8 f (k+32), get8 f (k+40)⟩

private def chunkSizes : List (Array UInt8) → Bool
  | [] => true
  | [a] => decide (a.size ≤ 512)
  | a :: b :: xs => (a.size == 512) && chunkSizes (b :: xs)

private def indexedByte (xs : List (Array UInt8)) (i : Nat) : UInt8 :=
  match xs[i / 512]? with
  | none => 0
  | some a => a.toList[i % 512]?.getD 0

private theorem byteAt_eq_indexed (xs : List (Array UInt8)) (i : Nat)
    (sizes : chunkSizes xs = true) : byteAt xs i = indexedByte xs i := by
  induction xs generalizing i with
  | nil => simp [byteAt, indexedByte]
  | cons a xs ih =>
    rw [byteAt]
    by_cases h : i < 512
    · simp only [indexedByte, Nat.div_eq_of_lt h, List.getElem?_cons_zero,
        Nat.mod_eq_of_lt h, Array.getElem?_toList]
      split
      · rename_i lt
        simp [lt]
      · rename_i ge
        cases xs with
        | nil => simp [byteAt, Array.getElem?_eq_none (Nat.le_of_not_lt ge)]
        | cons b xs => simp [chunkSizes] at sizes; omega
    · have eq : i / 512 = (i - 512) / 512 + 1 := by omega
      have md : i % 512 = (i - 512) % 512 := by omega
      cases xs with
      | nil =>
        simp [chunkSizes] at sizes
        simp [indexedByte,eq,show ¬ i < a.size by omega,byteAt]
      | cons b xs =>
        simp only [chunkSizes,Bool.and_eq_true,beq_iff_eq] at sizes
        rw [dite_eq_right (by omega), sizes.1, ih _ sizes.2]
        simp only [indexedByte,eq,md,List.getElem?_cons_succ]

private theorem sizes : chunkSizes chunks = true := by decide +kernel

def pinnedByte : Nat → UInt8 := indexedByte chunks

theorem pinnedByte_eq (i : Nat) : baByte baseImage i = pinnedByte i :=
  (baseImage_byte i).trans (byteAt_eq_indexed chunks i sizes)

variable [Kernel.Proofs.NetworkConfig]

noncomputable def image : ByteArray := Kernel.Spec.Guarantees.configuredBytes Kernel.Proofs.selectedDestination

theorem image_size : image.size = 69456 :=
  Eq.trans Array.size_ofFn baseImage_size

open Kernel.Spec.Guarantees in
noncomputable def ofFile (i : Nat) :=
  if configurable i then baByte Kernel.Proofs.selectedDestination.bytes (i - filterOffset)
  else indexedByte chunks i

open Kernel.Spec.Guarantees in
theorem ofFile_fixed (i : Nat) (h : ¬ configurable i) : ofFile i = pinnedByte i := by
  rw [ofFile, ite_eq_right h]
  rfl

open Kernel.Spec.Guarantees in
theorem equiv_reader : baByte image = ofFile := by
  funext i
  have base : baByte baseImage i = indexedByte chunks i := pinnedByte_eq i
  rw [ofFile, ← base]
  by_cases lt : i < baseImage.size
  · unfold baByte
    rw [dite_eq_left (by rw [image_size]; rwa [baseImage_size] at lt), dite_eq_left lt,
        ByteArray.getElem_eq_getElem_data]
    unfold image configuredBytes
    rw [Array.getElem_ofFn]
    rfl
  · have hi := lt
    rw [baseImage_size] at hi
    rw [ite_eq_right (by unfold configurable filterOffset; omega), baByte, baByte,
        dite_eq_right (by rw [image_size]; exact hi), dite_eq_right lt]

omit [Kernel.Proofs.NetworkConfig] in
private theorem identity_eq {b : ByteArray} {f : Nat → UInt8} (h : baByte b = f) :
    (baByte b 0 != 0x7F || baByte b 1 != 0x45 || baByte b 2 != 0x4C || baByte b 3 != 0x46 ||
     baByte b 4 != 2 || baByte b 5 != 1 || baByte b 6 != 1 || baU16LE b 18 != 62 ||
     baU16LE b 54 != 56) = badIdent f := by
  rw [← h]
  rfl

omit [Kernel.Proofs.NetworkConfig] in
private theorem entry_eq {b : ByteArray} {f : Nat → UInt8} (h : baByte b = f) :
    elfEntry b = get8 f 24 := by rw [← h]; rfl

omit [Kernel.Proofs.NetworkConfig] in
private theorem count_eq {b : ByteArray} {f : Nat → UInt8} (h : baByte b = f) :
    elfPhCount b = get2 f 56 := by rw [← h]; rfl

omit [Kernel.Proofs.NetworkConfig] in
private theorem off_eq {b : ByteArray} {f : Nat → UInt8} (h : baByte b = f) :
    baU64LE b 32 = get8 f 32 := by rw [← h]; rfl

omit [Kernel.Proofs.NetworkConfig] in
private theorem phdr_eq {b : ByteArray} {f : Nat → UInt8} (h : baByte b = f) (i : Nat) :
    parsePhdr b i = phdr f i := by rw [← h]; rfl

open Kernel.Spec.Guarantees in
private theorem headerByte (i : Nat) (h : i < 232) : ofFile i = pinnedByte i :=
  ofFile_fixed i (by unfold configurable filterOffset; omega)

private theorem headerWord (i : Nat) (h : i + 8 ≤ 232) : get8 ofFile i = get8 pinnedByte i := by
  simp (disch := omega) only [get8, get4, get2, headerByte]

private theorem headerOffset : get8 ofFile 32 = 64 :=
  (headerWord 32 (by decide)).trans (by decide +kernel)

private theorem headerEntry (i : Nat) (hi : i < 3) : phdr ofFile i = phdr pinnedByte i := by
  have off : get8 pinnedByte 32 = 64 := by decide +kernel
  simp only [phdr, headerOffset, off]
  simp (disch := omega) only [get8, get4, get2, headerByte]

theorem image_identity :
    (baByte image 0 != 0x7F || baByte image 1 != 0x45 ||
     baByte image 2 != 0x4C || baByte image 3 != 0x46 ||
     baByte image 4 != 2 || baByte image 5 != 1 || baByte image 6 != 1 ||
     baU16LE image 18 != 62 || baU16LE image 54 != 56) = false :=
  (identity_eq equiv_reader).trans (by
    simp (disch := decide) only [badIdent, get2, headerByte]
    decide +kernel)

theorem image_entry : elfEntry image = 0x200020 :=
  (entry_eq equiv_reader).trans ((headerWord 24 (by decide)).trans (by decide +kernel))

theorem image_phoff : baU64LE image 32 = 64 :=
  (off_eq equiv_reader).trans headerOffset

theorem image_count : elfPhCount image = 3 :=
  (count_eq equiv_reader).trans (by
    simp (disch := decide) only [get2, headerByte]
    decide +kernel)

theorem image_text : parsePhdr image 0 = textSeg :=
  (phdr_eq equiv_reader 0).trans ((headerEntry 0 (by decide)).trans (by decide +kernel))

theorem image_ro : parsePhdr image 1 = roSeg :=
  (phdr_eq equiv_reader 1).trans ((headerEntry 1 (by decide)).trans (by decide +kernel))

theorem image_data : parsePhdr image 2 = dataSeg :=
  (phdr_eq equiv_reader 2).trans ((headerEntry 2 (by decide)).trans (by decide +kernel))

end Kernel.Proofs.Direct
