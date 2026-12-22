import X86.Machine.Ram
import Kernel.Spec.Layout

namespace Kernel.Spec.Elf

open X86.Machine Kernel.Spec.Layout

def USER_VA_BASE   : Nat := 0x100000000
def USER_MMAP_BASE : Nat := 0x102000000

@[inline] def baByte (b : ByteArray) (off : Nat) : UInt8 :=
  if h : off < b.size then b[off] else 0

def baU16LE (b : ByteArray) (off : Nat) : Nat :=
  (baByte b off).toNat + (baByte b (off + 1)).toNat * 256

def baU32LE (b : ByteArray) (off : Nat) : Nat :=
  baU16LE b off + baU16LE b (off + 2) * 65536

def baU64LE (b : ByteArray) (off : Nat) : Nat :=
  baU32LE b off + baU32LE b (off + 4) * 4294967296

def littleEndianBytes (n len : Nat) : ByteArray :=
  ⟨((List.range len).map fun i => (n >>> (8 * i)).toUInt8).toArray⟩

structure Elf64Phdr where
  pType   : Nat
  pFlags  : Nat
  pOffset : Nat
  pVaddr  : Nat
  pPaddr  : Nat
  pFilesz : Nat
  pMemsz  : Nat
  deriving DecidableEq, Repr

def Elf64Phdr.isLoad (p : Elf64Phdr) : Bool := p.pType == 1
def Elf64Phdr.isWritable (p : Elf64Phdr) : Bool := (p.pFlags / 2) % 2 == 1
def Elf64Phdr.isExecutable (p : Elf64Phdr) : Bool := p.pFlags % 2 == 1

def elfPhOff (bytes : ByteArray) (i : Nat) : Nat :=
  baU64LE bytes 32 + i * 56

/-- `e_phnum`. -/
def elfPhCount (bytes : ByteArray) : Nat :=
  baU16LE bytes 56

/-- `e_entry`. -/
def elfEntry (bytes : ByteArray) : Nat :=
  baU64LE bytes 24

def parsePhdr (bytes : ByteArray) (i : Nat) : Elf64Phdr :=
  let ph := elfPhOff bytes i
  { pType   := baU32LE bytes ph
    pFlags  := baU32LE bytes (ph + 4)
    pOffset := baU64LE bytes (ph + 8)
    pVaddr  := baU64LE bytes (ph + 16)
    pPaddr  := baU64LE bytes (ph + 24)
    pFilesz := baU64LE bytes (ph + 32)
    pMemsz  := baU64LE bytes (ph + 40) }

def ElfReadOnlyLoad (bytes : ByteArray) (i : Nat) : Prop :=
  i < elfPhCount bytes ∧
  let ph := parsePhdr bytes i
  ph.isLoad = true ∧ ph.isWritable = false

/-- For the pinned bare-metal kernel these are `.text` and `.rodata`. -/
def ElfReadOnlyByte (bytes : ByteArray) (pa : BitVec 64) (v : UInt8) : Prop :=
  ∃ i off : Nat,
    ElfReadOnlyLoad bytes i ∧
    let ph := parsePhdr bytes i
    off < ph.pFilesz ∧
    pa = BitVec.ofNat 64 (ph.pPaddr + off) ∧
    v = baByte bytes (ph.pOffset + off)

/-- For the pinned bare-metal kernel this is `.text`. -/
def ElfExecutableAddr (bytes : ByteArray) (rip : BitVec 64) : Prop :=
  ∃ i : Nat,
    ElfReadOnlyLoad bytes i ∧
    let ph := parsePhdr bytes i
    ph.isExecutable = true ∧
    ph.pVaddr ≤ rip.toNat ∧
    rip.toNat < ph.pVaddr + ph.pFilesz

/-- `0x180000` is the 1.5 MiB boot-module ceiling.
`ET_EXEC` = 2, `EM_X86_64` = 62, `PT_LOAD` = 1, `PT_DYNAMIC` = 2, `PT_INTERP` = 3.
Every machine-code and data byte inside `PT_LOAD` segments is unconstrained. -/
def ValidUserElf (bytes : ByteArray) : Prop :=
  64 ≤ bytes.size ∧ bytes.size ≤ 0x180000 ∧
  baByte bytes 0 = 0x7F ∧ baByte bytes 1 = 0x45 ∧
  baByte bytes 2 = 0x4C ∧ baByte bytes 3 = 0x46 ∧
  baByte bytes 4 = 2 ∧ baByte bytes 5 = 1 ∧
  baU16LE bytes 16 = 2 ∧ baU16LE bytes 18 = 62 ∧ baU16LE bytes 54 = 56 ∧
  let eEntry := elfEntry bytes
  let ePhoff := baU64LE bytes 32
  let ePhnum := elfPhCount bytes
  0 < ePhnum ∧ ePhnum ≤ 16 ∧
  ePhoff + ePhnum * 56 ≤ bytes.size ∧
  (∀ i : Nat, i < ePhnum →
    let ph := parsePhdr bytes i
    ph.pType ≠ 2 ∧ ph.pType ≠ 3 ∧
    (ph.pType = 1 →
      0 < ph.pMemsz ∧
      ph.pFilesz ≤ ph.pMemsz ∧
      ph.pOffset + ph.pFilesz ≤ bytes.size ∧
      USER_VA_BASE ≤ ph.pVaddr ∧
      ph.pVaddr < USER_MMAP_BASE ∧
      ph.pVaddr + ph.pMemsz ≤ USER_MMAP_BASE)) ∧
  (∃ i : Nat, i < ePhnum ∧
    let ph := parsePhdr bytes i
    ph.pType = 1 ∧
    ph.pVaddr ≤ eEntry ∧ eEntry < ph.pVaddr + ph.pMemsz)

def loadElf64Phdrs (bytes : ByteArray) (range : PhysRange) (ePhnum : Nat) :
    Nat → Ram → Option Ram
  | idx, acc =>
    if _ : idx < ePhnum then
      let ph := parsePhdr bytes idx
      if !ph.isLoad then
        loadElf64Phdrs bytes range ePhnum (idx + 1) acc
      else if ph.pFilesz > ph.pMemsz || ph.pOffset + ph.pFilesz > bytes.size ||
              ph.pPaddr < range.base.toNat || ph.pPaddr + ph.pMemsz > range.base.toNat + range.size then
        none
      else
        let segPa := BitVec.ofNat 64 ph.pPaddr
        let r1 := Nat.fold ph.pFilesz (fun i _ r =>
          PhysicalMemory.write r (segPa + BitVec.ofNat 64 i) (baByte bytes (ph.pOffset + i))) acc
        let r2 := Nat.fold (ph.pMemsz - ph.pFilesz) (fun i _ r =>
          PhysicalMemory.write r (segPa + BitVec.ofNat 64 (ph.pFilesz + i)) 0) r1
        loadElf64Phdrs bytes range ePhnum (idx + 1) r2
    else
      some acc
termination_by idx => ePhnum - idx

/-- GRUB's Multiboot1 linear load zero-fills the padding gaps in `linearPaddingRanges`.
`loadElf64` leaves preexisting RAM untouched there, so it covers the linear load as a special
case. -/
def loadElf64 (bytes : ByteArray) (range : PhysRange) (ram : Ram) : Option (Ram × BitVec 64) :=
  if bytes.size < 64 then none
  else if baByte bytes 0 != 0x7F || baByte bytes 1 != 0x45 ||
          baByte bytes 2 != 0x4C || baByte bytes 3 != 0x46 ||
          baByte bytes 4 != 2 || baByte bytes 5 != 1 || baByte bytes 6 != 1 ||
          baU16LE bytes 18 != 62 || baU16LE bytes 54 != 56 then none
  else
    let eEntry := BitVec.ofNat 64 (elfEntry bytes)
    let ePhoff := baU64LE bytes 32
    let ePhnum := elfPhCount bytes
    if ePhnum == 0 || ePhoff + ePhnum * 56 > bytes.size then none
    else
      (loadElf64Phdrs bytes range ePhnum 0 ram).map fun r' => (r', eEntry)

/-- Two inter-segment padding gaps and the trailing BSS alignment tail, zero-filled by GRUB's
linear Multiboot1 load (`flags = 0x10003`) of the pinned bare-metal image. -/
def linearPaddingRanges : List PhysRange :=
  [⟨0x20bd97#64, 0x269⟩, ⟨0x20c578#64, 0xa88⟩, ⟨0x62a9f0#64, 0x610⟩]

def zeroRangeBytes (r : PhysRange) (ram : Ram) : Ram :=
  Nat.fold r.size (fun i _ m => PhysicalMemory.write m (r.base + BitVec.ofNat 64 i) 0) ram

def zeroLinearPadding (ram : Ram) : Ram :=
  linearPaddingRanges.foldl (fun acc r => zeroRangeBytes r acc) ram

def loadElf64Linear (bytes : ByteArray) (range : PhysRange) (raw : Ram) :
    Option (Ram × BitVec 64) :=
  loadElf64 bytes range (zeroLinearPadding raw)

private theorem zeroRangeBytes_outside {r : PhysRange}
    (hfit : r.base.toNat + r.size ≤ 2 ^ 64) {ram : Ram} {pa : BitVec 64}
    (hnot : ¬ r.contains pa) :
    PhysicalMemory.read (zeroRangeBytes r ram) pa = PhysicalMemory.read ram pa := by
  unfold zeroRangeBytes
  suffices ∀ n, n ≤ r.size →
      PhysicalMemory.read (Nat.fold n (fun i _ m =>
        PhysicalMemory.write m (r.base + BitVec.ofNat 64 i) 0) ram) pa =
      PhysicalMemory.read ram pa from this r.size (Nat.le_refl _)
  intro n hn
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Nat.fold_succ]
    have hne : r.base + BitVec.ofNat 64 k ≠ pa := by
      intro heq
      apply hnot
      subst heq
      unfold PhysRange.contains
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      have hk1 : k < 2 ^ 64 := by omega
      rw [Nat.mod_eq_of_lt hk1]
      have hk2 : r.base.toNat + k < 2 ^ 64 := by omega
      rw [Nat.mod_eq_of_lt hk2]
      omega
    have hbeq : ((r.base + BitVec.ofNat 64 k) == pa) = false := beq_false_of_ne hne
    simp only [PhysicalMemory.read, PhysicalMemory.write, Std.ExtHashMap.getElem?_insert, hbeq,
      Bool.false_eq_true, ↓reduceIte]
    exact ih (by omega)

theorem zeroLinearPadding_outside {ram : Ram} {pa : BitVec 64}
    (hnot : ∀ r ∈ linearPaddingRanges, ¬ r.contains pa) :
    PhysicalMemory.read (zeroLinearPadding ram) pa = PhysicalMemory.read ram pa := by
  have h0 : ¬ (⟨0x20bd97#64, 0x269⟩ : PhysRange).contains pa := hnot _ (by simp [linearPaddingRanges])
  have h1 : ¬ (⟨0x20c578#64, 0xa88⟩ : PhysRange).contains pa := hnot _ (by simp [linearPaddingRanges])
  have h2 : ¬ (⟨0x62a9f0#64, 0x610⟩ : PhysRange).contains pa := hnot _ (by simp [linearPaddingRanges])
  unfold zeroLinearPadding linearPaddingRanges
  simp only [List.foldl_cons, List.foldl_nil]
  rw [zeroRangeBytes_outside (by decide) h2,
      zeroRangeBytes_outside (by decide) h1,
      zeroRangeBytes_outside (by decide) h0]

end Kernel.Spec.Elf
