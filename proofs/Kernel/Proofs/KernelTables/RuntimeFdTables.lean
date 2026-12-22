import Kernel.Proofs.LocalInv
import Kernel.Proofs.SymbolRegions
import X86Proofs.Core.BvKernel.Tactic
import X86Proofs.Refine.Lemma.Norm

set_option autoImplicit false

namespace Kernel.Proofs.KernelObjects.FdPipe

open X86 X86.Machine X86.UserProcess X86Proofs
open X86Proofs.Refine Prelude Kernel.Proofs.SymbolRegions

abbrev Word := BitVec 64

def slotAddr (p fd : Word) : Word := p + (fd <<< 2) + 0x308

def fieldNat (m : Ram) (r : MemoryRegion) (off bits : Nat) : Nat :=
  (memLoad m (BitVec.ofNat 64 r.start + BitVec.ofNat 64 off) bits).toNat

private theorem fieldNat_eq {m m' : Ram} (agree : AgreeOn fdInvSupport m m')
    (r : MemoryRegion) (hr : r ∈ fdInvSupport) (off bits : Nat)
    (bound : off + bits / 8 ≤ r.size) : fieldNat m r off bits = fieldNat m' r off bits := by
  have base : (BitVec.ofNat 64 r.start).toNat = r.start := by
    rcases (show r = procsRegion ∨ r = ofilesRegion ∨ r = pipesRegion by
      simpa [fdInvSupport] using hr) with rfl | rfl | rfl <;> decide
  apply congrArg BitVec.toNat
  apply agree.memLoad_at (b := BitVec.ofNat 64 r.start) (k := r.size) _ off bound
  simpa only [base] using hr

def slotNumber (m : Ram) (p : Fin 16) (fd : Fin 32) : Nat :=
  fieldNat m procsRegion (0x390 * p.val + 0x308 + 4 * fd.val) 16

structure OpenFile where
  refs : Nat
  kind : Nat
  obj : Nat

def openFile (m : Ram) (i : Fin 128) : OpenFile :=
  let field := fun off => fieldNat m ofilesRegion (24 * i.val + off) 32
  ⟨field 0, field 4, field 8⟩

structure PipeHeader where
  used : Nat
  readers : Nat
  writers : Nat
  head : Nat
  count : Nat

def pipeHeader (m : Ram) (i : Fin 16) : PipeHeader :=
  let field := fun off => fieldNat m pipesRegion (0x1018 * i.val + off) 32
  ⟨field 0, field 4, field 8, field 12, field 16⟩

def ExcludedIndex (n : Nat) : Prop := n = 2 ∨ n = 3 ∨ n < 2

def ValidObject (kind obj : Nat) : Prop :=
  ((kind = 1 ∨ kind = 2) ∧ obj < 256 ∧ (kind = 1 → ∀ n, ExcludedIndex n → obj ≠ n)) ∨
  ((kind = 3 ∨ kind = 4) ∧ obj < 16)

def ExcludesAt (n : Nat) (m : Ram) : Prop :=
  ∀ i, (openFile m i).kind = 1 → (openFile m i).obj ≠ n

structure FdTables (m : Ram) : Prop where
  present : ∀ r ∈ fdInvSupport, ∀ j < r.size,
    (m[BitVec.ofNat 64 (r.start + j)]?).isSome
  slots : ∀ p fd, slotNumber m p fd ≤ 128
  objects : ∀ i, (openFile m i).refs ≠ 0 → ValidObject (openFile m i).kind (openFile m i).obj
  pipes : ∀ i, (pipeHeader m i).used ≠ 0 →
    (pipeHeader m i).head < 4096 ∧ (pipeHeader m i).count ≤ 4096 ∧
    (pipeHeader m i).readers < 2^32 ∧ (pipeHeader m i).writers < 2^32
  fileExclusion : ∀ n, ExcludedIndex n → ExcludesAt n m

private theorem openFile_eq {m m' : Ram} (agree : AgreeOn fdInvSupport m m') (i : Fin 128) :
    openFile m i = openFile m' i := by
  have h := i.isLt
  dsimp only [openFile]
  congr 1 <;> apply fieldNat_eq agree ofilesRegion (by simp [fdInvSupport]) <;>
    change _ + 4 ≤ 0xc00 <;> omega

private theorem pipeHeader_eq {m m' : Ram} (agree : AgreeOn fdInvSupport m m') (i : Fin 16) :
    pipeHeader m i = pipeHeader m' i := by
  have h := i.isLt
  dsimp only [pipeHeader]
  congr 1 <;> apply fieldNat_eq agree pipesRegion (by simp [fdInvSupport]) <;>
    change _ + 4 ≤ 0x10180 <;> omega

theorem ExcludesAt.stable {n : Nat} {m m' : Ram} (agree : AgreeOn fdInvSupport m m') (h : ExcludesAt n m) :
    ExcludesAt n m' := by
  intro i
  simpa only [← openFile_eq agree i] using h i

theorem FdTables.stable {m m' : Ram} (agree : AgreeOn fdInvSupport m m') (h : FdTables m) :
    FdTables m' where
  present r hr i hi := by rw [← agree r hr i hi]; exact h.present r hr i hi
  slots p fd := by
    unfold slotNumber
    rw [← fieldNat_eq agree procsRegion (by simp [fdInvSupport])]
    · exact h.slots p fd
    · have := p.isLt
      have := fd.isLt
      change _ + 2 ≤ 0x3900
      omega
  objects i := by simpa only [← openFile_eq agree i] using h.objects i
  pipes i := by simpa only [← pipeHeader_eq agree i] using h.pipes i
  fileExclusion n hn := (h.fileExclusion n hn).stable agree

theorem FdTables.frame {m m' : Ram} {writes : List MemoryRegion}
    (frame : RamWriteFrame m m' writes) (apart : ReadsOutside writes fdInvSupport) :
    FdTables m → FdTables m' := FdTables.stable (.of_frame frame apart)

theorem ExcludesAt.frame {n : Nat} {m m' : Ram} {writes : List MemoryRegion}
    (frame : RamWriteFrame m m' writes) (apart : ReadsOutside writes fdInvSupport) :
    ExcludesAt n m → ExcludesAt n m' := ExcludesAt.stable (.of_frame frame apart)

def PreservesTables (m m' : Ram) : Prop :=
  (FdTables m → FdTables m') ∧ ∀ n, ExcludedIndex n → ExcludesAt n m → ExcludesAt n m'

def ofilePointer (n : BitVec 16) : Word :=
  BitVec.ofNat 64 ofilesRegion.start + 24 * (n.setWidth 64 - 1)

theorem lookup_guard (n : BitVec 16) :
    (cmpSpec (((n.setWidth 64 - 129).setWidth 32).setWidth 16) 65408).CF = true ↔
      ¬ (0 < n.toNat ∧ n.toNat ≤ 128) := by
  rw [cmpSpec_CF, decide_eq_true_eq]
  bv_omega

theorem lookup_address (n : BitVec 16) (positive : 0 < n.toNat) :
    let idx := (((n.setWidth 64).setWidth 32 - 1).setWidth 64)
    ((idx + (idx <<< 1)) <<< 3) + 2170208 = ofilePointer n := by
  have hn : n ≠ 0 := by intro h; simp [h] at positive
  dsimp only [ofilePointer, ofilesRegion]
  bv_kernel

def firstFree (m : Ram) (p : Word) (i : Nat) : Nat → Word
  | 0 => -24
  | k + 1 =>
    if memLoad m (slotAddr p (BitVec.ofNat 64 i)) 16 = 0 then BitVec.ofNat 64 i
    else firstFree m p (i + 1) k

def ofileAddr (i : Nat) : Word := BitVec.ofNat 64 (ofilesRegion.start + 24*i)

def firstUnused (m : Ram) (i : Nat) : Nat → Option Nat
  | 0 => none
  | k+1 => if memLoad m (ofileAddr i) 32 = 0 then some i else firstUnused m (i+1) k

def procAddr (p : Fin 16) : Word := BitVec.ofNat 64 (procsRegion.start + 0x390 * p.val)

def fdOffset (p : Fin 16) (j : Nat) : Nat := 0x390*p.val + 0x308 + 4*j

namespace PipeCreate

def freeCount (m : Ram) : Nat → Nat
  | 0 => 0
  | n+1 => freeCount m n + (if memLoad m (ofileAddr n) 32 = 0 then 1 else 0)

def pipeAddr (i : Nat) : Word := BitVec.ofNat 64 (0x212960 + 0x1018*i)

def firstPipe (m : Ram) (i : Nat) : Nat → Option Nat
  | 0 => none
  | n+1 => if memLoad m (pipeAddr i) 32 = 0 then some i else firstPipe m (i+1) n

def initPipe (m : Ram) (i : Nat) : Ram :=
  let a := pipeAddr i
  let m := memStore m a (1 : BitVec 32)
  let m := memStore m (a+4) (0x100000001 : Word)
  memStore m (a+12) (0 : Word)

def initEndpoint (m : Ram) (file pipe : Nat) (writer : Bool) : Ram :=
  let a := ofileAddr file
  let m := memStore m a (if writer then (0x400000001 : Word) else 0x300000001)
  let m := memStore m (a+8) (BitVec.ofNat 32 pipe)
  let m := memStore m (a+12) (if writer then (1 : BitVec 32) else 0)
  memStore m (a+16) (0 : Word)

def endpointMemory (m : Ram) (p : Nat) (writer : Bool) (out : Word) (f : Option Nat) : Ram :=
  match f with
  | none => memStore m out (-24 : BitVec 32)
  | some i => memStore (initEndpoint m i p writer) out (BitVec.ofNat 32 i)

end PipeCreate

namespace Linked

def fileField (i off : Nat) : Word :=
  BitVec.ofNat 64 ofilesRegion.start + BitVec.ofNat 64 (24 * i + off)

def pipeField (i off : Nat) : Word :=
  BitVec.ofNat 64 pipesRegion.start + BitVec.ofNat 64 (0x1018 * i + off)

def slotField (p fd : Nat) : Word :=
  BitVec.ofNat 64 procsRegion.start + BitVec.ofNat 64 (0x390 * p + 0x308 + 4 * fd)

theorem fileField_toNat {i off : Nat} (h : 24 * i + off < 0xc00) :
    (fileField i off).toNat = 0x211d60 + 24 * i + off := by
  rw [fileField, ← BitVec.ofNat_add, BitVec.toNat_ofNat]
  show (0x211d60 + (24 * i + off)) % 2 ^ 64 = _
  omega

theorem pipeField_toNat {i off : Nat} (h : 0x1018 * i + off < 0x10180) :
    (pipeField i off).toNat = 0x212960 + 0x1018 * i + off := by
  rw [pipeField, ← BitVec.ofNat_add, BitVec.toNat_ofNat]
  show (0x212960 + (0x1018 * i + off)) % 2 ^ 64 = _
  omega

theorem slotField_toNat {p fd : Nat} (h : 0x390 * p + 0x308 + 4 * fd < 0x3900) :
    (slotField p fd).toNat = 0x20d210 + 0x390 * p + 0x308 + 4 * fd := by
  rw [slotField, ← BitVec.ofNat_add, BitVec.toNat_ofNat]
  show (0x20d210 + (0x390 * p + 0x308 + 4 * fd)) % 2 ^ 64 = _
  omega

theorem fileField_mod (i off : Nat) :
    (fileField i off).toNat = (0x211d60 + (24 * i + off)) % 2 ^ 64 := by
  rw [fileField, ← BitVec.ofNat_add, BitVec.toNat_ofNat]; rfl

theorem pipeField_mod (i off : Nat) :
    (pipeField i off).toNat = (0x212960 + (0x1018 * i + off)) % 2 ^ 64 := by
  rw [pipeField, ← BitVec.ofNat_add, BitVec.toNat_ofNat]; rfl

theorem slotField_mod (p fd : Nat) :
    (slotField p fd).toNat = (0x20d210 + (0x390 * p + 0x308 + 4 * fd)) % 2 ^ 64 := by
  rw [slotField, ← BitVec.ofNat_add, BitVec.toNat_ofNat]; rfl

theorem openFile_eq (m : Ram) (i : Fin 128) : openFile m i =
    ⟨(memLoad m (fileField i 0) 32).toNat, (memLoad m (fileField i 4) 32).toNat,
      (memLoad m (fileField i 8) 32).toNat⟩ := rfl

theorem pipeHeader_eq (m : Ram) (i : Fin 16) : pipeHeader m i =
    ⟨(memLoad m (pipeField i 0) 32).toNat, (memLoad m (pipeField i 4) 32).toNat,
      (memLoad m (pipeField i 8) 32).toNat, (memLoad m (pipeField i 12) 32).toNat,
      (memLoad m (pipeField i 16) 32).toNat⟩ := rfl

theorem slotNumber_eq (m : Ram) (p : Fin 16) (fd : Fin 32) :
    slotNumber m p fd = (memLoad m (slotField p fd) 16).toNat := rfl

end Linked

end Kernel.Proofs.KernelObjects.FdPipe
