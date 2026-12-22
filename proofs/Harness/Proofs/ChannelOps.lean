import Harness.Proofs.DispatchOps
import Harness.Proofs.TrapOps
import X86Proofs.Instructions.Mov.Generated.MR.Triple
import X86Proofs.Instructions.Mov.Generated.M8R8.Triple
import X86Proofs.Instructions.MovStore.Triple
import X86Proofs.Instructions.Movzx.Generated.RM16.Triple
import X86Proofs.Instructions.Movzx.Generated.RM8.Triple
import X86Proofs.Instructions.Add.Generated.RM.Triple
import X86Proofs.Instructions.Inc.Generated.R.Triple
import X86Proofs.Instructions.Inc.Generated.M.Triple
import X86Proofs.Instructions.Dec.Generated.R.Triple
import X86Proofs.Instructions.Dec.Generated.M.Triple
import X86Proofs.Instructions.And.Generated.R8.Triple
import X86Proofs.Instructions.And.Generated.R8Imm8.Triple
import X86Proofs.Instructions.And.Generated.AccImm8.Triple
import X86Proofs.Instructions.Or.Generated.RM.Triple
import X86Proofs.Instructions.Or.Generated.R8.Triple
import X86Proofs.Instructions.Test.Generated.M8Imm8.Triple
import X86Proofs.Instructions.Test.Generated.R8.Triple
import X86Proofs.Instructions.Cmp.Generated.RR.Triple
import X86Proofs.Instructions.Cmp.Generated.Imm32.Triple
import X86Proofs.Instructions.Setcc.Generated.R8.Triple
import X86Proofs.Instructions.Xor.Generated.RR.Triple
import X86Proofs.Instructions.Lea.Triple
import X86Proofs.Instructions.Imul.Generated.RRImm32.Triple

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Device X86Proofs.VM Loop

namespace Channel
open _root_.JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart Protected)
open _root_.JobChannel.HTTPS.Agent.Low.Dispatch (lowStoreFlow procAddr_val)
open _root_.JobChannel.HTTPS.Agent.Pipes (small_add word_congr bits Stationary baseLow)

variable {s t : Cpu} {root a x p q sp ret : Word} {r : KernelRun} {k l u n : Nat}
variable {m m' : Ram} {P Q : Word → Prop} {slot : Fin 16}

def bootHighRamAddr : Word := 0x20d1b0

def bootNicMmioAddr : Word := 0x20d1d4

def fdAddr (slot : Fin 16) (fd : Fin 32) : Word :=
  Roles.procAddr slot + num (0x308 + 4 * fd.val)

def fdFlagsAddr (slot : Fin 16) (fd : Fin 32) : Word :=
  Roles.procAddr slot + num (0x30a + 4 * fd.val)

def ofileAddr (idx : Fin 128) : Word :=
  num (0x211d60 + 24 * idx.val)

def pipeAddr (p : Fin 16) : Word :=
  num (0x212960 + 4120 * p.val)

def bootPipe (d : Harness.Pipe) : Fin 16 :=
  ⟨(Pipes.index d).val, by have := (Pipes.index d).isLt; omega⟩

def bootOfile (d : Harness.Pipe) (wr : Bool) : Fin 128 :=
  ⟨(Pipes.object d wr).val, by have := (Pipes.object d wr).isLt; omega⟩

theorem fdAddr_val (slot : Fin 16) (fd : Fin 32) :
    (fdAddr slot fd).toNat = 0x20d210 + slot.val * 0x390 + 0x308 + 4 * fd.val := by
  have hp := procAddr_val slot
  have hs := slot.isLt
  have hf := fd.isLt
  unfold fdAddr num
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, hp, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]
  omega

theorem fdFlagsAddr_eq (slot : Fin 16) (fd : Fin 32) :
    fdFlagsAddr slot fd = fdAddr slot fd + 2 := by
  unfold fdFlagsAddr fdAddr num
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  have hf := fd.isLt
  have h2 : (2 : Word).toNat = 2 := rfl
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, h2]
  omega

theorem fdFlagsAddr_val (slot : Fin 16) (fd : Fin 32) :
    (fdFlagsAddr slot fd).toNat = (fdAddr slot fd).toNat + 2 := by
  have h := fdAddr_val slot fd
  have hs := slot.isLt
  have hf := fd.isLt
  rw [fdFlagsAddr_eq]
  exact small_add (a := fdAddr slot fd) (i := 2) (by omega)

theorem ofileAddr_val (idx : Fin 128) :
    (ofileAddr idx).toNat = 0x211d60 + 24 * idx.val := by
  have hi := idx.isLt
  unfold ofileAddr num
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem pipeAddr_val (p : Fin 16) :
    (pipeAddr p).toNat = 0x212960 + 4120 * p.val := by
  have hp := p.isLt
  unfold pipeAddr num
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem pipeAddr_bootPipe (d : Harness.Pipe) : pipeAddr (bootPipe d) = Pipes.base d := by
  cases d <;> rfl

theorem ofileAddr_bootOfile (d : Harness.Pipe) (wr : Bool) :
    ofileAddr (bootOfile d wr) = Pipes.openAt d wr := by
  cases d <;> cases wr <;> rfl

theorem fdAddr_disjoint {s1 s2 : Fin 16} {f1 f2 : Fin 32} (ne : s1 ≠ s2 ∨ f1 ≠ f2) :
    (fdAddr s1 f1).toNat + 4 ≤ (fdAddr s2 f2).toNat ∨
    (fdAddr s2 f2).toNat + 4 ≤ (fdAddr s1 f1).toNat := by
  have h1 := fdAddr_val s1 f1
  have h2 := fdAddr_val s2 f2
  have hs1 := s1.isLt; have hs2 := s2.isLt
  have hf1 := f1.isLt; have hf2 := f2.isLt
  by_cases hs : s1.val = s2.val
  · have hf : f1.val ≠ f2.val := by
      rcases ne with h | h
      · exact absurd (Fin.ext hs) h
      · exact fun e => h (Fin.ext e)
    omega
  · omega

theorem ofileAddr_disjoint {i j : Fin 128} (ne : i ≠ j) :
    (ofileAddr i).toNat + 24 ≤ (ofileAddr j).toNat ∨
    (ofileAddr j).toNat + 24 ≤ (ofileAddr i).toNat := by
  have h1 := ofileAddr_val i
  have h2 := ofileAddr_val j
  have hne : i.val ≠ j.val := fun e => ne (Fin.ext e)
  omega

theorem pipeAddr_disjoint {p1 p2 : Fin 16} (ne : p1 ≠ p2) :
    (pipeAddr p1).toNat + 4120 ≤ (pipeAddr p2).toNat ∨
    (pipeAddr p2).toNat + 4120 ≤ (pipeAddr p1).toNat := by
  have h1 := pipeAddr_val p1
  have h2 := pipeAddr_val p2
  have hne : p1.val ≠ p2.val := fun e => ne (Fin.ext e)
  omega

theorem fdAddr_bounds (slot : Fin 16) (fd : Fin 32) :
    0x20d210 ≤ (fdAddr slot fd).toNat ∧ (fdAddr slot fd).toNat + 4 ≤ 0x210b10 := by
  have h := fdAddr_val slot fd
  have hs := slot.isLt; have hf := fd.isLt
  omega

theorem ofileAddr_bounds (idx : Fin 128) :
    0x211d60 ≤ (ofileAddr idx).toNat ∧ (ofileAddr idx).toNat + 24 ≤ 0x212960 := by
  have h := ofileAddr_val idx
  have hi := idx.isLt
  omega

theorem pipeAddr_bounds (p : Fin 16) :
    0x212960 ≤ (pipeAddr p).toNat ∧ (pipeAddr p).toNat + 4120 ≤ 0x222ae0 := by
  have h := pipeAddr_val p
  have hp := p.isLt
  omega

theorem ofile4_toNat (idx : Fin 128) : (ofileAddr idx + 4).toNat = (ofileAddr idx).toNat + 4 :=
  small_add (a := ofileAddr idx) (i := 4) (by have := ofileAddr_bounds idx; omega)

theorem ofile8_toNat (idx : Fin 128) : (ofileAddr idx + 8).toNat = (ofileAddr idx).toNat + 8 :=
  small_add (a := ofileAddr idx) (i := 8) (by have := ofileAddr_bounds idx; omega)

theorem pipe4_toNat (p : Fin 16) : (pipeAddr p + 4).toNat = (pipeAddr p).toNat + 4 :=
  small_add (a := pipeAddr p) (i := 4) (by have := pipeAddr_bounds p; omega)

theorem pipe8_toNat (p : Fin 16) : (pipeAddr p + 8).toNat = (pipeAddr p).toNat + 8 :=
  small_add (a := pipeAddr p) (i := 8) (by have := pipeAddr_bounds p; omega)

theorem pipe12_toNat (p : Fin 16) : (pipeAddr p + 12).toNat = (pipeAddr p).toNat + 12 :=
  small_add (a := pipeAddr p) (i := 12) (by have := pipeAddr_bounds p; omega)

theorem pipe16_toNat (p : Fin 16) : (pipeAddr p + 16).toNat = (pipeAddr p).toNat + 16 :=
  small_add (a := pipeAddr p) (i := 16) (by have := pipeAddr_bounds p; omega)

theorem sub_word_toNat {a b : Word} (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat :=
  BitVec.toNat_sub_of_le (BitVec.le_def.mpr h)

theorem sub8_toNat {a : Word} (h : 8 ≤ a.toNat) : (a - 8).toNat = a.toNat - 8 :=
  sub_word_toNat (by change 8 ≤ a.toNat; exact h)

theorem ofNat32_setWidth64 {n : Nat} (hn : n < 2^32) :
    (BitVec.ofNat 32 n).setWidth 64 = num n := by
  apply BitVec.eq_of_toNat_eq
  unfold num
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega)]

theorem num_word_eq_memLoad32 (m : Ram) (a : Word) :
    num (ramReadU32 m a).toNat = (memLoad m a 32).setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  unfold num
  rw [BitVec.toNat_setWidth, Pipes.bits, BitVec.toNat_ofNat]

theorem lo_of_setWidth64 (v : BitVec 32) :
    (v.setWidth 64).setWidth 32 = v := by
  apply BitVec.eq_of_toNat_eq
  have hv := v.isLt
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (by omega : v.toNat < 2^64), Nat.mod_eq_of_lt hv]

def fdWord (m : Ram) (slot : Fin 16) (fd : Fin 32) : BitVec 32 :=
  memLoad m (fdAddr slot fd) 32

def fdOfile (m : Ram) (slot : Fin 16) (fd : Fin 32) : Nat :=
  (memLoad m (fdAddr slot fd) 16).toNat

def fdFlags (m : Ram) (slot : Fin 16) (fd : Fin 32) : BitVec 8 :=
  memLoad m (fdFlagsAddr slot fd) 8

def ofileRefs (m : Ram) (idx : Fin 128) : BitVec 32 :=
  memLoad m (ofileAddr idx) 32

def ofileKind (m : Ram) (idx : Fin 128) : BitVec 32 :=
  memLoad m (ofileAddr idx + 4) 32

def ofileIdx (m : Ram) (idx : Fin 128) : BitVec 32 :=
  memLoad m (ofileAddr idx + 8) 32

def pipeUsed (m : Ram) (p : Fin 16) : BitVec 32 :=
  memLoad m (pipeAddr p) 32

def pipeReaders (m : Ram) (p : Fin 16) : BitVec 32 :=
  memLoad m (pipeAddr p + 4) 32

def pipeWriters (m : Ram) (p : Fin 16) : BitVec 32 :=
  memLoad m (pipeAddr p + 8) 32

def pipeHead (m : Ram) (p : Fin 16) : BitVec 32 :=
  memLoad m (pipeAddr p + 12) 32

def pipeCount (m : Ram) (p : Fin 16) : BitVec 32 :=
  memLoad m (pipeAddr p + 16) 32

def LiveTables (m : Ram) : Prop :=
  ∀ x : Word, 0x20d000 ≤ x.toNat → x.toNat < 0x222ae0 → (m[x]?).isSome

theorem LiveTables.writable (h : LiveTables m) (lo : 0x20d000 ≤ a.toNat)
    (hi : a.toNat + n ≤ 0x222ae0) : Writable m a n := by
  refine ⟨⟨by omega, Nat.le_trans hi (by decide), ?_⟩, ?_⟩
  · intro j hj
    have addr := small_add (a := a) (i := j) (by omega)
    exact h _ (by omega) (by omega)
  · intro j hj hit
    have bd : 0x1600000 ≤ c6iMetalLayout.pageTables.base.toNat := by decide
    have low := Nat.le_trans bd hit.1
    have addr := small_add (a := a) (i := j) (by omega)
    omega

theorem LiveTables.backed (h : LiveTables m) (lo : 0x20d000 ≤ a.toNat)
    (hi : a.toNat + n ≤ 0x222ae0) : Backed m a n :=
  (h.writable lo hi).toBacked

theorem LiveTables.flow (h : LiveTables (r.state k).cpu.external) (fl : Flow r k l P) :
    LiveTables (r.state l).cpu.external := by
  intro x lo hi
  exact fl.live x (.inl (by omega)) (h x lo hi)

def RangeMask (a : Word) (size : Nat) (x : Word) : Prop :=
  a.toNat ≤ x.toNat ∧ x.toNat < a.toNat + size

def OfileBytes (idx : Fin 128) (x : Word) : Prop :=
  RangeMask (ofileAddr idx) 24 x

def PipeBytes (p : Fin 16) (x : Word) : Prop :=
  RangeMask (pipeAddr p) 4120 x

def ProcFdBytes (slot : Fin 16) (x : Word) : Prop :=
  RangeMask (Roles.procAddr slot + 0x308) 128 x

def FdSlotBytes (slot : Fin 16) (fd : Fin 32) (x : Word) : Prop :=
  RangeMask (fdAddr slot fd) 4 x

def AllOfileBytes (x : Word) : Prop :=
  0x211d60 ≤ x.toNat ∧ x.toNat < 0x212960

def AllPipeBytes (x : Word) : Prop :=
  0x212960 ≤ x.toNat ∧ x.toNat < 0x222ae0

def RamfsBytes (x : Word) : Prop :=
  0x222ae0 ≤ x.toNat ∧ x.toNat < 0x629980

theorem procFdBytes_bounds (slot : Fin 16) (h : ProcFdBytes slot x) :
    0x20d210 + slot.val * 0x390 + 0x308 ≤ x.toNat ∧
    x.toNat < 0x20d210 + slot.val * 0x390 + 0x388 := by
  have hp := procAddr_val slot
  have hs := slot.isLt
  have hadd : (Roles.procAddr slot + 0x308).toNat = 0x20d210 + slot.val * 0x390 + 0x308 := by
    have := small_add (a := Roles.procAddr slot) (i := 0x308) (by omega)
    simpa [hp] using this
  unfold ProcFdBytes RangeMask at h
  omega

theorem fdSlotBytes_toProcFd (slot : Fin 16) (fd : Fin 32) (h : FdSlotBytes slot fd x) :
    ProcFdBytes slot x := by
  have hfd := fdAddr_val slot fd
  have hp := procAddr_val slot
  have hs := slot.isLt; have hf := fd.isLt
  have hadd : (Roles.procAddr slot + 0x308).toNat = 0x20d210 + slot.val * 0x390 + 0x308 := by
    have := small_add (a := Roles.procAddr slot) (i := 0x308) (by omega)
    simpa [hp] using this
  unfold FdSlotBytes RangeMask at h
  unfold ProcFdBytes RangeMask
  omega

theorem ofileBytes_toAll (idx : Fin 128) (h : OfileBytes idx x) : AllOfileBytes x := by
  have hb := ofileAddr_bounds idx
  unfold OfileBytes RangeMask at h
  exact ⟨by omega, by omega⟩

theorem pipeBytes_toAll (p : Fin 16) (h : PipeBytes p x) : AllPipeBytes x := by
  have hb := pipeAddr_bounds p
  unfold PipeBytes RangeMask at h
  exact ⟨by omega, by omega⟩

theorem memLoad_eq_of_bytes (m1 m2 : Ram) (a : Word) (n : Nat)
    (eq : ∀ i < n / 8, m1[a + BitVec.ofNat 64 i]? = m2[a + BitVec.ofNat 64 i]?) :
    memLoad m1 a n = memLoad m2 a n :=
  memLoad_congr fun i hi => congrArg (fun o : Option UInt8 => o.getD 0) (eq i hi)

theorem memLoad_after_store_self {v : BitVec n}
    (h : ∀ x : Word, x.toNat < 0x1600000 → m'[x]? = (memStore m a v)[x]?)
    (hi : a.toNat + n / 8 ≤ 0x1600000) (div : n % 8 = 0) (sz : n ≤ 128) :
    memLoad m' a n = v := by
  refine (memLoad_eq_of_bytes m' (memStore m a v) a n fun i hi' => ?_).trans
    (memLoad_memStore m a div sz v)
  exact h _ (by rw [small_add (by omega)]; omega)

theorem memLoad_after_store_disjoint {v : BitVec n} (kbits : Nat)
    (h : ∀ x : Word, x.toNat < 0x1600000 → m'[x]? = (memStore m p v)[x]?)
    (ha : a.toNat + kbits / 8 ≤ 0x1600000) (hp : p.toNat + n / 8 ≤ 0x1600000)
    (disj : a.toNat + kbits / 8 ≤ p.toNat ∨ p.toNat + n / 8 ≤ a.toNat) :
    memLoad m' a kbits = memLoad m a kbits := by
  apply memLoad_eq_of_bytes
  intro i hi
  have ai := small_add (a := a) (i := i) (by omega)
  rw [h _ (by omega)]
  refine memStore_getElem?_of_ne _ _ _ _ ?_
  intro j hj eq
  have pj := small_add (a := p) (i := j) (by omega)
  rw [eq] at pj
  omega

theorem flowMemLoadEq (fl : Flow r k l P) (a : Word) (bits : Nat)
    (hi : a.toNat + bits / 8 ≤ 0x1600000)
    (off : ∀ j < bits / 8, ¬ P (a + BitVec.ofNat 64 j)) :
    memLoad (r.state l).cpu.external a bits = memLoad (r.state k).cpu.external a bits := by
  apply memLoad_eq_of_bytes
  intro i hi'
  have ai := small_add (a := a) (i := i) (by omega)
  exact fl.frame _ (.inl (by omega)) (off i hi')

theorem stillMemLoadEq (st : Still r k l) (a : Word) (bits : Nat)
    (hi : a.toNat + bits / 8 ≤ 0x1600000) :
    memLoad (r.state l).cpu.external a bits = memLoad (r.state k).cpu.external a bits :=
  flowMemLoadEq (P := fun _ => False) (Flow.plain st) a bits hi (fun _ _ h => h)

theorem flowContains (fl : Flow r k l P) (c : Contains (r.state k).cpu.external a ret)
    (off : ∀ j < 8, ¬ P (a + BitVec.ofNat 64 j)) :
    Contains (r.state l).cpu.external a ret := by
  refine ⟨fl.cell c.toCell, ?_⟩
  rw [flowMemLoadEq fl a 64 c.hi off, c.value]

theorem flowSpace {depth : Nat} (fl : Flow r k l P)
    (spOk : Space (r.state k).cpu.external sp depth) :
    Space (r.state l).cpu.external sp depth :=
  spOk.move fun _ c => fl.cell c

theorem flowStationary (fl : Flow r k l P) (e : Harness.Pipe)
    (off : ∀ x : Word, (Pipes.base e).toNat ≤ x.toNat → x.toNat < (Pipes.base e).toNat + 4120 → ¬ P x) :
    ∀ j, k ≤ j → j < l → Stationary r j e := by
  intro j jlo jhi
  have bd := baseLow e
  have hPipe (y : Word) (hy : (Pipes.base e).toNat ≤ y.toNat ∧ y.toNat < (Pipes.base e).toNat + 4120) :
      (r.state (j + 1)).cpu.external[y]? = (r.state j).cpu.external[y]? :=
    fl.tick j jlo jhi y (by omega) (off y hy.1 hy.2)
  have hWord (off0 : Nat) (ho : off0 + 4 ≤ 4120) :
      ramReadU32 (r.state (j + 1)).cpu.external (Pipes.base e + BitVec.ofNat 64 off0) =
      ramReadU32 (r.state j).cpu.external (Pipes.base e + BitVec.ofNat 64 off0) := by
    apply word_congr
    intro b hb
    have hadd : Pipes.base e + BitVec.ofNat 64 off0 + BitVec.ofNat 64 b =
        Pipes.base e + BitVec.ofNat 64 (off0 + b) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [hadd]
    have addr := small_add (a := Pipes.base e) (i := off0 + b) (by omega)
    exact congrArg (fun o : Option UInt8 => o.getD 0) (hPipe _ ⟨by omega, by omega⟩)
  refine ⟨?_, ?_, ?_⟩
  · have h0 := hWord 0 (by decide)
    rw [BitVec.add_zero] at h0
    exact congrArg (fun w : UInt32 => w == 1) h0
  · exact congrArg UInt32.toNat (hWord 16 (by decide))
  · intro idx hidx
    have addr := Pipes.cellVal e hidx
    unfold Harness.chunkMax at hidx
    exact congrArg (fun o : Option UInt8 => o.getD 0) (hPipe (Pipes.cell e idx) ⟨by omega, by omega⟩)

theorem memLoad_zero64_split (m : Ram) (a : Word) :
    memLoad (memStore m a 0#64) a 32 = 0#32 ∧
    memLoad (memStore m a 0#64) (a + 4) 32 = 0#32 := by
  have h0 : memLoad (memStore m a 0#64) a 64 = 0#64 :=
    memLoad_memStore m a (by decide) (by decide) 0#64
  have hl := X86Proofs.Refine.extractLsb'_memLoad (memStore m a 0#64) a (n := 64) 0 32
    (by decide) (by decide) (by decide)
  have hh := X86Proofs.Refine.extractLsb'_memLoad (memStore m a 0#64) a (n := 64) 32 32
    (by decide) (by decide) (by decide)
  rw [show a + BitVec.ofNat 64 (0 / 8) = a from BitVec.add_zero _, h0] at hl
  rw [show a + BitVec.ofNat 64 (32 / 8) = a + 4 from rfl, h0] at hh
  exact ⟨hl.symm, hh.symm⟩

theorem memLoad16_of_32 (m : Ram) (a : Word) :
    memLoad m a 16 = (memLoad m a 32).setWidth 16 :=
  Pipes.load16 m a

theorem memLoad8_at2_of_32 (m : Ram) (a : Word) :
    memLoad m (a + 2) 8 = (memLoad m a 32).extractLsb' 16 8 := by
  have h := X86Proofs.Refine.extractLsb'_memLoad m a (n := 32) 16 8
    (by decide) (by decide) (by decide)
  exact h.symm

theorem fdOfile_eq_number_mod (m : Ram) (slot : Fin 16) (fd : Fin 32) :
    fdOfile m slot fd = (JobChannel.HTTPS.Agent.number m slot fd).toNat % 65536 := by
  unfold fdOfile JobChannel.HTTPS.Agent.number
  have haddr : Roles.procAddr slot + BitVec.ofNat 64 (KernelLinkMap.pinned.procFdsOff + 4 * fd.val) = fdAddr slot fd := rfl
  rw [haddr, memLoad16_of_32, BitVec.toNat_setWidth, ← bits]

theorem fdFlags_eq_number_div (m : Ram) (slot : Fin 16) (fd : Fin 32) :
    (fdFlags m slot fd).toNat = ((JobChannel.HTTPS.Agent.number m slot fd).toNat / 65536) % 256 := by
  unfold fdFlags JobChannel.HTTPS.Agent.number
  have haddr : Roles.procAddr slot + BitVec.ofNat 64 (KernelLinkMap.pinned.procFdsOff + 4 * fd.val) = fdAddr slot fd := rfl
  rw [haddr, fdFlagsAddr_eq, memLoad8_at2_of_32, BitVec.extractLsb'_toNat, ← bits]
  simp [Nat.shiftRight_eq_div_pow]

theorem memLoad_after_store32_split {fd : Fin 32} (v : BitVec 32)
    (h : ∀ x : Word, x.toNat < 0x1600000 → m'[x]? = (memStore m (fdAddr slot fd) v)[x]?) :
    fdOfile m' slot fd = (v.setWidth 16).toNat ∧
    fdFlags m' slot fd = v.extractLsb' 16 8 := by
  have hb := fdAddr_bounds slot fd
  have hw : memLoad m' (fdAddr slot fd) 32 = v :=
    memLoad_after_store_self h (by omega) (by decide) (by decide)
  constructor
  · unfold fdOfile; rw [memLoad16_of_32, hw]
  · unfold fdFlags; rw [fdFlagsAddr_eq, memLoad8_at2_of_32, hw]

theorem sub8Bound (c : Cell m (sp - 8)) : (sp - 8).toNat + 8 ≤ sp.toNat := by
  have hlo := c.lo; have hhi := c.hi
  have hsub : (sp - 8 + 8).toNat = (sp - 8).toNat + 8 := by
    rw [BitVec.toNat_add, show (8 : Word).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.sub_add_cancel] at hsub; omega

theorem pushFlow {z w : Word} (h : Pushed r k root q (reg (stage r k) 4 - 8) w)
    (le : (reg (stage r k) 4).toNat ≤ z.toNat) :
    Flow r k (k + 1) (StackPart z) :=
  Flow.push h (Nat.le_trans (sub8Bound h.entry) le)

theorem sub8_le {z : Word} (c : Cell m (sp - 8)) (le : sp.toNat ≤ z.toNat) :
    (sp - 8).toNat ≤ z.toNat :=
  Nat.le_trans (by have := sub8Bound c; omega) le

theorem callee_saved_mem (j : BitVec 5) :
    callee j ↔ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 := by
  revert j; unfold callee; decide

theorem fd_valid_cond (w : BitVec 32) :
    condHolds 3 (cmpSpec ((0xffffff7f#32 + w).setWidth 16) ((0x80#8).signExtend 16)) =
      decide (1 ≤ (w.setWidth 16).toNat ∧ (w.setWidth 16).toNat ≤ 128) := by
  rw [condHolds_3]
  have hcf : (cmpSpec ((0xffffff7f#32 + w).setWidth 16) ((0x80#8).signExtend 16)).CF =
      decide (((0xffffff7f#32 + w).setWidth 16).toNat < 65408) := rfl
  rw [hcf]
  have hlo : ((0xffffff7f#32 + w).setWidth 16).toNat = (65407 + (w.setWidth 16).toNat) % 65536 := by
    simp only [BitVec.toNat_setWidth, BitVec.toNat_add]
    have hc : (0xffffff7f#32).toNat = 4294967167 := rfl
    have hw := w.isLt
    omega
  have h16 : (w.setWidth 16).toNat < 65536 := (w.setWidth 16).isLt
  rw [hlo]
  by_cases h1 : 1 ≤ (w.setWidth 16).toNat ∧ (w.setWidth 16).toNat ≤ 128
  · rw [decide_eq_true h1, decide_eq_false (by omega)]; rfl
  · rw [decide_eq_false h1, decide_eq_true (by omega)]; rfl

theorem ofile_kind_file_cond (kind : BitVec 32) :
    condHolds 2 (cmpSpec (kind + 0xffffffff#32) ((2#8).signExtend 32)) =
      decide (kind = 1#32 ∨ kind = 2#32) := by
  rw [condHolds_2]
  have hcf : (cmpSpec (kind + 0xffffffff#32) ((2#8).signExtend 32)).CF =
      decide ((kind + 0xffffffff#32).toNat < 2) := rfl
  rw [hcf]
  have hadd : (kind + 0xffffffff#32).toNat = (kind.toNat + 4294967295) % 4294967296 := by
    rw [BitVec.toNat_add]; rfl
  have hk := kind.isLt
  rw [hadd]
  by_cases h1 : kind = 1#32 ∨ kind = 2#32
  · rw [decide_eq_true h1]
    rcases h1 with rfl | rfl
    · have h1n : (1#32).toNat = 1 := rfl
      rw [h1n, decide_eq_true (by omega)]
    · have h2n : (2#32).toNat = 2 := rfl
      rw [h2n, decide_eq_true (by omega)]
  · have hne1 : kind.toNat ≠ 1 := fun e => h1 (.inl (BitVec.eq_of_toNat_eq e))
    have hne2 : kind.toNat ≠ 2 := fun e => h1 (.inr (BitVec.eq_of_toNat_eq e))
    rw [decide_eq_false h1, decide_eq_false (by omega)]

private theorem num_shl_eq (n s : Nat) (h : n * 2^s < 2^64) :
    num n <<< s = num (n * 2^s) := by
  apply BitVec.eq_of_toNat_eq
  unfold num
  have h1 : 1 ≤ 2^s := Nat.one_le_two_pow
  have hn : n < 2^64 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right n (by omega)) h
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt h]

private theorem ofile_triple_shl (idx : Fin 128) :
    ((num idx.val + (num idx.val <<< 1) + 0) <<< 3) = num (24 * idx.val) := by
  have hi := idx.isLt
  rw [num_shl_eq idx.val 1 (by omega), num_add, show (0 : Word) = num 0 from rfl, num_add,
    num_shl_eq _ 3 (by omega)]
  congr 1; omega

theorem ofile_index_addr (idx : Fin 128) :
    ((num idx.val + (num idx.val <<< 1) + 0) <<< 3) + 0x211d60 = ofileAddr idx := by
  rw [ofile_triple_shl, show (0x211d60 : Word) = num 0x211d60 from rfl, num_add]
  unfold ofileAddr; congr 1; omega

theorem ofile_kind_addr (idx : Fin 128) :
    ((num idx.val + (num idx.val <<< 1) + 0) <<< 3) + 0x211d64 = ofileAddr idx + 4 := by
  rw [ofile_triple_shl, show (0x211d64 : Word) = num 0x211d64 from rfl, num_add]
  unfold ofileAddr
  rw [show (4 : Word) = num 4 from rfl, num_add]
  congr 1; omega

theorem ofile_link_addr (idx : Fin 128) :
    ((num idx.val + (num idx.val <<< 1) + 0) <<< 3) + 0x211d68 = ofileAddr idx + 8 := by
  rw [ofile_triple_shl, show (0x211d68 : Word) = num 0x211d68 from rfl, num_add]
  unfold ofileAddr
  rw [show (8 : Word) = num 8 from rfl, num_add]
  congr 1; omega

theorem pipe_imul_stride (p : Fin 16) :
    BitVec.ofInt 64 ((num p.val).toInt * ((0x1018#32).signExtend 64).toInt) = num (4120 * p.val) := by
  have hp := p.isLt
  have h1 : (num p.val).toInt = (p.val : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]
    have hn : (num p.val).toNat = p.val := by
      unfold num; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [hn, ite_eq_left (by omega)]
  have h2 : ((0x1018#32).signExtend 64).toInt = 4120 := rfl
  rw [h1, h2]
  have hmul : (p.val : Int) * 4120 = ((4120 * p.val : Nat) : Int) := by omega
  rw [hmul, BitVec.ofInt_natCast]
  rfl

theorem pipe_field_addr (p : Fin 16) (off : Nat) (ho : off ≤ 24) :
    num (4120 * p.val) + BitVec.ofNat 64 (0x212960 + off) = pipeAddr p + BitVec.ofNat 64 off := by
  have hp := p.isLt
  apply BitVec.eq_of_toNat_eq
  have hb := pipeAddr_val p
  rw [small_add (a := pipeAddr p) (i := off) (by omega), hb]
  simp only [num, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem fd_sib_addr (slot : Fin 16) (fd : Fin 32) :
    Roles.procAddr slot + (num fd.val <<< 2) + 0x308 = fdAddr slot fd := by
  have hf := fd.isLt
  rw [num_shl_eq fd.val 2 (by omega), BitVec.add_assoc,
    show (0x308 : Word) = num 0x308 from rfl, num_add]
  unfold fdAddr; congr 2; omega

theorem fdFlags_sib_addr (slot : Fin 16) (fd : Fin 32) :
    Roles.procAddr slot + (num fd.val <<< 2) + 0x30a = fdFlagsAddr slot fd := by
  have hf := fd.isLt
  rw [num_shl_eq fd.val 2 (by omega), BitVec.add_assoc,
    show (0x30a : Word) = num 0x30a from rfl, num_add]
  unfold fdFlagsAddr; congr 2; omega

theorem testFlags_zf {n : Nat} {v : BitVec n} {f : StatusFlags}
    (h : (testFlags v).Allows f) : condHolds 4 f = decide (v = 0#n) := by
  have hzf : f.ZF = (v == 0#n) := h.2.2.2.1
  rw [condHolds_4, hzf, beq_zero_eq_decide]

theorem testFlags_sf {n : Nat} {v : BitVec n} {f : StatusFlags}
    (h : (testFlags v).Allows f) : condHolds 8 f = v.msb := by
  have hsf : f.SF = v.msb := h.2.2.2.2.1
  rw [condHolds_8, hsf]

theorem orFlags_zf {n : Nat} {v : BitVec n} {f : StatusFlags}
    (h : (orFlags v).Allows f) : condHolds 4 f = decide (v = 0#n) := by
  have hzf : f.ZF = (v == 0#n) := h.2.2.2.1
  rw [condHolds_4, hzf, beq_zero_eq_decide]

theorem decSpec_zf {n : Nat} (f : StatusFlags) (x : BitVec n) :
    condHolds 4 (decSpec f x).2 = decide (x - 1 = 0#n) := by
  rw [condHolds_4]
  exact beq_zero_eq_decide (x - 1)

theorem cmpSpec_ja {n : Nat} (x y : BitVec n) :
    condHolds 7 (cmpSpec x y) = decide (y.toNat < x.toNat) := by
  rw [condHolds_7, cmpSpec_ZF]
  have hcf : (cmpSpec x y).CF = decide (x.toNat < y.toNat) := rfl
  rw [hcf]
  by_cases hlt : x.toNat < y.toNat
  · rw [decide_eq_true hlt, decide_eq_false (by omega)]; rfl
  · by_cases heq : x = y
    · subst heq; rw [decide_eq_false hlt, beq_self_eq_true]; rfl
    · have hne : x.toNat ≠ y.toNat := fun e => heq (BitVec.eq_of_toNat_eq e)
      rw [decide_eq_false hlt, beq_eq_false_iff_ne.mpr heq, decide_eq_true (by omega)]; rfl

theorem cmpSpec_jg (x y : BitVec 64) :
    condHolds 15 (cmpSpec x y) = decide (y.toInt < x.toInt) := by
  rw [condHolds_15, cmpSpec_ZF]
  have hsf : (cmpSpec x y).SF = (x - y).msb := rfl
  have hof : (cmpSpec x y).OF = decide ((x - y).toInt ≠ x.toInt - y.toInt) := rfl
  rw [hsf, hof]
  have hmsb : (x - y).msb = decide ((x - y).toInt < 0) := by
    rw [BitVec.msb_eq_toInt]
  rw [hmsb]
  have hx := x.toInt_lt; have hxl := x.le_toInt
  have hy := y.toInt_lt; have hyl := y.le_toInt
  have hr : (x - y).toInt = (x.toInt - y.toInt).bmod (2^64) := BitVec.toInt_sub
  have hbm : ∀ z : Int, -(2^64 : Int) ≤ z → z < 2^64 →
      z.bmod (2^64) =
        if z < -(2^63 : Int) then z + 2^64
        else if (2^63 : Int) ≤ z then z - 2^64
        else z := by
    intro z hlo hhi
    unfold Int.bmod
    dsimp only
    omega
  have hr2 := hbm (x.toInt - y.toInt) (by omega) (by omega)
  rw [← hr] at hr2
  by_cases heq : x = y
  · subst heq
    rw [beq_self_eq_true, show decide (x.toInt < x.toInt) = false from decide_eq_false (by omega)]; rfl
  · have hne : x.toInt ≠ y.toInt := fun e => heq (BitVec.eq_of_toInt_eq e)
    rw [beq_eq_false_iff_ne.mpr heq]
    by_cases hlt : y.toInt < x.toInt
    · rw [decide_eq_true hlt]
      by_cases hov : (2^63 : Int) ≤ x.toInt - y.toInt
      · have hval : (x - y).toInt = x.toInt - y.toInt - 2^64 := by
          rw [hr2, ite_eq_right (by omega), ite_eq_left hov]
        rw [decide_eq_true (by omega), decide_eq_true (by omega)]; rfl
      · have hval : (x - y).toInt = x.toInt - y.toInt := by
          rw [hr2, ite_eq_right (by omega), ite_eq_right hov]
        rw [decide_eq_false (by omega), decide_eq_false (by omega)]; rfl
    · rw [decide_eq_false hlt]
      by_cases hov : x.toInt - y.toInt < -(2^63 : Int)
      · have hval : (x - y).toInt = x.toInt - y.toInt + 2^64 := by
          rw [hr2, ite_eq_left hov]
        rw [decide_eq_false (by omega), decide_eq_true (by omega)]; rfl
      · have hval : (x - y).toInt = x.toInt - y.toInt := by
          rw [hr2, ite_eq_right hov, ite_eq_right (by omega)]
        rw [decide_eq_true (by omega), decide_eq_false (by omega)]; rfl

private theorem storeWithEffect {op : Cpu → X86Proofs.Effect} {pre : Cpu → Prop} {bs : List UInt8}
    (o : Ordinary r) (h : Reached r k root p) (q : Word) {bits : Nat} (v : BitVec bits)
    (wr : Writable (r.state k).cpu.external a (bits / 8))
    (run : letI := binding r k; letI := fetch root;
      @StepEffect Uart.Bus _ _ _ _ (fetch root) pre (codeRange p bs) op)
    (same : letI := binding r k; letI := fetch root;
      @StepExact Uart.Bus _ _ _ _ (fetch root) pre (codeRange p bs) op)
    (ok : pre (stage r k)) (part : Slice p bs)
    (mem : (applyWrites (stage r k) (op (stage r k)).writes).external = memStore (stage r k).external a v)
    (dest : (op (stage r k)).rip = q)
    (regs : ∀ j, Component.reg j ∉ (op (stage r k)).components)
    (hi : a.toNat + bits / 8 ≤ 0x1200000)
    (mask : ∀ j < bits / 8, P (a + BitVec.ofNat 64 j)) :
    Reached r (k + 1) root q ∧
    (∀ j, reg (stage r (k + 1)) j = reg (stage r k) j) ∧
    Flow r k (k + 1) P ∧
    (∀ x : Word, x.toNat < 0x1600000 →
      (r.state (k + 1)).cpu.external[x]? = (memStore (r.state k).cpu.external a v)[x]?) ∧
    ∃ t : Cpu, flags (stage r (k + 1)) = flags t ∧
      (letI : MemoryLayout Uart.Bus := layout; (op (stage r k)).Holds (stage r k) t) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have wr' : Writable (stage r k).external.ram a (bits / 8) := by rw [stage_ram]; exact wr
  have here := part.fetch (s := stage r k) h.code
  obtain ⟨t, step, ready, e⟩ := run (stage r k) h.ready.toReady here ok
  have eq := (same (stage r k) h.ready.toReady here ok t step).trans mem
  have st : @Store (binding r k) root (stage r k) t q a bits v :=
    ⟨⟨step, Ready.active (root := root) ready, e.rip.trans dest, eq,
      by rw [eq, store_ram],
      by rw [eq, store_quiet _ _ _ (fun _ lt => wr'.low lt)],
      e.agrees.rest⟩,
     fun j => e.agrees.agree (.reg j) (regs j) rfl⟩
  obtain ⟨hreach, hregs, hflow, hafter⟩ := lowStoreFlow o h.covered st hi mask
  have eff : EffectAt r k root t q a v := st.toWriteEdge
  have res : quietResult r k t := eff.processor o.booted
  have hfl : flags (stage r (k + 1)) = flags t := by rw [res.next o]; rfl
  exact ⟨hreach, hregs, hflow, hafter, t, hfl, e⟩

theorem mov64RRStep (o : Ordinary r) (h : Reached r k root p) (rex modrm : UInt8)
    (hrex : RexWPrefix rex.toBitVec) (hmod : modrmMod modrm = 3)
    (part : Slice p [rex, 0x89, modrm]) :
    Changed r k root (p + 3)
      (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm))
      (reg (stage r k) (gprNumber 0 (rexR rex.toBitVec) (modrmReg modrm))) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  obtain ⟨_, step, e⟩ := plain h (p + 3)
    (mov_r64_r64_effect_step p rex modrm hrex hmod)
    (mov_r64_r64_effect_exact p rex modrm hrex hmod) h.pc part rfl rfl
  exact Fetched.change step o e.writes fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg _, .rip]; simp; exact ne) rfl

theorem mov32RRStep (o : Ordinary r) (h : Reached r k root p) (modrm : UInt8)
    (hmod : modrmMod modrm = 3) (part : Slice p [0x89, modrm]) :
    Changed r k root (p + 2)
      (gprNumber 0 0 (modrmRm modrm))
      ((lo (stage r k) (gprNumber 0 0 (modrmReg modrm))).setWidth 64) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  obtain ⟨_, step, e⟩ := plain h (p + 2)
    (mov_r32_r32_effect_step p modrm hmod)
    (mov_r32_r32_effect_exact p modrm hmod) h.pc part rfl rfl
  exact Fetched.change step o e.writes fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg _, .rip]; simp; exact ne) rfl

theorem mov32RRRexStep (o : Ordinary r) (h : Reached r k root p) (rex modrm : UInt8)
    (hrex : RexNoWPrefix rex.toBitVec) (hmod : modrmMod modrm = 3)
    (part : Slice p [rex, 0x89, modrm]) :
    Changed r k root (p + 3)
      (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm))
      ((lo (stage r k) (gprNumber 0 (rexR rex.toBitVec) (modrmReg modrm))).setWidth 64) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  obtain ⟨_, step, e⟩ := plain h (p + 3)
    (mov_r32_r32_rex_effect_step p rex modrm hrex hmod)
    (mov_r32_r32_rex_effect_exact p rex modrm hrex hmod) h.pc part rfl rfl
  exact Fetched.change step o e.writes fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg _, .rip]; simp; exact ne) rfl

theorem mov32Imm32Step (o : Ordinary r) (h : Reached r k root p) (op : UInt8)
    (hop : MovImmOpcode op) (imm : BitVec 32)
    (part : Slice p (op :: immBytes 32 imm)) :
    Changed r k root (p + 5) (gprNumber 0 0 (opcodeReg op)) (imm.setWidth 64) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  obtain ⟨_, step, e⟩ := plain h (p + 5)
    (mov_r32_imm32_effect_step p op hop imm)
    (mov_r32_imm32_effect_exact p op hop imm) h.pc part rfl rfl
  exact Fetched.change step o e.writes fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg _, .rip]; simp; exact ne) rfl

theorem xor32SelfStep (o : Ordinary r) (h : Reached r k root p) (modrm : UInt8)
    (hmod : modrmMod modrm = 3) (hsame : modrmRm modrm = modrmReg modrm)
    (part : Slice p [0x31, modrm]) :
    Changed r k root (p + 2) (gprNumber 0 0 (modrmRm modrm)) 0 := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  obtain ⟨t, step, e⟩ := plain h (p + 2)
    (xor_r32_r32_effect_step p modrm hmod)
    (xor_r32_r32_effect_exact p modrm hmod) h.pc part rfl rfl
  have hz : reg t (gprNumber 0 0 (modrmRm modrm)) = 0 := by
    have w := e.writes
    change reg t _ = ((lo (stage r k) _ ^^^ lo (stage r k) _).setWidth 64) at w
    rw [hsame] at w ⊢
    rw [BitVec.xor_self] at w
    exact w
  exact Fetched.change step o hz fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg _, .flags, .rip]; simp; exact ne) rfl

theorem xor32SelfRexStep (o : Ordinary r) (h : Reached r k root p) (rex modrm : UInt8)
    (hrex : RexNoWPrefix rex.toBitVec) (hmod : modrmMod modrm = 3)
    (hsame : gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm) =
             gprNumber 0 (rexR rex.toBitVec) (modrmReg modrm))
    (part : Slice p [rex, 0x31, modrm]) :
    Changed r k root (p + 3) (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)) 0 := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  obtain ⟨t, step, e⟩ := plain h (p + 3)
    (xor_r32_r32_rex_effect_step p rex modrm hrex hmod)
    (xor_r32_r32_rex_effect_exact p rex modrm hrex hmod) h.pc part rfl rfl
  have hz : reg t (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)) = 0 := by
    have w := e.writes
    change reg t _ = ((lo (stage r k) _ ^^^ lo (stage r k) _).setWidth 64) at w
    rw [← hsame, BitVec.xor_self] at w
    exact w
  exact Fetched.change step o hz fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg _, .flags, .rip]; simp; exact ne) rfl

theorem lea64Step (o : Ordinary r) (h : Reached r k root p) (rex : UInt8)
    (hrex : RexWPrefix rex.toBitVec) (dst : BitVec 3) (am : AddrMode)
    (hv : am.Valid) (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB)
    (part : Slice p (rex :: 0x8D :: am.modrm dst :: am.tail)) :
    Changed r k root (p + num (3 + am.tail.length))
      (gprNumber 0 (rexR rex.toBitVec) dst)
      (am.addr (stage r k) (p + num (3 + am.tail.length))) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  obtain ⟨_, step, e⟩ := plain h (p + num (3 + am.tail.length))
    (lea_r64_effect_step p rex hrex dst am hv hx hb)
    (lea_r64_effect_exact p rex hrex dst am hv hx hb) h.pc part rfl rfl
  exact Fetched.change step o e.writes fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg _, .rip]; simp; exact ne) rfl

theorem lea32Step (o : Ordinary r) (h : Reached r k root p) (dst : BitVec 3)
    (am : AddrMode) (hv : am.Valid) (hx : am.rexX = 0) (hb : am.rexB = 0)
    (part : Slice p (0x8D :: am.modrm dst :: am.tail)) :
    Changed r k root (p + num (2 + am.tail.length)) (gprNumber 0 0 dst)
      (((am.addr (stage r k) (p + num (2 + am.tail.length))).setWidth 32).setWidth 64) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  obtain ⟨_, step, e⟩ := plain h (p + num (2 + am.tail.length))
    (lea_r32_effect_step p dst am hv hx hb)
    (lea_r32_effect_exact p dst am hv hx hb) h.pc part rfl rfl
  exact Fetched.change step o e.writes fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg _, .rip]; simp; exact ne) rfl

theorem imul64Imm32Step (o : Ordinary r) (h : Reached r k root p) (rex modrm : UInt8)
    (hrex : RexWPrefix rex.toBitVec) (hmod : modrmMod modrm = 3) (imm : BitVec 32)
    (part : Slice p (rex :: 0x69 :: modrm :: immBytes 32 imm)) :
    Changed r k root (p + 7) (gprNumber 0 (rexR rex.toBitVec) (modrmReg modrm))
      (BitVec.ofInt 64 ((reg (stage r k) (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm))).toInt *
        (imm.signExtend 64).toInt)) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  obtain ⟨_, step, e⟩ := plain h (p + 7)
    (imul_r64_r64_imm32_effect_step p rex hrex modrm hmod imm)
    (imul_r64_r64_imm32_effect_exact p rex hrex modrm hmod imm) h.pc part rfl rfl
  exact Fetched.change step o e.writes fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg _, .flags, .rip]; simp; exact ne) rfl

theorem inc64Step (o : Ordinary r) (h : Reached r k root p) (rex modrm : UInt8)
    (hrex : RexWPrefix rex.toBitVec) (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 0)
    (part : Slice p [rex, 0xFF, modrm]) :
    Changed r k root (p + 3) (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm))
      (reg (stage r k) (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)) + 1) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  obtain ⟨_, step, e⟩ := plain h (p + 3)
    (inc_r64_effect_step p rex modrm hrex hmod hreg)
    (inc_r64_effect_exact p rex modrm hrex hmod hreg) h.pc part rfl rfl
  exact Fetched.change step o e.writes fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg _, .flags, .rip]; simp; exact ne) rfl

theorem dec32Step (o : Ordinary r) (h : Reached r k root p) (modrm : UInt8)
    (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 1)
    (part : Slice p [0xFF, modrm]) :
    let dst := gprNumber 0 0 (modrmRm modrm)
    Changed r k root (p + 2) dst ((lo (stage r k) dst - 1).setWidth 64) ∧
    flags (stage r (k + 1)) = (decSpec (flags (stage r k)) (lo (stage r k) dst)).2 := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  obtain ⟨_, step, e⟩ := plain h (p + 2)
    (dec_r32_effect_step p modrm hmod hreg)
    (dec_r32_effect_exact p modrm hmod hreg) h.pc part rfl rfl
  refine ⟨Fetched.change step o e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg _, .flags, .rip]; simp; exact ne) rfl), ?_⟩
  rw [(Fetched.result step o).next o]
  exact exactFlags e.flags

theorem add64Imm8Step (o : Ordinary r) (h : Reached r k root p) (rex modrm : UInt8)
    (imm : BitVec 8) (hrex : RexWPrefix rex.toBitVec) (hmod : modrmMod modrm = 3)
    (hreg : modrmReg modrm = 0) (part : Slice p (rex :: 0x83 :: modrm :: immBytes 8 imm)) :
    Changed r k root (p + 4) (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm))
      (reg (stage r k) (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)) + imm.signExtend 64) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  obtain ⟨_, step, e⟩ := plain h (p + 4)
    (add_r64_imm8_effect_step p rex modrm imm hrex hmod hreg)
    (add_r64_imm8_effect_exact p rex modrm imm hrex hmod hreg) h.pc part rfl rfl
  exact Fetched.change step o e.writes fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg _, .flags, .rip]; simp; exact ne) rfl

theorem andAlImm8Step (o : Ordinary r) (h : Reached r k root p) (imm : BitVec 8)
    (part : Slice p (0x24 :: immBytes 8 imm)) :
    Changed r k root (p + 2) 0
      (mergeGPR 8 ((reg (stage r k) 0).setWidth 8 &&& imm) (reg (stage r k) 0)) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  obtain ⟨t, step, e⟩ := plain h (p + 2)
    (and_al_imm8_effect_step p imm)
    (and_al_imm8_effect_exact p imm) h.pc part rfl rfl
  have hw : reg t 0 = mergeGPR 8 ((reg (stage r k) 0).setWidth 8 &&& imm) (reg (stage r k) 0) := by
    have w := e.writes
    change reg t 0 = mergeGPR 8 ((reg (stage r k) 0).setWidth 8 &&& imm.signExtend 8) (reg (stage r k) 0) at w
    rwa [BitVec.signExtend_eq] at w
  exact Fetched.change step o hw fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0, .flags, .rip]; simp; exact ne) rfl

theorem and8Imm8Step (o : Ordinary r) (h : Reached r k root p) (modrm : UInt8)
    (imm : BitVec 8) (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 4)
    (hrm : (modrmRm modrm).toNat < 4)
    (part : Slice p (0x80 :: modrm :: immBytes 8 imm)) :
    let dst := gprNumber 0 0 (modrmRm modrm)
    Changed r k root (p + 3) dst
      (mergeGPR 8 ((reg (stage r k) dst).setWidth 8 &&& imm) (reg (stage r k) dst)) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  obtain ⟨t, step, e⟩ := plain h (p + 3)
    (and_r8_imm8_effect_step p modrm imm hmod hreg hrm)
    (and_r8_imm8_effect_exact p modrm imm hmod hreg hrm) h.pc part rfl rfl
  have hw : reg t (gprNumber 0 0 (modrmRm modrm)) =
      mergeGPR 8 ((reg (stage r k) (gprNumber 0 0 (modrmRm modrm))).setWidth 8 &&& imm)
        (reg (stage r k) (gprNumber 0 0 (modrmRm modrm))) := by
    have w := e.writes
    change reg t _ = mergeGPR 8 ((reg (stage r k) _).setWidth 8 &&& imm.signExtend 8) (reg (stage r k) _) at w
    rwa [BitVec.signExtend_eq] at w
  exact Fetched.change step o hw fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg _, .flags, .rip]; simp; exact ne) rfl

theorem and8Imm8RexStep (o : Ordinary r) (h : Reached r k root p) (rex modrm : UInt8)
    (imm : BitVec 8) (hrex : RexPrefix rex.toBitVec) (hmod : modrmMod modrm = 3)
    (hreg : modrmReg modrm = 4)
    (part : Slice p (rex :: 0x80 :: modrm :: immBytes 8 imm)) :
    let dst := gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)
    Changed r k root (p + 4) dst
      (mergeGPR 8 ((reg (stage r k) dst).setWidth 8 &&& imm) (reg (stage r k) dst)) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  obtain ⟨t, step, e⟩ := plain h (p + 4)
    (and_r8_imm8_rex_effect_step p rex modrm imm hrex hmod hreg)
    (and_r8_imm8_rex_effect_exact p rex modrm imm hrex hmod hreg) h.pc part rfl rfl
  have hw : reg t (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)) =
      mergeGPR 8 ((reg (stage r k) (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm))).setWidth 8 &&& imm)
        (reg (stage r k) (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm))) := by
    have w := e.writes
    change reg t _ = mergeGPR 8 ((reg (stage r k) _).setWidth 8 &&& imm.signExtend 8) (reg (stage r k) _) at w
    rwa [BitVec.signExtend_eq] at w
  exact Fetched.change step o hw fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg _, .flags, .rip]; simp; exact ne) rfl

theorem or8RRStep (o : Ordinary r) (h : Reached r k root p) (modrm : UInt8)
    (hmod : modrmMod modrm = 3) (hreg : (modrmReg modrm).toNat < 4)
    (hrm : (modrmRm modrm).toNat < 4) (part : Slice p [0x08, modrm]) :
    let dst := gprNumber 0 0 (modrmRm modrm)
    let src := gprNumber 0 0 (modrmReg modrm)
    Changed r k root (p + 2) dst
      (mergeGPR 8 ((reg (stage r k) dst).setWidth 8 ||| (reg (stage r k) src).setWidth 8)
        (reg (stage r k) dst)) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  obtain ⟨_, step, e⟩ := plain h (p + 2)
    (or_r8_r8_effect_step p modrm hmod hreg hrm)
    (or_r8_r8_effect_exact p modrm hmod hreg hrm) h.pc part rfl rfl
  exact Fetched.change step o e.writes fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg _, .flags, .rip]; simp; exact ne) rfl

theorem or8RRRexStep (o : Ordinary r) (h : Reached r k root p) (rex modrm : UInt8)
    (hrex : RexPrefix rex.toBitVec) (hmod : modrmMod modrm = 3)
    (part : Slice p [rex, 0x08, modrm]) :
    let dst := gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)
    let src := gprNumber 0 (rexR rex.toBitVec) (modrmReg modrm)
    Changed r k root (p + 3) dst
      (mergeGPR 8 ((reg (stage r k) dst).setWidth 8 ||| (reg (stage r k) src).setWidth 8)
        (reg (stage r k) dst)) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  obtain ⟨_, step, e⟩ := plain h (p + 3)
    (or_r8_r8_rex_effect_step p rex modrm hrex hmod)
    (or_r8_r8_rex_effect_exact p rex modrm hrex hmod) h.pc part rfl rfl
  exact Fetched.change step o e.writes fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg _, .flags, .rip]; simp; exact ne) rfl

theorem setccStep (o : Ordinary r) (h : Reached r k root p) (cond : BitVec 4)
    (modrm : UInt8) (hmod : modrmMod modrm = 3) (hrm : (modrmRm modrm).toNat < 4)
    (c : Bool) (hc : cc (stage r k) cond = c)
    (part : Slice p [0x0F, setccOpcode cond, modrm]) :
    let dst := gprNumber 0 0 (modrmRm modrm)
    Changed r k root (p + 3) dst
      (mergeGPR 8 (if c then 1#8 else 0#8) (reg (stage r k) dst)) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  obtain ⟨_, step, e⟩ := plain h (p + 3)
    (setcc_r8_effect_step p cond modrm hmod hrm c)
    (setcc_r8_effect_exact p cond modrm hmod hrm c) ⟨h.pc, hc⟩ part rfl rfl
  exact Fetched.change step o e.writes fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg _, .rip]; simp; exact ne) rfl

theorem setccRexStep (o : Ordinary r) (h : Reached r k root p) (cond : BitVec 4)
    (rex modrm : UInt8) (hrex : RexPrefix rex.toBitVec) (hmod : modrmMod modrm = 3)
    (c : Bool) (hc : cc (stage r k) cond = c)
    (part : Slice p [rex, 0x0F, setccOpcode cond, modrm]) :
    let dst := gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)
    Changed r k root (p + 4) dst
      (mergeGPR 8 (if c then 1#8 else 0#8) (reg (stage r k) dst)) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  obtain ⟨_, step, e⟩ := plain h (p + 4)
    (setcc_r8_rex_effect_step p cond rex hrex modrm hmod c)
    (setcc_r8_rex_effect_exact p cond rex hrex modrm hmod c) ⟨h.pc, hc⟩ part rfl rfl
  exact Fetched.change step o e.writes fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg _, .rip]; simp; exact ne) rfl

theorem nop3Step (o : Ordinary r) (h : Reached r k root p)
    (part : Slice p [0x0F, 0x1F, 0x00]) :
    Retained r k root (p + 3) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  let am : AddrMode := .base 0 .none
  have hbytes : encodeNopM [] am = [0x0F, 0x1F, 0x00] := by decide
  have hlen : nopMemLen [] am = 3 := by decide
  obtain ⟨_, step, e⟩ := plain h (p + 3)
    (nop_m_effect_step p [] (by decide) (by decide) am (by decide) (by decide) (by decide))
    (nop_m_effect_exact p [] (by decide) (by decide) am (by decide) (by decide) (by decide))
    h.pc (hbytes ▸ part) (by rw [hlen]; rfl) rfl
  exact Fetched.keep step o fun j =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem test64SelfStep (o : Ordinary r) (h : Reached r k root p) (rex modrm : UInt8)
    (hrex : RexWPrefix rex.toBitVec) (hmod : modrmMod modrm = 3)
    (hsame : gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm) =
             gprNumber 0 (rexR rex.toBitVec) (modrmReg modrm))
    (part : Slice p [rex, 0x85, modrm]) :
    let src := gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)
    Retained r k root (p + 3) ∧
    cc (stage r (k + 1)) 4 = decide (reg (stage r k) src = 0) ∧
    cc (stage r (k + 1)) 8 = (reg (stage r k) src).msb := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  obtain ⟨t, step, e⟩ := plain h (p + 3)
    (test_r64_r64_effect_step p rex modrm hrex hmod)
    (test_r64_r64_effect_exact p rex modrm hrex hmod) h.pc part rfl rfl
  have hf := e.flags
  change (testFlags (reg (stage r k) _ &&& reg (stage r k) _)).Allows (flags t) at hf
  rw [← hsame, BitVec.and_self] at hf
  refine ⟨Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl), ?_, ?_⟩
  · rw [cc, (Fetched.result step o).next o]; exact testFlags_zf hf
  · rw [cc, (Fetched.result step o).next o]; exact testFlags_sf hf

theorem test32SelfStep (o : Ordinary r) (h : Reached r k root p) (modrm : UInt8)
    (hmod : modrmMod modrm = 3) (hsame : modrmRm modrm = modrmReg modrm)
    (part : Slice p [0x85, modrm]) :
    let src := gprNumber 0 0 (modrmRm modrm)
    Retained r k root (p + 2) ∧
    cc (stage r (k + 1)) 4 = decide (lo (stage r k) src = 0) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  obtain ⟨t, step, e⟩ := plain h (p + 2)
    (test_r32_r32_effect_step p modrm hmod)
    (test_r32_r32_effect_exact p modrm hmod) h.pc part rfl rfl
  have hf := e.flags
  change (testFlags (lo (stage r k) _ &&& lo (stage r k) _)).Allows (flags t) at hf
  rw [hsame, BitVec.and_self] at hf
  refine ⟨Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl), ?_⟩
  rw [cc, (Fetched.result step o).next o, hsame]; exact testFlags_zf hf

theorem test8SelfStep (o : Ordinary r) (h : Reached r k root p) (modrm : UInt8)
    (hmod : modrmMod modrm = 3) (hreg : (modrmReg modrm).toNat < 4)
    (hrm : (modrmRm modrm).toNat < 4) (hsame : modrmRm modrm = modrmReg modrm)
    (part : Slice p [0x84, modrm]) :
    let src := gprNumber 0 0 (modrmRm modrm)
    Retained r k root (p + 2) ∧
    cc (stage r (k + 1)) 4 = decide ((reg (stage r k) src).setWidth 8 = 0) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  obtain ⟨t, step, e⟩ := plain h (p + 2)
    (test_r8_r8_effect_step p modrm hmod hreg hrm)
    (test_r8_r8_effect_exact p modrm hmod hreg hrm) h.pc part rfl rfl
  have hf := e.flags
  change (testFlags ((reg (stage r k) _).setWidth 8 &&& (reg (stage r k) _).setWidth 8)).Allows (flags t) at hf
  rw [hsame, BitVec.and_self] at hf
  refine ⟨Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl), ?_⟩
  rw [cc, (Fetched.result step o).next o, hsame]; exact testFlags_zf hf

theorem cmp64RRStep (o : Ordinary r) (h : Reached r k root p) (rex modrm : UInt8)
    (hrex : RexWPrefix rex.toBitVec) (hmod : modrmMod modrm = 3)
    (part : Slice p [rex, 0x39, modrm]) :
    Retained r k root (p + 3) ∧
    flags (stage r (k + 1)) =
      cmpSpec (reg (stage r k) (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)))
              (reg (stage r k) (gprNumber 0 (rexR rex.toBitVec) (modrmReg modrm))) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  obtain ⟨_, step, e⟩ := plain h (p + 3)
    (cmp_r64_r64_effect_step p rex modrm hrex hmod)
    (cmp_r64_r64_effect_exact p rex modrm hrex hmod) h.pc part rfl rfl
  refine ⟨Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl), ?_⟩
  rw [(Fetched.result step o).next o]; exact exactFlags e.flags

theorem cmp64Imm32Step (o : Ordinary r) (h : Reached r k root p) (rex modrm : UInt8)
    (imm : BitVec 32) (hrex : RexWPrefix rex.toBitVec) (hmod : modrmMod modrm = 3)
    (hreg : modrmReg modrm = 7) (part : Slice p (rex :: 0x81 :: modrm :: immBytes 32 imm)) :
    Retained r k root (p + 7) ∧
    flags (stage r (k + 1)) =
      cmpSpec (reg (stage r k) (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm))) (imm.signExtend 64) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  obtain ⟨_, step, e⟩ := plain h (p + 7)
    (cmp_r64_imm32_effect_step p rex modrm imm hrex hmod hreg)
    (cmp_r64_imm32_effect_exact p rex modrm imm hrex hmod hreg) h.pc part rfl rfl
  refine ⟨Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl), ?_⟩
  rw [(Fetched.result step o).next o]; exact exactFlags e.flags

theorem cmp32Imm8Step (o : Ordinary r) (h : Reached r k root p) (modrm : UInt8)
    (imm : BitVec 8) (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 7)
    (part : Slice p (0x83 :: modrm :: immBytes 8 imm)) :
    Retained r k root (p + 3) ∧
    flags (stage r (k + 1)) =
      cmpSpec (lo (stage r k) (gprNumber 0 0 (modrmRm modrm))) (imm.signExtend 32) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  obtain ⟨_, step, e⟩ := plain h (p + 3)
    (cmp_r32_imm8_effect_step p modrm imm hmod hreg)
    (cmp_r32_imm8_effect_exact p modrm imm hmod hreg) h.pc part rfl rfl
  refine ⟨Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl), ?_⟩
  rw [(Fetched.result step o).next o]; exact exactFlags e.flags

theorem cmp16Imm8Step (o : Ordinary r) (h : Reached r k root p) (modrm : UInt8)
    (imm : BitVec 8) (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 7)
    (part : Slice p (0x66 :: 0x83 :: modrm :: immBytes 8 imm)) :
    Retained r k root (p + 4) ∧
    flags (stage r (k + 1)) =
      cmpSpec ((reg (stage r k) (gprNumber 0 0 (modrmRm modrm))).setWidth 16) (imm.signExtend 16) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  obtain ⟨_, step, e⟩ := plain h (p + 4)
    (cmp_r16_imm8_effect_step p modrm imm hmod hreg)
    (cmp_r16_imm8_effect_exact p modrm imm hmod hreg) h.pc part rfl rfl
  refine ⟨Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl), ?_⟩
  rw [(Fetched.result step o).next o]; exact exactFlags e.flags

theorem movzwlStep (o : Ordinary r) (h : Reached r k root p) (dst : BitVec 3)
    (am : AddrMode) (hv : am.Valid) (hx : am.rexX = 0) (hb : am.rexB = 0)
    (part : Slice p (0x0F :: 0xB7 :: am.modrm dst :: am.tail))
    (eq : am.addr (stage r k) (p + num (3 + am.tail.length)) = a)
    (rd : Backed (r.state k).cpu.external a 2) :
    Changed r k root (p + num (3 + am.tail.length)) (gprNumber 0 0 dst)
      ((memLoad (r.state k).cpu.external a 16).setWidth 64) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  rw [← eq] at rd ⊢
  have b := rd.busData
  let addr := am.addr (stage r k) (p + num (3 + am.tail.length))
  obtain ⟨t, step, e⟩ := plain h (p + num (3 + am.tail.length))
    (movzx_r32_m16_effect_step_data p dst am hv hx hb)
    (movzx_r32_m16_effect_exact_data p dst am hv hx hb) ⟨h.pc, b.limit, b⟩ part rfl rfl
  have hw : reg t (gprNumber 0 0 dst) = (memLoad (r.state k).cpu.external addr 16).setWidth 64 := by
    have w : reg t (gprNumber 0 0 dst) = ((memLoad (stage r k).external addr 16).setWidth 32).setWidth 64 := e.writes
    rw [w, Backed.load (n := 16) b, stage_ram, BitVec.setWidth_setWidth (by decide)]
  exact Fetched.change step o hw fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg _, .rip]; simp; exact ne) rfl

theorem movzwlRexStep (o : Ordinary r) (h : Reached r k root p) (rex : UInt8)
    (hrex : RexNoWPrefix rex.toBitVec) (dst : BitVec 3)
    (am : AddrMode) (hv : am.Valid) (hx : rexX rex.toBitVec = am.rexX)
    (hb : rexB rex.toBitVec = am.rexB)
    (part : Slice p (rex :: 0x0F :: 0xB7 :: am.modrm dst :: am.tail))
    (eq : am.addr (stage r k) (p + num (4 + am.tail.length)) = a)
    (rd : Backed (r.state k).cpu.external a 2) :
    Changed r k root (p + num (4 + am.tail.length)) (gprNumber 0 (rexR rex.toBitVec) dst)
      ((memLoad (r.state k).cpu.external a 16).setWidth 64) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  rw [← eq] at rd ⊢
  have b := rd.busData
  let addr := am.addr (stage r k) (p + num (4 + am.tail.length))
  obtain ⟨t, step, e⟩ := plain h (p + num (4 + am.tail.length))
    (movzx_r32_m16_rex_effect_step_data p rex hrex dst am hv hx hb)
    (movzx_r32_m16_rex_effect_exact_data p rex hrex dst am hv hx hb) ⟨h.pc, b.limit, b⟩ part rfl rfl
  have hw : reg t (gprNumber 0 (rexR rex.toBitVec) dst) =
      (memLoad (r.state k).cpu.external addr 16).setWidth 64 := by
    have w : reg t (gprNumber 0 (rexR rex.toBitVec) dst) =
        ((memLoad (stage r k).external addr 16).setWidth 32).setWidth 64 := e.writes
    rw [w, Backed.load (n := 16) b, stage_ram, BitVec.setWidth_setWidth (by decide)]
  exact Fetched.change step o hw fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg _, .rip]; simp; exact ne) rfl

theorem movzblStep (o : Ordinary r) (h : Reached r k root p) (dst : BitVec 3)
    (am : AddrMode) (hv : am.Valid) (hx : am.rexX = 0) (hb : am.rexB = 0)
    (part : Slice p (0x0F :: 0xB6 :: am.modrm dst :: am.tail))
    (eq : am.addr (stage r k) (p + num (3 + am.tail.length)) = a)
    (rd : Backed (r.state k).cpu.external a 1) :
    Changed r k root (p + num (3 + am.tail.length)) (gprNumber 0 0 dst)
      ((memLoad (r.state k).cpu.external a 8).setWidth 64) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  rw [← eq] at rd ⊢
  have b := rd.busData
  let addr := am.addr (stage r k) (p + num (3 + am.tail.length))
  obtain ⟨t, step, e⟩ := plain h (p + num (3 + am.tail.length))
    (movzx_r32_m8_effect_step_data p dst am hv hx hb)
    (movzx_r32_m8_effect_exact_data p dst am hv hx hb) ⟨h.pc, b.limit, b⟩ part rfl rfl
  have hw : reg t (gprNumber 0 0 dst) = (memLoad (r.state k).cpu.external addr 8).setWidth 64 := by
    have w : reg t (gprNumber 0 0 dst) = ((memLoad (stage r k).external addr 8).setWidth 32).setWidth 64 := e.writes
    rw [w, Backed.load (n := 8) b, stage_ram, BitVec.setWidth_setWidth (by decide)]
  exact Fetched.change step o hw fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg _, .rip]; simp; exact ne) rfl

theorem movzblRexStep (o : Ordinary r) (h : Reached r k root p) (rex : UInt8)
    (hrex : RexNoWPrefix rex.toBitVec) (dst : BitVec 3)
    (am : AddrMode) (hv : am.Valid) (hx : rexX rex.toBitVec = am.rexX)
    (hb : rexB rex.toBitVec = am.rexB)
    (part : Slice p (rex :: 0x0F :: 0xB6 :: am.modrm dst :: am.tail))
    (eq : am.addr (stage r k) (p + num (4 + am.tail.length)) = a)
    (rd : Backed (r.state k).cpu.external a 1) :
    Changed r k root (p + num (4 + am.tail.length)) (gprNumber 0 (rexR rex.toBitVec) dst)
      ((memLoad (r.state k).cpu.external a 8).setWidth 64) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  rw [← eq] at rd ⊢
  have b := rd.busData
  let addr := am.addr (stage r k) (p + num (4 + am.tail.length))
  obtain ⟨t, step, e⟩ := plain h (p + num (4 + am.tail.length))
    (movzx_r32_m8_rex_effect_step_data p rex hrex dst am hv hx hb)
    (movzx_r32_m8_rex_effect_exact_data p rex hrex dst am hv hx hb) ⟨h.pc, b.limit, b⟩ part rfl rfl
  have hw : reg t (gprNumber 0 (rexR rex.toBitVec) dst) =
      (memLoad (r.state k).cpu.external addr 8).setWidth 64 := by
    have w : reg t (gprNumber 0 (rexR rex.toBitVec) dst) =
        ((memLoad (stage r k).external addr 8).setWidth 32).setWidth 64 := e.writes
    rw [w, Backed.load (n := 8) b, stage_ram, BitVec.setWidth_setWidth (by decide)]
  exact Fetched.change step o hw fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg _, .rip]; simp; exact ne) rfl

theorem add32MemStep (o : Ordinary r) (h : Reached r k root p) (dst : BitVec 3)
    (am : AddrMode) (hv : am.Valid) (hx : am.rexX = 0) (hb : am.rexB = 0)
    (part : Slice p (0x03 :: am.modrm dst :: am.tail))
    (eq : am.addr (stage r k) (p + num (2 + am.tail.length)) = a)
    (rd : Backed (r.state k).cpu.external a 4) :
    Changed r k root (p + num (2 + am.tail.length)) (gprNumber 0 0 dst)
      ((lo (stage r k) (gprNumber 0 0 dst) + memLoad (r.state k).cpu.external a 32).setWidth 64) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  rw [← eq] at rd ⊢
  have b := rd.busData
  let addr := am.addr (stage r k) (p + num (2 + am.tail.length))
  obtain ⟨t, step, e⟩ := plain h (p + num (2 + am.tail.length))
    (add_r32_m32_effect_step_data p dst am hv hx hb)
    (add_r32_m32_effect_exact_data p dst am hv hx hb) ⟨h.pc, b.limit, b⟩ part rfl rfl
  have hw : reg t (gprNumber 0 0 dst) =
      ((lo (stage r k) (gprNumber 0 0 dst) + memLoad (r.state k).cpu.external addr 32).setWidth 64) := by
    have w : reg t (gprNumber 0 0 dst) =
        ((lo (stage r k) (gprNumber 0 0 dst) + memLoad (stage r k).external addr 32).setWidth 64) := e.writes
    rw [w, Backed.load (n := 32) b, stage_ram]
  exact Fetched.change step o hw fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg _, .flags, .rip]; simp; exact ne) rfl

theorem or32MemStep (o : Ordinary r) (h : Reached r k root p) (dst : BitVec 3)
    (am : AddrMode) (hv : am.Valid) (hx : am.rexX = 0) (hb : am.rexB = 0)
    (part : Slice p (0x0B :: am.modrm dst :: am.tail))
    (eq : am.addr (stage r k) (p + num (2 + am.tail.length)) = a)
    (rd : Backed (r.state k).cpu.external a 4) :
    let res := lo (stage r k) (gprNumber 0 0 dst) ||| memLoad (r.state k).cpu.external a 32
    Changed r k root (p + num (2 + am.tail.length)) (gprNumber 0 0 dst) (res.setWidth 64) ∧
    cc (stage r (k + 1)) 4 = decide (res = 0#32) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  rw [← eq] at rd ⊢
  have b := rd.busData
  let addr := am.addr (stage r k) (p + num (2 + am.tail.length))
  obtain ⟨t, step, e⟩ := plain h (p + num (2 + am.tail.length))
    (or_r32_m32_effect_step_data p dst am hv hx hb)
    (or_r32_m32_effect_exact_data p dst am hv hx hb) ⟨h.pc, b.limit, b⟩ part rfl rfl
  have hload : memLoad (stage r k).external addr 32 = memLoad (r.state k).cpu.external addr 32 := by
    rw [Backed.load (n := 32) b, stage_ram]
  have hw : reg t (gprNumber 0 0 dst) =
      ((lo (stage r k) (gprNumber 0 0 dst) ||| memLoad (r.state k).cpu.external addr 32).setWidth 64) := by
    have w : reg t (gprNumber 0 0 dst) =
        ((lo (stage r k) (gprNumber 0 0 dst) ||| memLoad (stage r k).external addr 32).setWidth 64) := e.writes
    rw [w, hload]
  have hf : (orFlags (lo (stage r k) (gprNumber 0 0 dst) ||| memLoad (stage r k).external addr 32)).Allows (flags t) := e.flags
  rw [hload] at hf
  refine ⟨Fetched.change step o hw (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg _, .flags, .rip]; simp; exact ne) rfl), ?_⟩
  rw [cc, (Fetched.result step o).next o]; exact orFlags_zf hf

theorem testMem8Imm8Step (o : Ordinary r) (h : Reached r k root p)
    (am : AddrMode) (hv : am.Valid) (hx : am.rexX = 0) (hb : am.rexB = 0) (imm : UInt8)
    (part : Slice p (0xF6 :: am.modrm 0 :: (am.tail ++ [imm])))
    (eq : am.addr (stage r k) (p + num (3 + am.tail.length)) = a)
    (rd : Backed (r.state k).cpu.external a 1) :
    Retained r k root (p + num (3 + am.tail.length)) ∧
    cc (stage r (k + 1)) 4 = decide ((memLoad (r.state k).cpu.external a 8 &&& imm.toBitVec) = 0#8) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  rw [← eq] at rd ⊢
  have b := rd.busData
  let addr := am.addr (stage r k) (p + num (3 + am.tail.length))
  obtain ⟨t, step, e⟩ := plain h (p + num (3 + am.tail.length))
    (test_m8_imm8_effect_step_data p am hv hx hb imm)
    (test_m8_imm8_effect_exact_data p am hv hx hb imm) ⟨h.pc, b.limit, b⟩ part rfl rfl
  have hf : (testFlags (memLoad (stage r k).external addr 8 &&& imm.toBitVec)).Allows (flags t) := e.flags
  have hload : memLoad (stage r k).external addr 8 = memLoad (r.state k).cpu.external addr 8 := by
    rw [Backed.load (n := 8) b, stage_ram]
  rw [hload] at hf
  refine ⟨Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl), ?_⟩
  rw [cc, (Fetched.result step o).next o]; exact testFlags_zf hf

theorem testMem8Imm8RexStep (o : Ordinary r) (h : Reached r k root p) (rex : UInt8)
    (hrex : RexPrefix rex.toBitVec) (am : AddrMode) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) (imm : UInt8)
    (part : Slice p (rex :: 0xF6 :: am.modrm 0 :: (am.tail ++ [imm])))
    (eq : am.addr (stage r k) (p + num (4 + am.tail.length)) = a)
    (rd : Backed (r.state k).cpu.external a 1) :
    Retained r k root (p + num (4 + am.tail.length)) ∧
    cc (stage r (k + 1)) 4 = decide ((memLoad (r.state k).cpu.external a 8 &&& imm.toBitVec) = 0#8) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  rw [← eq] at rd ⊢
  have b := rd.busData
  let addr := am.addr (stage r k) (p + num (4 + am.tail.length))
  obtain ⟨t, step, e⟩ := plain h (p + num (4 + am.tail.length))
    (test_m8_imm8_rex_effect_step_data p rex hrex am hv hx hb imm)
    (test_m8_imm8_rex_effect_exact_data p rex hrex am hv hx hb imm) ⟨h.pc, b.limit, b⟩ part rfl rfl
  have hf : (testFlags (memLoad (stage r k).external addr 8 &&& imm.toBitVec)).Allows (flags t) := e.flags
  have hload : memLoad (stage r k).external addr 8 = memLoad (r.state k).cpu.external addr 8 := by
    rw [Backed.load (n := 8) b, stage_ram]
  rw [hload] at hf
  refine ⟨Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl), ?_⟩
  rw [cc, (Fetched.result step o).next o]; exact testFlags_zf hf

theorem cmpMem32LowStep (o : Ordinary r) (h : Reached r k root p)
    (am : AddrMode) (hv : am.Valid) (hx : am.rexX = 0) (hb : am.rexB = 0) (imm : BitVec 8)
    (part : Slice p (0x83 :: am.modrm 7 :: (am.tail ++ immBytes 8 imm)))
    (eq : am.addr (stage r k) (p + num (3 + am.tail.length)) = a)
    (rd : Backed (r.state k).cpu.external a 4) :
    Retained r k root (p + num (3 + am.tail.length)) ∧
    flags (stage r (k + 1)) =
      cmpSpec (memLoad (r.state k).cpu.external a 32) (imm.signExtend 32) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  rw [← eq] at rd ⊢
  have b := rd.busData
  let addr := am.addr (stage r k) (p + num (3 + am.tail.length))
  obtain ⟨t, step, e⟩ := plain h (p + num (3 + am.tail.length))
    (cmp_m32_imm8_effect_step_data p am hv hx hb imm)
    (cmp_m32_imm8_effect_exact_data p am hv hx hb imm) ⟨h.pc, b.limit, b⟩ part rfl rfl
  refine ⟨Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl), ?_⟩
  rw [(Fetched.result step o).next o]
  have z : flags t = cmpSpec (memLoad (stage r k).external addr 32) (imm.signExtend 32) := exactFlags e.flags
  change flags t = _
  rw [z, Backed.load (n := 32) b, stage_ram]

theorem cmpMem16LowStep (o : Ordinary r) (h : Reached r k root p)
    (am : AddrMode) (hv : am.Valid) (hx : am.rexX = 0) (hb : am.rexB = 0) (imm : BitVec 8)
    (part : Slice p (0x66 :: 0x83 :: am.modrm 7 :: (am.tail ++ immBytes 8 imm)))
    (eq : am.addr (stage r k) (p + num (4 + am.tail.length)) = a)
    (rd : Backed (r.state k).cpu.external a 2) :
    Retained r k root (p + num (4 + am.tail.length)) ∧
    flags (stage r (k + 1)) =
      cmpSpec (memLoad (r.state k).cpu.external a 16) (imm.signExtend 16) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  rw [← eq] at rd ⊢
  have b := rd.busData
  let addr := am.addr (stage r k) (p + num (4 + am.tail.length))
  obtain ⟨t, step, e⟩ := plain h (p + num (4 + am.tail.length))
    (cmp_m16_imm8_effect_step_data p am hv hx hb imm)
    (cmp_m16_imm8_effect_exact_data p am hv hx hb imm) ⟨h.pc, b.limit, b⟩ part rfl rfl
  refine ⟨Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl), ?_⟩
  rw [(Fetched.result step o).next o]
  have z : flags t = cmpSpec (memLoad (stage r k).external addr 16) (imm.signExtend 16) := exactFlags e.flags
  change flags t = _
  rw [z, Backed.load (n := 16) b, stage_ram]

theorem store32LowStep (o : Ordinary r) (h : Reached r k root p) (src : BitVec 3)
    (am : AddrMode) (hv : am.Valid) (hx : am.rexX = 0) (hb : am.rexB = 0)
    (part : Slice p (0x89 :: am.modrm src :: am.tail))
    (eq : am.addr (stage r k) (p + num (2 + am.tail.length)) = a)
    (wr : Writable (r.state k).cpu.external a 4)
    (hi : a.toNat + 4 ≤ 0x1200000)
    (mask : ∀ j < 4, P (a + BitVec.ofNat 64 j)) :
    Reached r (k + 1) root (p + num (2 + am.tail.length)) ∧
    (∀ j, reg (stage r (k + 1)) j = reg (stage r k) j) ∧
    flags (stage r (k + 1)) = flags (stage r k) ∧
    Flow r k (k + 1) P ∧
    (∀ x : Word, x.toNat < 0x1600000 →
      (r.state (k + 1)).cpu.external[x]? =
        (memStore (r.state k).cpu.external a (lo (stage r k) (gprNumber 0 0 src)))[x]?) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  rw [← eq] at wr hi mask ⊢
  have wr' : Writable (stage r k).external.ram (am.addr (stage r k) (p + num (2 + am.tail.length))) 4 := by
    rw [stage_ram]; exact wr
  obtain ⟨hreach, hregs, hflow, hafter, t, hfl, e⟩ := storeWithEffect o h (p + num (2 + am.tail.length))
    (lo (stage r k) (gprNumber 0 0 src)) wr
    (mov_m32_r32_low_effect_step_data p src am hv hx hb)
    (mov_m32_r32_low_effect_exact_data p src am hv hx hb)
    ⟨h.pc, wr'.valid root⟩ part (Lift.applyWrites_mem_external _ _ _) rfl
    (fun j => by simp [movM32R32LowEffect]) hi mask
  exact ⟨hreach, hregs, hfl.trans (e.agrees.agree .flags (by simp [movM32R32LowEffect]) rfl), hflow, hafter⟩

theorem store64Imm32Step (o : Ordinary r) (h : Reached r k root p) (rex : UInt8)
    (hrex : RexWPrefix rex.toBitVec) (am : AddrMode) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) (imm : BitVec 32)
    (part : Slice p (rex :: 0xC7 :: am.modrm 0 :: (am.tail ++ immBytes 32 imm)))
    (eq : am.addr (stage r k) (p + num (7 + am.tail.length)) = a)
    (wr : Writable (r.state k).cpu.external a 8)
    (hi : a.toNat + 8 ≤ 0x1200000)
    (mask : ∀ j < 8, P (a + BitVec.ofNat 64 j)) :
    Reached r (k + 1) root (p + num (7 + am.tail.length)) ∧
    (∀ j, reg (stage r (k + 1)) j = reg (stage r k) j) ∧
    Flow r k (k + 1) P ∧
    (∀ x : Word, x.toNat < 0x1600000 →
      (r.state (k + 1)).cpu.external[x]? = (memStore (r.state k).cpu.external a (imm.signExtend 64))[x]?) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  rw [← eq] at wr hi mask ⊢
  have wr' : Writable (stage r k).external.ram (am.addr (stage r k) (p + num (7 + am.tail.length))) 8 := by
    rw [stage_ram]; exact wr
  obtain ⟨hreach, hregs, hflow, hafter, _⟩ := storeWithEffect o h (p + num (7 + am.tail.length))
    (imm.signExtend 64) wr
    (mov_m64_imm32_effect_step_data p rex hrex am hv hx hb imm)
    (mov_m64_imm32_effect_exact_data p rex hrex am hv hx hb imm)
    ⟨h.pc, wr'.valid root⟩ part (Lift.applyWrites_mem_external _ _ _) rfl
    (fun j => by simp [movM64Imm32Effect]) hi mask
  exact ⟨hreach, hregs, hflow, hafter⟩

theorem store16ImmStep (o : Ordinary r) (h : Reached r k root p)
    (am : AddrMode) (hv : am.Valid) (hx : am.rexX = 0) (hb : am.rexB = 0) (imm : BitVec 16)
    (part : Slice p (0x66 :: 0xC7 :: am.modrm 0 :: (am.tail ++ immBytes 16 imm)))
    (eq : am.addr (stage r k) (p + num (5 + am.tail.length)) = a)
    (wr : Writable (r.state k).cpu.external a 2)
    (hi : a.toNat + 2 ≤ 0x1200000)
    (mask : ∀ j < 2, P (a + BitVec.ofNat 64 j)) :
    Reached r (k + 1) root (p + num (5 + am.tail.length)) ∧
    (∀ j, reg (stage r (k + 1)) j = reg (stage r k) j) ∧
    Flow r k (k + 1) P ∧
    (∀ x : Word, x.toNat < 0x1600000 →
      (r.state (k + 1)).cpu.external[x]? = (memStore (r.state k).cpu.external a imm)[x]?) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  rw [← eq] at wr hi mask ⊢
  have wr' : Writable (stage r k).external.ram (am.addr (stage r k) (p + num (5 + am.tail.length))) 2 := by
    rw [stage_ram]; exact wr
  obtain ⟨hreach, hregs, hflow, hafter, _⟩ := storeWithEffect o h (p + num (5 + am.tail.length))
    imm wr
    (mov_m16_imm16_effect_step_data p am hv hx hb imm)
    (mov_m16_imm16_effect_exact_data p am hv hx hb imm)
    ⟨h.pc, wr'.valid root⟩ part (Lift.applyWrites_mem_external _ _ _) rfl
    (fun j => by simp [movM16Imm16Effect]) hi mask
  exact ⟨hreach, hregs, hflow, hafter⟩

theorem store16ImmRexStep (o : Ordinary r) (h : Reached r k root p) (rex : UInt8)
    (hrex : RexNoWPrefix rex.toBitVec) (am : AddrMode) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) (imm : BitVec 16)
    (part : Slice p (0x66 :: rex :: 0xC7 :: am.modrm 0 :: (am.tail ++ immBytes 16 imm)))
    (eq : am.addr (stage r k) (p + num (6 + am.tail.length)) = a)
    (wr : Writable (r.state k).cpu.external a 2)
    (hi : a.toNat + 2 ≤ 0x1200000)
    (mask : ∀ j < 2, P (a + BitVec.ofNat 64 j)) :
    Reached r (k + 1) root (p + num (6 + am.tail.length)) ∧
    (∀ j, reg (stage r (k + 1)) j = reg (stage r k) j) ∧
    Flow r k (k + 1) P ∧
    (∀ x : Word, x.toNat < 0x1600000 →
      (r.state (k + 1)).cpu.external[x]? = (memStore (r.state k).cpu.external a imm)[x]?) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  rw [← eq] at wr hi mask ⊢
  have wr' : Writable (stage r k).external.ram (am.addr (stage r k) (p + num (6 + am.tail.length))) 2 := by
    rw [stage_ram]; exact wr
  obtain ⟨hreach, hregs, hflow, hafter, _⟩ := storeWithEffect o h (p + num (6 + am.tail.length))
    imm wr
    (mov_m16_imm16_rex_effect_step_data p rex hrex am hv hx hb imm)
    (mov_m16_imm16_rex_effect_exact_data p rex hrex am hv hx hb imm)
    ⟨h.pc, wr'.valid root⟩ part (Lift.applyWrites_mem_external _ _ _) rfl
    (fun j => by simp [movM16Imm16RexEffect]) hi mask
  exact ⟨hreach, hregs, hflow, hafter⟩

theorem store8ImmStep (o : Ordinary r) (h : Reached r k root p)
    (am : AddrMode) (hv : am.Valid) (hx : am.rexX = 0) (hb : am.rexB = 0) (imm : BitVec 8)
    (part : Slice p (0xC6 :: am.modrm 0 :: (am.tail ++ immBytes 8 imm)))
    (eq : am.addr (stage r k) (p + num (3 + am.tail.length)) = a)
    (wr : Writable (r.state k).cpu.external a 1)
    (hi : a.toNat + 1 ≤ 0x1200000)
    (mask : ∀ j < 1, P (a + BitVec.ofNat 64 j)) :
    Reached r (k + 1) root (p + num (3 + am.tail.length)) ∧
    (∀ j, reg (stage r (k + 1)) j = reg (stage r k) j) ∧
    Flow r k (k + 1) P ∧
    (∀ x : Word, x.toNat < 0x1600000 →
      (r.state (k + 1)).cpu.external[x]? = (memStore (r.state k).cpu.external a imm)[x]?) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  rw [← eq] at wr hi mask ⊢
  have wr' : Writable (stage r k).external.ram (am.addr (stage r k) (p + num (3 + am.tail.length))) 1 := by
    rw [stage_ram]; exact wr
  obtain ⟨hreach, hregs, hflow, hafter, _⟩ := storeWithEffect o h (p + num (3 + am.tail.length))
    imm wr
    (mov_m8_imm8_effect_step_data p am hv hx hb imm)
    (mov_m8_imm8_effect_exact_data p am hv hx hb imm)
    ⟨h.pc, wr'.valid root⟩ part (Lift.applyWrites_mem_external _ _ _) rfl
    (fun j => by simp [movM8Imm8Effect]) hi mask
  exact ⟨hreach, hregs, hflow, hafter⟩

theorem store8ImmRexStep (o : Ordinary r) (h : Reached r k root p) (rex : UInt8)
    (hrex : RexPrefix rex.toBitVec) (am : AddrMode) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) (imm : BitVec 8)
    (part : Slice p (rex :: 0xC6 :: am.modrm 0 :: (am.tail ++ immBytes 8 imm)))
    (eq : am.addr (stage r k) (p + num (4 + am.tail.length)) = a)
    (wr : Writable (r.state k).cpu.external a 1)
    (hi : a.toNat + 1 ≤ 0x1200000)
    (mask : ∀ j < 1, P (a + BitVec.ofNat 64 j)) :
    Reached r (k + 1) root (p + num (4 + am.tail.length)) ∧
    (∀ j, reg (stage r (k + 1)) j = reg (stage r k) j) ∧
    Flow r k (k + 1) P ∧
    (∀ x : Word, x.toNat < 0x1600000 →
      (r.state (k + 1)).cpu.external[x]? = (memStore (r.state k).cpu.external a imm)[x]?) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  rw [← eq] at wr hi mask ⊢
  have wr' : Writable (stage r k).external.ram (am.addr (stage r k) (p + num (4 + am.tail.length))) 1 := by
    rw [stage_ram]; exact wr
  obtain ⟨hreach, hregs, hflow, hafter, _⟩ := storeWithEffect o h (p + num (4 + am.tail.length))
    imm wr
    (mov_m8_imm8_rex_effect_step_data p rex hrex am hv hx hb imm)
    (mov_m8_imm8_rex_effect_exact_data p rex hrex am hv hx hb imm)
    ⟨h.pc, wr'.valid root⟩ part (Lift.applyWrites_mem_external _ _ _) rfl
    (fun j => by simp [movM8Imm8RexEffect]) hi mask
  exact ⟨hreach, hregs, hflow, hafter⟩

theorem store16Step (o : Ordinary r) (h : Reached r k root p) (src : BitVec 3)
    (am : AddrMode) (hv : am.Valid) (hx : am.rexX = 0) (hb : am.rexB = 0)
    (part : Slice p (0x66 :: 0x89 :: am.modrm src :: am.tail))
    (eq : am.addr (stage r k) (p + num (3 + am.tail.length)) = a)
    (wr : Writable (r.state k).cpu.external a 2)
    (hi : a.toNat + 2 ≤ 0x1200000)
    (mask : ∀ j < 2, P (a + BitVec.ofNat 64 j)) :
    Reached r (k + 1) root (p + num (3 + am.tail.length)) ∧
    (∀ j, reg (stage r (k + 1)) j = reg (stage r k) j) ∧
    Flow r k (k + 1) P ∧
    (∀ x : Word, x.toNat < 0x1600000 →
      (r.state (k + 1)).cpu.external[x]? =
        (memStore (r.state k).cpu.external a ((reg (stage r k) (gprNumber 0 0 src)).setWidth 16))[x]?) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  rw [← eq] at wr hi mask ⊢
  have wr' : Writable (stage r k).external.ram (am.addr (stage r k) (p + num (3 + am.tail.length))) 2 := by
    rw [stage_ram]; exact wr
  obtain ⟨hreach, hregs, hflow, hafter, _⟩ := storeWithEffect o h (p + num (3 + am.tail.length))
    ((reg (stage r k) (gprNumber 0 0 src)).setWidth 16) wr
    (mov_m16_r16_effect_step_data p src am hv hx hb)
    (mov_m16_r16_effect_exact_data p src am hv hx hb)
    ⟨h.pc, wr'.valid root⟩ part (Lift.applyWrites_mem_external _ _ _) rfl
    (fun j => by simp [movM16R16Effect]) hi mask
  exact ⟨hreach, hregs, hflow, hafter⟩

theorem store16RexStep (o : Ordinary r) (h : Reached r k root p) (rex : UInt8)
    (hrex : RexNoWPrefix rex.toBitVec) (src : BitVec 3)
    (am : AddrMode) (hv : am.Valid) (hx : rexX rex.toBitVec = am.rexX)
    (hb : rexB rex.toBitVec = am.rexB)
    (part : Slice p (0x66 :: rex :: 0x89 :: am.modrm src :: am.tail))
    (eq : am.addr (stage r k) (p + num (4 + am.tail.length)) = a)
    (wr : Writable (r.state k).cpu.external a 2)
    (hi : a.toNat + 2 ≤ 0x1200000)
    (mask : ∀ j < 2, P (a + BitVec.ofNat 64 j)) :
    Reached r (k + 1) root (p + num (4 + am.tail.length)) ∧
    (∀ j, reg (stage r (k + 1)) j = reg (stage r k) j) ∧
    Flow r k (k + 1) P ∧
    (∀ x : Word, x.toNat < 0x1600000 →
      (r.state (k + 1)).cpu.external[x]? =
        (memStore (r.state k).cpu.external a
          ((reg (stage r k) (gprNumber 0 (rexR rex.toBitVec) src)).setWidth 16))[x]?) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  rw [← eq] at wr hi mask ⊢
  have wr' : Writable (stage r k).external.ram (am.addr (stage r k) (p + num (4 + am.tail.length))) 2 := by
    rw [stage_ram]; exact wr
  obtain ⟨hreach, hregs, hflow, hafter, _⟩ := storeWithEffect o h (p + num (4 + am.tail.length))
    ((reg (stage r k) (gprNumber 0 (rexR rex.toBitVec) src)).setWidth 16) wr
    (mov_m16_r16_rex_effect_step_data p rex hrex src am hv hx hb)
    (mov_m16_r16_rex_effect_exact_data p rex hrex src am hv hx hb)
    ⟨h.pc, wr'.valid root⟩ part (Lift.applyWrites_mem_external _ _ _) rfl
    (fun j => by simp [movM16R16Effect]) hi mask
  exact ⟨hreach, hregs, hflow, hafter⟩

theorem store8Step (o : Ordinary r) (h : Reached r k root p) (src : BitVec 3)
    (hsrc : src.toNat < 4) (am : AddrMode) (hv : am.Valid) (hx : am.rexX = 0) (hb : am.rexB = 0)
    (part : Slice p (0x88 :: am.modrm src :: am.tail))
    (eq : am.addr (stage r k) (p + num (2 + am.tail.length)) = a)
    (wr : Writable (r.state k).cpu.external a 1)
    (hi : a.toNat + 1 ≤ 0x1200000)
    (mask : ∀ j < 1, P (a + BitVec.ofNat 64 j)) :
    Reached r (k + 1) root (p + num (2 + am.tail.length)) ∧
    (∀ j, reg (stage r (k + 1)) j = reg (stage r k) j) ∧
    Flow r k (k + 1) P ∧
    (∀ x : Word, x.toNat < 0x1600000 →
      (r.state (k + 1)).cpu.external[x]? =
        (memStore (r.state k).cpu.external a ((reg (stage r k) (gprNumber 0 0 src)).setWidth 8))[x]?) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  rw [← eq] at wr hi mask ⊢
  have wr' : Writable (stage r k).external.ram (am.addr (stage r k) (p + num (2 + am.tail.length))) 1 := by
    rw [stage_ram]; exact wr
  obtain ⟨hreach, hregs, hflow, hafter, _⟩ := storeWithEffect o h (p + num (2 + am.tail.length))
    ((reg (stage r k) (gprNumber 0 0 src)).setWidth 8) wr
    (mov_m8_r8_effect_step_data p src hsrc am hv hx hb)
    (mov_m8_r8_effect_exact_data p src hsrc am hv hx hb)
    ⟨h.pc, wr'.valid root⟩ part (Lift.applyWrites_mem_external _ _ _) rfl
    (fun j => by simp [movM8R8Effect]) hi mask
  exact ⟨hreach, hregs, hflow, hafter⟩

theorem store8RexStep (o : Ordinary r) (h : Reached r k root p) (rex : UInt8)
    (hrex : RexPrefix rex.toBitVec) (src : BitVec 3)
    (am : AddrMode) (hv : am.Valid) (hx : rexX rex.toBitVec = am.rexX)
    (hb : rexB rex.toBitVec = am.rexB)
    (part : Slice p (rex :: 0x88 :: am.modrm src :: am.tail))
    (eq : am.addr (stage r k) (p + num (3 + am.tail.length)) = a)
    (wr : Writable (r.state k).cpu.external a 1)
    (hi : a.toNat + 1 ≤ 0x1200000)
    (mask : ∀ j < 1, P (a + BitVec.ofNat 64 j)) :
    Reached r (k + 1) root (p + num (3 + am.tail.length)) ∧
    (∀ j, reg (stage r (k + 1)) j = reg (stage r k) j) ∧
    Flow r k (k + 1) P ∧
    (∀ x : Word, x.toNat < 0x1600000 →
      (r.state (k + 1)).cpu.external[x]? =
        (memStore (r.state k).cpu.external a
          ((reg (stage r k) (gprNumber 0 (rexR rex.toBitVec) src)).setWidth 8))[x]?) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  rw [← eq] at wr hi mask ⊢
  have wr' : Writable (stage r k).external.ram (am.addr (stage r k) (p + num (3 + am.tail.length))) 1 := by
    rw [stage_ram]; exact wr
  obtain ⟨hreach, hregs, hflow, hafter, _⟩ := storeWithEffect o h (p + num (3 + am.tail.length))
    ((reg (stage r k) (gprNumber 0 (rexR rex.toBitVec) src)).setWidth 8) wr
    (mov_m8_r8_rex_effect_step_data p rex hrex src am hv hx hb)
    (mov_m8_r8_rex_effect_exact_data p rex hrex src am hv hx hb)
    ⟨h.pc, wr'.valid root⟩ part (Lift.applyWrites_mem_external _ _ _) rfl
    (fun j => by simp [movM8R8Effect]) hi mask
  exact ⟨hreach, hregs, hflow, hafter⟩

theorem incMem32Step (o : Ordinary r) (h : Reached r k root p)
    (am : AddrMode) (hv : am.Valid) (hx : am.rexX = 0) (hb : am.rexB = 0)
    (part : Slice p (0xFF :: am.modrm 0 :: am.tail))
    (eq : am.addr (stage r k) (p + num (2 + am.tail.length)) = a)
    (wr : Writable (r.state k).cpu.external a 4)
    (hi : a.toNat + 4 ≤ 0x1200000)
    (mask : ∀ j < 4, P (a + BitVec.ofNat 64 j)) :
    let val := memLoad (r.state k).cpu.external a 32 + 1
    Reached r (k + 1) root (p + num (2 + am.tail.length)) ∧
    (∀ j, reg (stage r (k + 1)) j = reg (stage r k) j) ∧
    Flow r k (k + 1) P ∧
    (∀ x : Word, x.toNat < 0x1600000 →
      (r.state (k + 1)).cpu.external[x]? = (memStore (r.state k).cpu.external a val)[x]?) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  rw [← eq] at wr hi mask ⊢
  let addr := am.addr (stage r k) (p + num (2 + am.tail.length))
  have wr' : Writable (stage r k).external.ram addr 4 := by rw [stage_ram]; exact wr
  have hload : memLoad (stage r k).external addr 32 = memLoad (r.state k).cpu.external addr 32 := by
    rw [Backed.load (n := 32) wr'.toBacked, stage_ram]
  obtain ⟨hreach, hregs, hflow, hafter, _⟩ := storeWithEffect o h (p + num (2 + am.tail.length))
    (memLoad (r.state k).cpu.external addr 32 + 1) wr
    (inc_m32_effect_step_data p am hv hx hb)
    (inc_m32_effect_exact_data p am hv hx hb)
    ⟨h.pc, wr'.valid root, wr'.toBacked⟩ part
    ((Lift.applyWrites_mem_external (stage r k) addr
      (memLoad (stage r k).external addr 32 + 1)).trans (by rw [hload]))
    rfl (fun j => by rw [incMEffect_components]; simp) hi mask
  exact ⟨hreach, hregs, hflow, hafter⟩

theorem decMem32Step (o : Ordinary r) (h : Reached r k root p)
    (am : AddrMode) (hv : am.Valid) (hx : am.rexX = 0) (hb : am.rexB = 0)
    (part : Slice p (0xFF :: am.modrm 1 :: am.tail))
    (eq : am.addr (stage r k) (p + num (2 + am.tail.length)) = a)
    (wr : Writable (r.state k).cpu.external a 4)
    (hi : a.toNat + 4 ≤ 0x1200000)
    (mask : ∀ j < 4, P (a + BitVec.ofNat 64 j)) :
    let old := memLoad (r.state k).cpu.external a 32
    Reached r (k + 1) root (p + num (2 + am.tail.length)) ∧
    (∀ j, reg (stage r (k + 1)) j = reg (stage r k) j) ∧
    flags (stage r (k + 1)) = (decSpec (flags (stage r k)) old).2 ∧
    Flow r k (k + 1) P ∧
    (∀ x : Word, x.toNat < 0x1600000 →
      (r.state (k + 1)).cpu.external[x]? = (memStore (r.state k).cpu.external a (old - 1))[x]?) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  rw [← eq] at wr hi mask ⊢
  let addr := am.addr (stage r k) (p + num (2 + am.tail.length))
  have wr' : Writable (stage r k).external.ram addr 4 := by rw [stage_ram]; exact wr
  have hload : memLoad (stage r k).external addr 32 = memLoad (r.state k).cpu.external addr 32 := by
    rw [Backed.load (n := 32) wr'.toBacked, stage_ram]
  obtain ⟨hreach, hregs, hflow, hafter, t, hfl, e⟩ := storeWithEffect o h (p + num (2 + am.tail.length))
    (memLoad (r.state k).cpu.external addr 32 - 1) wr
    (dec_m32_effect_step_data p am hv hx hb)
    (dec_m32_effect_exact_data p am hv hx hb)
    ⟨h.pc, wr'.valid root, wr'.toBacked⟩ part
    ((Lift.applyWrites_mem_external (stage r k) addr
      (memLoad (stage r k).external addr 32 - 1)).trans (by rw [hload]))
    rfl (fun j => by rw [decMEffect_components]; simp) hi mask
  have hf : flags (stage r (k + 1)) = (decSpec (flags (stage r k))
      (memLoad (r.state k).cpu.external addr 32)).2 := by
    rw [hfl]
    have z : flags t = (decSpec (flags (stage r k))
        (memLoad (stage r k).external addr 32)).2 := exactFlags e.flags
    rwa [hload] at z
  exact ⟨hreach, hregs, hf, hflow, hafter⟩

end Channel
end JobChannel.HTTPS.Agent.Low
