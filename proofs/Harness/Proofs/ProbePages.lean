import Harness.Proofs.HybridRows
import Harness.Proofs.Window.Software
import X86Proofs.Refine.Lemma.Store
import X86Proofs.Program.ReadWrite.Store

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
variable {s t : Cpu} {root a x : BitVec 64} {m : Uart.Bus} {n : Nat}
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
variable {p q : Word} {r : KernelRun} {bs : List UInt8} {i : Nat}
open Device
variable {k : Nat} {v : BitVec n} {bus : Device.Bus}

open X86Proofs.VM Loop
namespace Transfer
open Startup Startup.Window
variable {u l j pos : Nat} {mem mem' : Ram} {buf : Word}
variable {who : Fin 16} {live : Present}

theorem layouts : ∀ who, Fits c6iMetalLayout who := Startup.Window.large.1

def homeOf (who : Fin 16) := home (layouts who)
def ptBase (who : Fin 16) := c6iMetalLayout.slotPml4 who + 0x3000

theorem num_add (i j : Nat) : num i + num j = num (i+j) := (BitVec.ofNat_add ..).symm

def atPage (a : Home) (pos : Nat) := num ((a.data + page pos) * 4096)
def userAt (a : Home) (buf : Word) := Startup.Window.base a buf.toNat

def pageStart (v : Word) : Word := num (v.toNat / 4096 * 4096)

def pte (a : Home) (j : Nat) := RingThree.word (a.root+3) (j*8)
def value (a : Home) (j : Nat) := RingThree.word (a.data+j) 0x67

theorem wordNat (h : i < 2^64) : (num i).toNat = i := by
  rw [num,BitVec.toNat_ofNat,Nat.mod_eq_of_lt h]

theorem pageStart_nat (v : Word) : (pageStart v).toNat = v.toNat/4096*4096 :=
  wordNat (by omega)

theorem maskNat (u : Nat) (y : Nat) (b : Nat)
    (zero : y % 2^12 = 0) (ones : y / 2^12 = 2^b-1) :
    u &&& y = (u / 2^12 % 2^b) * 2^12 := by
  have hi := Nat.and_div_two_pow (a := u) (b := y) (n := 12)
  have lo := Nat.and_mod_two_pow (a := u) (b := y) (n := 12)
  rw [ones,Nat.and_two_pow_sub_one_eq_mod] at hi
  rw [zero,Nat.and_zero] at lo
  omega

theorem pageMask (v : Word) : v &&& 0xfffffffffffff000 = pageStart v := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and,pageStart_nat,maskNat _ _ 52 (by decide) (by decide)]
  omega

theorem maskedValue (a : Home) (lt : j < pages) :
    value a j &&& 0xffffffffff000 = num ((a.data+j)*4096) := by
  have := a.small
  unfold pages at *
  apply BitVec.eq_of_toNat_eq
  rw [value,RingThree.word,BitVec.toNat_and,BitVec.toNat_ofNat,
    maskNat _ _ 40 (by decide) (by decide),wordNat (by omega)]
  omega

theorem pagePerm (a : Home) (j : Nat) :
    (~~~((value a j).setWidth 32)) &&& 7 = 0 := by
  apply BitVec.eq_of_toNat_eq
  rw [value,RingThree.word,BitVec.toNat_and,BitVec.toNat_not,
    BitVec.toNat_setWidth,BitVec.toNat_ofNat]
  change _ &&& (2^3-1) = 0
  rw [Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem low32 (m : Ram) (x : Word) : memLoad m x 32 = (memLoad m x 64).setWidth 32 := by
  rw [BitVec.setWidth_eq_extractLsb' (by decide),
    Refine.extractLsb'_memLoad m x 0 32 (by decide) (by decide) (by decide)]
  simp

theorem trim32 (x : BitVec 32) : (x.setWidth 64).setWidth 32 = x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth,BitVec.toNat_setWidth]; omega

theorem pagePermByte (a : Home) (j : Nat) {mask : BitVec 8} (hm : mask = 5 ∨ mask = 7) :
    (((~~~((value a j).setWidth 32)).setWidth 64).setWidth 8) &&& mask = 0 := by
  have z : (((~~~((value a j).setWidth 32)).setWidth 64).setWidth 8) &&& 7 = 0 := by
    apply BitVec.eq_of_toNat_eq
    rw [value,RingThree.word,BitVec.toNat_and,BitVec.toNat_setWidth,
      BitVec.toNat_setWidth,BitVec.toNat_not,BitVec.toNat_setWidth,BitVec.toNat_ofNat]
    change _ &&& (2^3-1) = 0
    rw [Nat.and_two_pow_sub_one_eq_mod]
    omega
  have h : 7 &&& mask = mask := by rcases hm with rfl | rfl <;> rfl
  rw [←h,←BitVec.and_assoc,z]
  rcases hm with rfl | rfl <;> rfl

theorem pageIndex (h : IsMapped live pos) :
    (0xffffffff00000000 + num pos) >>> 12 = num (page pos) := by
  obtain ⟨lo,hi,_⟩ := h
  unfold startVA extent at *
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,BitVec.toNat_add,
    wordNat (by omega),page,wordNat (by unfold startVA; omega)]
  change ((0xffffffff00000000 + pos) % 2^64) / 2^12 = (pos-2^32)/4096
  omega

theorem pageBound (h : IsMapped live pos) : page pos < pages := by
  have := h.2.1
  unfold page pages startVA extent at *
  omega

theorem ptAddress (who : Fin 16) (j : Nat) :
    ptBase who + num (j*8) = pte (homeOf who) j := by
  rw [ptBase,←(layouts who).2.2.1]
  change num (_*4096+0) + num 12288 + num (j*8) = num ((_+3)*4096+j*8)
  rw [num_add,num_add]
  apply congrArg num
  change _ = (RingThree.rootFrame c6iMetalLayout who+3)*4096+j*8
  omega

theorem ptLow (who : Fin 16) : ptBase who >>> 32 = 0 :=
  (by decide : ∀ j : Fin 16, ptBase j >>> 32 = 0) who

theorem ptRange (who : Fin 16) :
    0x1a00000 ≤ (homeOf who).root * 4096 ∧
    ((homeOf who).root + 35) * 4096 ≤ 0x21a00000 :=
  (by decide : ∀ i : Fin 16, 0x1a00000 ≤ (homeOf i).root * 4096 ∧
    ((homeOf i).root + 35) * 4096 ≤ 0x21a00000) who

theorem keptTables (h : High mem' mem) (s : Sparse (homeOf who) live mem) :
    Sparse (homeOf who) live mem' := by
  apply s.preserved
  intro x ht
  change (homeOf who).root ≤ x.toNat/4096 ∧ x.toNat/4096 < (homeOf who).root+35 at ht
  have := ptRange who
  exact h x (.inl (by omega))

theorem leafValue (h : IsMapped live pos) (sparse : Sparse (homeOf who) live mem) :
    memLoad mem (pte (homeOf who) (page pos)) 64 = value (homeOf who) (page pos) := by
  change leaf (homeOf who) mem (page pos) = _
  rw [sparse.word_at (pageBound h),show live (page pos) = true from h.2.2]
  rfl

theorem leafRead (h : IsMapped live pos) (sparse : Sparse (homeOf who) live mem) :
    Backed mem (pte (homeOf who) (page pos)) 8 := by
  have size := pageBound h
  have := ptRange who
  obtain ⟨bytes,read,_⟩ := sparse.pt (page pos) size h.2.2
  unfold pages at size
  refine ⟨?_,?_,?_⟩
  · rw [pte,RingThree.word,BitVec.toNat_ofNat]
    omega
  · rw [pte,RingThree.word,BitVec.toNat_ofNat]
    unfold ceiling
    omega
  · intro i lt
    unfold pte
    rw [read i lt]
    rfl

theorem firstFour (rd : Backed mem x 8) : Backed mem x 4 :=
  ⟨rd.lo,Nat.le_trans (by omega) rd.hi,fun i hi => rd.live i (by omega)⟩

theorem Row.preserveLow (s : Row who mem)
    (eq : ∀ x : Word, x.toNat < 0x20d210 → mem'[x]? = mem[x]?) : Row who mem' := by
  have bd1 := (by decide : ∀ j : Fin 16, ((num j.val <<< 3) + 0x20d020).toNat + 8 ≤ 0x20d210) who
  have bd2 := (by decide : ∀ j : Fin 16, ((num j.val <<< 3) + 0x20d120).toNat + 8 ≤ 0x20d210) who
  have readEq : ∀ {a : Word}, a.toNat + 8 ≤ 0x20d210 → memLoad mem' a 64 = memLoad mem a 64 := by
    intro a ha
    apply memLoad_congr
    intro b hb
    simp only [memByte, PhysicalMemory.read]
    rw [eq _ (by rw [Pipes.small_add (by omega)]; omega)]
  exact ⟨(readEq bd1).trans s.slotBase, (readEq bd2).trans s.slotPml4,
    ⟨s.baseRead.lo, s.baseRead.hi, fun b hb => by
      rw [eq _ (by rw [s.baseRead.addr hb]; omega)]; exact s.baseRead.live b hb⟩,
    ⟨s.pml4Read.lo, s.pml4Read.hi, fun b hb => by
      rw [eq _ (by rw [s.pml4Read.addr hb]; omega)]; exact s.pml4Read.live b hb⟩⟩

theorem pteOffset (h : IsMapped live buf.toNat) :
    ((0xffffffff00000000 + buf) >>> 12) <<< 3 = num (page buf.toNat * 8) := by
  have idx := pageIndex h
  rw [show num buf.toNat = buf by simp [num]] at idx
  rw [idx]
  have := pageBound h
  unfold pages at *
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,wordNat (by omega),wordNat (by omega)]
  omega

end Transfer
end JobChannel.HTTPS.Agent.Low
