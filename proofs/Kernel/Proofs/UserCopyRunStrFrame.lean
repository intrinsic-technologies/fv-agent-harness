import Kernel.Proofs.UserCopyRunStrTranslate
import Kernel.Proofs.UserCopyRunBuffers

namespace Kernel.Proofs.Direct.UserCopy.Str
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.PageTable Kernel.Spec.Elf
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

def scratch (s : Addr) := Window (s-16).toNat 72
def outside (s : Addr) (x : View) (n : Nat) (a : Addr) :=
  ¬ scratch s a ∧ ¬ Window x.regs[6].toNat n a

def pa (i : Fin 16) (x : View) (j : Nat) := UserMap.translatePA x.ram i (x.regs[2]+bump j)
def byte (i : Fin 16) (x : View) (j : Nat) := (peek x.ram (pa i x j)).getD 0
def Nonzero (i : Fin 16) (x : View) (j : Nat) := ∀ l, l < j → byte i x l ≠ 0

structure Bounds (i : Fin 16) (s : Addr) (x : View) : Prop where
  data : CallData i s x.ram
  backed : UserRun.SlotBacked x.ram i
  high : s.toNat+64 ≤ 0x123fff8
  dst : x.regs[6].toNat+x.regs[1].toNat ≤ 2^30
  spill : Separate (s-16) 80 x.regs[6] x.regs[1].toNat
  fixed : ∀ a, Window x.regs[6].toNat x.regs[1].toNat a →
    ¬ UserMap.layoutArea a ∧ ¬ SlotInit.pages i a

structure Prefix (i : Fin 16) (s : Addr) (x : View) (j : Nat) (m : Ram) : Prop where
  le : j ≤ x.regs[1].toNat
  frame : Frame (outside s x j) x.ram m
  bytes : ∀ l, l < j → userByteAddress x.ram i (x.regs[2].toNat+l) true (pa i x l) ∧
    peek x.ram (pa i x l) = some (byte i x l) ∧ peek m (x.regs[6]+bump l) = some (byte i x l)

structure State (i : Fin 16) (s ret : Addr) (x : View) (j : Nat) (m : Ram) : Prop extends
    Prefix i s x j m where
  ptr : memLoad m s 64 = x.regs[6]
  words : Words (s+8) ret x m

variable {i : Fin 16} {s ret p : Addr} {x : View} {j : Nat} {m r : Ram}

theorem Bounds.sub (b : Bounds i s x) : (s-16).toNat+16 = s.toNat := by
  have := b.data.lo
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]
  simp; omega

theorem Bounds.stack (b : Bounds i s x) : Inside Workspace s 64 := by
  have := b.high
  have := b.data.lo
  exact ⟨by omega,by omega,fun _ _ _ => by unfold Workspace; omega⟩

theorem Bounds.addr (b : Bounds i s x) (lt : j < x.regs[1].toNat) :
    (x.regs[6]+bump j).toNat = x.regs[6].toNat+j :=
  addr_sum _ _ (by have := b.dst; omega)

theorem Prefix.slot (h : Prefix i s x j m) (b : Bounds i s x) :
    Frame (c6iMetalLayout.slotRange i).contains x.ram m := by
  refine h.frame.mono ?_
  intro a ha
  have := Bulk.slot_high ha
  have := b.high
  have := b.sub
  have := b.dst
  have := h.le
  unfold outside scratch Window
  omega

theorem Prefix.pages (h : Prefix i s x j m) (b : Bounds i s x) :
    Frame (SlotInit.pages i) x.ram m := by
  refine h.frame.mono ?_
  intro a ha
  have := b.high
  have := b.sub
  have := h.le
  refine ⟨?_,fun w => (b.fixed a ⟨w.1,Nat.lt_of_lt_of_le w.2 (Nat.add_le_add_left h.le _)⟩).2 ha⟩
  have := (BootPT.slot_bounds i).1
  unfold SlotInit.pages Window at ha
  unfold scratch Window
  omega

theorem Prefix.data (h : Prefix i s x j m) (b : Bounds i s x) : CallData i s m := by
  refine ⟨b.data.lo,b.data.hi,b.data.layout.frame (h.frame.mono ?_),
    b.data.tree.frame (h.pages b)⟩
  intro a ha
  have := b.data.lo
  have := b.sub
  refine ⟨?_,fun w => (b.fixed a ⟨w.1,Nat.lt_of_lt_of_le w.2 (Nat.add_le_add_left h.le _)⟩).1 ha⟩
  unfold UserMap.layoutArea Window at ha
  unfold scratch Window
  omega

theorem Prefix.address (h : Prefix i s x j m) (b : Bounds i s x)
    (lt : j < x.regs[1].toNat) (ne : pa i x j ≠ 0) :
    userByteAddress x.ram i (x.regs[2].toNat+j) true (pa i x j) := by
  have eq : (x.regs[2]+bump j).toNat = x.regs[2].toNat+j := by
    apply addr_sum
    by_cases zero : j = 0
    · rw [zero,Nat.add_zero]; exact BitVec.isLt _
    have a := (h.bytes 0 (by omega)).1
    have cap := b.dst
    unfold userByteAddress at a
    split at a
    · have hi := a.2.2.1
      unfold USER_VA_BASE userWindowSize at hi
      omega
    · have hi := a.2.1.2
      have bound : hugeBytes i ≤ 32*2^30 := Nat.min_le_left _ _
      unfold hugeVaBase at hi
      omega
    · contradiction
  rw [← eq]
  exact translated_byte b.data.tree ne

theorem Prefix.read (h : Prefix i s x j m) (b : Bounds i s x)
    (lt : j < x.regs[1].toNat) (ne : pa i x j ≠ 0) :
    peek x.ram (pa i x j) = some (byte i x j) ∧
      peek m (pa i x j) = some (byte i x j) ∧ memLoad m (pa i x j) 8 = (byte i x j).toBitVec := by
  have slot := userByteAddress_in_slot (h.address b lt ne)
  have present := b.backed _ slot
  have get : peek x.ram (pa i x j) = some (byte i x j) := by
    unfold byte
    cases e : peek x.ram (pa i x j) with
    | none => rw [e] at present; contradiction
    | some v => rfl
  have read := (h.slot b _ slot).trans get
  refine ⟨get,read,?_⟩
  have val : BusMemory.ValueAt m (pa i x j) (byte i x j).toBitVec := by
    intro l hl
    have eq : l = 0 := by omega
    subst l
    simpa [storedByte] using read
  exact val.ram rfl

theorem State.frameAfter (h : State i s ret x j m) (b : Bounds i s x)
    (next : Prefix i s x (j+1) r)
    (fr : Frame (Window s.toNat 64) m r) : State i s ret x (j+1) r := by
  have stack := b.stack
  have inside : Inside (Window s.toNat 64) s 8 :=
    ⟨by have := stack.1; omega,stack.2.1,fun _ l t => ⟨l,by omega⟩⟩
  refine ⟨next,(fr.load (n := 64) inside).trans h.ptr,h.words.frame (stack.sub 8 56 (by decide)) ?_⟩
  refine fr.mono ?_
  intro a ha
  have eq : (s+8).toNat = s.toNat+8 := addr_sum _ 8 (by have := b.high; omega)
  unfold Window at *
  omega

theorem State.called (h : State i s ret x j m) (b : Bounds i s x)
    (fr : Frame (Bulk.offCall s) m r) : State i s ret x j r := by
  have sub := b.sub
  have stack := b.stack
  have inside : Inside (Bulk.offCall s) s 8 :=
    ⟨by have := stack.1; omega,stack.2.1,fun _ _ _ => by unfold Bulk.offCall Window; omega⟩
  refine ⟨⟨h.le,h.frame.trans (fr.mono ?_),?_⟩,(fr.load (n := 64) inside).trans h.ptr,
    h.words.frame (stack.sub 8 56 (by decide)) (fr.mono ?_)⟩
  · intro a ha
    have := ha.1
    unfold scratch Window at this
    unfold Bulk.offCall Window
    omega
  · intro l hl
    have old := h.bytes l hl
    refine ⟨old.1,old.2.1,(fr _ ?_).trans old.2.2⟩
    have := b.spill
    have lt := Nat.lt_of_lt_of_le hl h.le
    unfold Separate at this
    unfold Bulk.offCall Window
    rw [b.addr lt]
    omega
  · intro a ha
    have eq : (s+8).toNat = s.toNat+8 := addr_sum _ 8 (by have := b.high; omega)
    unfold Window at ha
    unfold Bulk.offCall Window
    omega

end Kernel.Proofs.Direct.UserCopy.Str
