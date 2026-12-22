import Kernel.Proofs.UserCopyRunProbe
import Kernel.Proofs.SlotContents

namespace Kernel.Proofs.Direct.UserCopy.Leaf
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000

def origin (huge : Bool) : Nat := if huge then 0x200000000 else 0x100000000
def limit (huge : Bool) := origin huge + 16384 * stride huge
def base (huge : Bool) (i : Fin 16) := SlotMap.table i (if huge then 35 else 3)
def address (huge : Bool) (i : Fin 16) (va : Addr) := base huge i + offset huge va

structure Bounds (huge : Bool) (va stop : Addr) : Prop where
  lo : origin huge ≤ va.toNat
  aligned : va.toNat % stride huge = 0
  before : va.toNat < stop.toNat
  hi : stop.toNat ≤ limit huge

variable {huge wr : Bool} {va stop : Addr} {i : Fin 16}

theorem Bounds.relative (h : Bounds huge va stop) :
    (va + delta huge).toNat = va.toNat - origin huge := by
  have d : delta huge = -bump (origin huge) := by cases huge <;> decide
  have o : (bump (origin huge)).toNat = origin huge := addr_nat (by cases huge <;> decide)
  have lo : bump (origin huge) ≤ va := BitVec.le_def.mpr (by rw [o]; exact h.lo)
  rw [d,← BitVec.sub_eq_add_neg,BitVec.toNat_sub_of_le lo,o]

theorem Bounds.off (h : Bounds huge va stop) :
    (offset huge va).toNat = 8 * ((va.toNat - origin huge) / stride huge) := by
  unfold offset
  rw [BitVec.toNat_ushiftRight,h.relative,Nat.shiftRight_eq_div_pow]
  have div : stride huge ∣ va.toNat - origin huge :=
    Nat.dvd_sub (Nat.dvd_of_mod_eq_zero h.aligned) (by cases huge <;> decide)
  obtain ⟨k,hk⟩ := div
  rw [hk]
  have pos : 0 < stride huge := by cases huge <;> decide
  have eq : stride huge = 2^(if huge then 18 else 9 : Nat) * 8 := by cases huge <;> decide
  have units : 0 < 2^(if huge then 18 else 9 : Nat) := by cases huge <;> decide
  rw [Nat.mul_div_cancel_left _ pos,eq,Nat.mul_assoc,Nat.mul_div_cancel_left _ units]

theorem Bounds.smallOff (h : Bounds huge va stop) : (offset huge va).toNat < 0x20000 := by
  rw [h.off]
  obtain ⟨lo,_,lt,hi⟩ := h
  cases huge <;> simp [origin,stride,limit] at * <;> omega

theorem Bounds.location (h : Bounds huge va stop) (i : Fin 16) :
    (address huge i va).toNat = (c6iMetalLayout.slotPml4 i).toNat +
      (if huge then 0x23000 else 0x3000) + 8 * ((va.toNat - origin huge) / stride huge) := by
  have off := h.smallOff
  have loc := SlotMap.table_geometry i (p := if huge then 35 else 3) (by split <;> decide)
  unfold address base
  rw [BitVec.toNat_add,Nat.mod_eq_of_lt (by omega),h.off,loc.1]
  split <;> rfl

theorem Bounds.safe (h : Bounds huge va stop) (i : Fin 16) :
    Inside Inputs (address huge i va) 4 := by
  have l := (BootPT.slot_bounds i).1
  have hi := SlotMap.table_geometry i (p := 66) (by decide)
  have loc := h.location i
  rw [← h.off] at loc
  have off := h.smallOff
  have multiple : (offset huge va).toNat % 8 = 0 := by rw [h.off]; omega
  split at loc <;>
    exact ⟨by omega,by omega,fun p a b => .inl (by unfold Workspace; omega)⟩

def next (huge : Bool) (va : Addr) := va + bump (stride huge)

theorem Bounds.inc (h : Bounds huge va stop) :
    (next huge va).toNat = va.toNat + stride huge := by
  have low : limit huge + stride huge ≤ 2^64 := by cases huge <;> decide
  exact addr_sum _ _ (by have := h.hi; have := h.before; omega)

theorem Bounds.succ (h : Bounds huge va stop) (lt : (next huge va).toNat < stop.toNat) :
    Bounds huge (next huge va) stop := by
  refine ⟨?_,?_,lt,h.hi⟩
  · rw [h.inc]; exact Nat.le_trans h.lo (Nat.le_add_right _ _)
  · rw [h.inc, Nat.add_mod_right, h.aligned]

def Permitted (huge wr : Bool) (m : Ram) (i : Fin 16) (va stop : Addr) : Prop :=
  ∀ p : Addr, va.toNat ≤ p.toNat → p.toNat < stop.toNat → p.toNat % stride huge = 0 →
    denied huge wr m (address huge i p) = false

theorem Bounds.split {m : Ram} (h : Bounds huge va stop) :
    Permitted huge wr m i va stop ↔
      denied huge wr m (address huge i va) = false ∧ Permitted huge wr m i (next huge va) stop := by
  have inc := h.inc
  constructor
  · exact fun f => ⟨f _ (by omega) h.before h.aligned,fun p a => f p (by omega)⟩
  rintro ⟨first,rest⟩ p a b c
  by_cases eq : p = va
  · exact eq.symm ▸ first
  apply rest p _ b c
  have ne : p.toNat ≠ va.toNat := fun e => eq (BitVec.eq_of_toNat_eq e)
  have d := h.aligned
  cases huge <;> simp only [stride,Bool.false_eq_true,ite_false,ite_true] at * <;> omega

end Kernel.Proofs.Direct.UserCopy.Leaf
