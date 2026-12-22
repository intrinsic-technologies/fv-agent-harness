import X86Proofs.Instructions.Cmp.Operation
import X86Proofs.Instructions.Sbb.Operation

namespace Kernel.Proofs.Direct.Borrow
open X86Proofs
set_option autoImplicit false
set_option maxHeartbeats 400000

theorem boot_result (cf : Bool) :
    (sbbSpec cf (3 : BitVec 32) 0).1 = if cf then 2 else 3 := by
  cases cf <;> rfl

theorem boot_tail (tail : BitVec 16) :
    (sbbSpec (cmpSpec tail 1).CF (3 : BitVec 32) 0).1 = if tail = 0 then 2 else 3 := by
  rw [boot_result]
  change (if decide (tail.toNat < 1) then (2 : BitVec 32) else 3) = _
  by_cases h : tail = 0
  · subst tail; rfl
  have hn : ¬ tail.toNat < 1 := by
    intro small
    apply h
    apply BitVec.eq_of_toNat_eq
    change tail.toNat = 0
    omega
  rw [ite_eq_right h, decide_eq_false hn]
  rfl

theorem self_mask (cf : Bool) (x : BitVec 32) :
    (sbbSpec cf x x).1 = if cf then 0xffffffff else 0 := by
  change x - (x + BitVec.ofNat 32 cf.toNat) = _
  rw [← BitVec.sub_sub, show x - x = 0 by simp]
  cases cf <;> rfl

theorem poll_count (cf : Bool) (n : BitVec 64) :
    (sbbSpec cf n ((0xff : BitVec 8).signExtend 64)).1 = if cf then n else n + 1 := by
  cases cf
  · change n - 0xffffffffffffffff = n + 1
    rw [BitVec.sub_eq_add_neg]
    rfl
  · change n - 0 = n
    simp

end Kernel.Proofs.Direct.Borrow
