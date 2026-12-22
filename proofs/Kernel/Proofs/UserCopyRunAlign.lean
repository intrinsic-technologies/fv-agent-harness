import Kernel.Proofs.UserCopyRunTables
import Kernel.Proofs.UserCopyRunScan
import Kernel.Proofs.UserAllocRunMasks
import X86Proofs.Refine.Lemma.Masks

namespace Kernel.Proofs.Direct.UserCopy.Leaf
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open X86Proofs.Refine.Masks
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000

theorem ip207d57 : Site 0x207d57 (UserAlloc.and64Imm32 0x48 0xe6 0xfffff000) :=
  ⟨UserAlloc.and64Imm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip207e34 : Site 0x207e34 (UserAlloc.and64Imm32 0x48 0xe6 0xffe00000) :=
  ⟨UserAlloc.and64Imm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

def page (huge : Bool) (a : Addr) : Addr :=
  a &&& (if huge then 0xffffffffffe00000 else 0xfffffffffffff000)

theorem page_nat (huge : Bool) (a : Addr) :
    (page huge a).toNat = stride huge * (a.toNat / stride huge) := by
  rw [page,BitVec.toNat_and]
  have := a.isLt
  cases huge
  · change a.toNat &&& (2^64 - 2^12) = 4096 * (a.toNat / 4096)
    rw [and_two_pow_sub_two_pow _ 64 12 (by decide)]
    omega
  · change a.toNat &&& (2^64 - 2^21) = 0x200000 * (a.toNat / 0x200000)
    rw [and_two_pow_sub_two_pow _ 64 21 (by decide)]
    omega

variable {huge : Bool} {i : Fin 16} {s va stop : Addr} {x y z : View}

theorem page_bounds (lo : origin huge ≤ va.toNat) (lt : va.toNat < stop.toNat)
    (hi : stop.toNat ≤ limit huge) : Bounds huge (page huge va) stop := by
  refine ⟨?_,?_,?_,hi⟩
  · rw [page_nat]
    cases huge <;> simp only [origin,stride,Bool.false_eq_true,ite_false,ite_true] at lo ⊢ <;> omega
  · rw [page_nat,Nat.mul_mod_right]
  · rw [page_nat]
    exact Nat.lt_of_le_of_lt (Nat.mul_div_le _ _) lt

structure Aligned (huge : Bool) (i : Fin 16) (s : Addr) (x y : View) : Prop extends Fixed s x y where
  pc : y.pc = if huge then 0x207e40 else 0x207d67
  va : y.regs[6] = page huge x.regs[6]
  endVA : y.regs[2] = x.regs[2]
  addr : y.regs[7] = base huge i
  ax : y.regs[0] = if huge then fault else 0
  zero : huge = true → y.regs[8] = 0
  cl : y.regs[1].setWidth 8 = if mode x then 1 else 0

theorem align (pc : y.pc = alignPC huge) (a : Table huge i s x y)
    (cl : y.regs[1].setWidth 8 = if mode x then 1 else 0)
    (b : Bounds huge (page huge x.regs[6]) x.regs[2]) : Cert 3 y (Aligned huge i s x) := by
  have above (u v : Addr) : condHolds 3#4 (cmpSpec u v) = decide (v.toNat ≤ u.toNat) :=
    PrepParams.cmp_jae _ _
  have lt := Nat.not_le.mpr b.before
  apply Cert.atPc pc
  cases huge
  case' false =>
    reg_step ip207d57 with [UserAlloc.and64Imm32,UserAlloc.and_value,a.va]
    leaf_test_small [a.endVA]
  case' true =>
    reg_step ip207e34 with [UserAlloc.and64Imm32,UserAlloc.and_value,a.va]
    leaf_test_large [a.endVA]
  all_goals
    apply Cert.done
    refine ⟨⟨?_,a.mem,?_⟩,?_,?_,?_,?_,?_,?_,?_⟩
    · simp [a.sp]
    · intro j hj free
      have eq := a.regs j hj free
      simp at free
      simp (disch := omega) [eq]
    · simp [page] at lt
      simp [above,lt]
    · simp [page]
    · simp [a.endVA]
    · simp [a.addr]
    · simpa [fault] using a.ax
    · intro h; simpa using a.zero h
    · simpa using cl

def maskCost (huge : Bool) := if huge then 4 else 5

theorem Aligned.cursor (a : Aligned huge i s x y) :
    Cert (maskCost huge) y (Cursor huge (mode x) i s (page huge x.regs[6]) x.regs[2] x) := by
  have ready : Cert (maskCost huge) y (Ready huge (mode x) y) := by
    cases huge
    · exact smallMask a.pc a.ax a.cl
    · exact hugeMask a.pc (a.zero rfl) a.cl
  refine ready.weaken ?_
  intro z r
  exact ⟨a.toFixed.step r.mem (r.keep.mono (by simp)),r.pc,r.bits,
    (r.keep 6 (by decide) (by decide)).trans a.va,
    (r.keep 2 (by decide) (by decide)).trans a.endVA,
    (r.keep 7 (by decide) (by decide)).trans a.addr,r.delta,
    by rw [r.result,a.ax]; cases huge <;> rfl⟩

end Kernel.Proofs.Direct.UserCopy.Leaf
