import Kernel.Proofs.NanoTimeSysSites

namespace Kernel.Proofs.Direct.NanoTime.Sys
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

theorem outOfRange (id : Addr) :
    condHolds 7#4 (cmpSpec id 1#64) = true ↔ 1 < id.toNat := by
  change (!(decide (id.toNat < 1) || (id - 1#64 == 0#64))) = true ↔ _
  by_cases h : 1 < id.toNat
  · have ne : id - 1#64 ≠ 0#64 := by
      intro eq
      have same := BitVec.sub_eq_iff_eq_add.mp eq
      rw [BitVec.zero_add] at same
      rw [same] at h
      exact (by decide : ¬ 1 < (1#64).toNat) h
    have le : ¬id.toNat < 1 := by omega
    rw [beq_eq_false_iff_ne.mpr ne,decide_eq_false le]
    exact ⟨fun _ => h, fun _ => rfl⟩
  · have cases : id = 0#64 ∨ id = 1#64 := by
      simp only [addr_eq,BitVec.reduceToNat]
      omega
    rcases cases with rfl | rfl <;> decide

def checked (x : View) : View :=
  ⟨if 1 < x.regs[6].toNat then 0x206e50 else 0x206db1,
    Vector.set x.regs 0 0xffffffffffffffea,
    (cmpSpec x.regs[6] 1).store x.flags,x.ram⟩

theorem select {x : View} (pc : x.pc = 0x206da0) : Cert 3 x (fun y => y = checked x) := by
  apply Cert.atPc pc
  refine Cert.issue ip206da0 rfl trivial (fun _ => ?_)
  direct_regs [Form.signed32]
  direct_step ip206da7
  direct_jcc32 ip206dab to 0x206e50 else 0x206db1
  apply Cert.done
  simp [checked,outOfRange]

structure Invalid (ret : Addr) (x y : View) : Prop where
  pc : y.pc = ret
  sp : y.regs[4] = x.regs[4]+8
  ax : y.regs[0] = 0xffffffffffffffea
  regs : KeepsRegs [0,4] x.regs y.regs
  flags : y.flags = (cmpSpec x.regs[6] 1).store x.flags
  ram : y.ram = x.ram

theorem invalid {x : View} {ret : Addr} (pc : x.pc = 0x206da0) (bad : 1 < x.regs[6].toNat)
    (stack : Inside Inputs x.regs[4] 8) (low : ret.toNat < 2^30)
    (fetch : memLoad x.ram x.regs[4] 64 = ret) : Cert 4 x (Invalid ret x) := by
  apply (select pc).bind (m := 1)
  rintro _ rfl
  simp only [checked,bad,ite_true]
  refine Cert.retTo ip206e50 ret low rfl ?_ ?_ ?_
  · simpa [View.sp,View.reg] using stack
  · simpa [View.sp,View.reg] using fetch
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,rfl,rfl⟩
  · simp [View.put,View.sp,View.reg]
  · simp [View.put]
  · intro j hj keep
    simp at keep
    simp [View.put,Ne.symm keep.1,Ne.symm keep.2]

end Kernel.Proofs.Direct.NanoTime.Sys
