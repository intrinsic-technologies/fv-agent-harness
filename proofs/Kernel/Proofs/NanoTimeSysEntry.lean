import Kernel.Proofs.NanoTimeSysCheck

namespace Kernel.Proofs.Direct.NanoTime.Sys
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4200000

structure Stack (s : Addr) : Prop where
  lo : 0x1220058 ≤ s.toNat
  hi : s.toNat ≤ 0x123ffb0

theorem dispatchStack : Stack 0x123fed8 := ⟨by decide,by decide⟩

def saved (s : Addr) (x : View) : Ram :=
  memStore (memStore (memStore (memStore x.ram
    (s+56) x.regs[5]) (s+48) x.regs[15]) (s+40) x.regs[14]) (s+32) x.regs[3]

def atReadRam (s : Addr) (x : View) : Ram := memStore (saved s x) s 0x206dcc#64

structure Entered (s : Addr) (x y : View) : Prop where
  pc : y.pc = 0x2074f0
  sp : y.regs[4] = s
  bp : y.regs[5] = s+56
  bx : y.regs[3] = x.regs[2]
  r14 : y.regs[14] = x.regs[7]
  r15 : y.regs[15] = x.regs[6]
  regs : KeepsRegs [0,3,4,5,14,15] x.regs y.regs
  ram : y.ram = atReadRam s x

variable {s : Addr} {x y : View}

theorem Stack.area (h : Stack s) : Inside Workspace s 72 := by
  have lo := h.lo
  have hi := h.hi
  exact ⟨by omega,by omega,fun _ a b => .inr (.inl ⟨by omega,by omega⟩)⟩

theorem Stack.low (h : Stack s) : Inside Workspace s 8 :=
  ⟨by have := h.area.1; omega,h.area.2.1,fun p a b => h.area.2.2 p a (by omega)⟩

theorem enter (stack : Stack s) (ip : x.pc = 0x206da0) (sp : x.regs[4] = s+64)
    (valid : x.regs[6].toNat ≤ 1) : Cert 13 x (Entered s x) := by
  apply (select ip).bind (m := 10)
  rintro _ rfl
  simp only [checked,ite_eq_right (Nat.not_lt.mpr valid)]
  reg_step ip206db1 with [Form.push,shortReg,sp,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · exact stack.area.sub 56 8 (by decide)
  direct_step ip206db2
  reg_step ip206db5 with [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · exact stack.area.sub 48 8 (by decide)
  reg_step ip206db7 with [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · exact stack.area.sub 40 8 (by decide)
  reg_step ip206db9 with [Form.push,shortReg,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · exact stack.area.sub 32 8 (by decide)
  reg_step ip206dba with [Form.subImm8,Form.sub_value,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  direct_step ip206dbe
  direct_step ip206dc1
  direct_step ip206dc4
  direct_call ip206dc7 to 0x2074f0 return 0x206dcc
  · simp only [BitVec.add_sub_cancel]
    exact stack.low
  apply Cert.done
  simp only [BitVec.add_sub_cancel]
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,rfl⟩
  · simp
  · simp
  · simp
  · simp
  · simp
  · intro j hj free
    simp at free
    obtain ⟨a,b,c,d,e,f⟩ := free
    simp [Ne.symm a,Ne.symm b,Ne.symm c,Ne.symm d,Ne.symm e,Ne.symm f]

theorem preserved (stack : Stack s) (x : View) :
    Frame (fun p => ¬ Window s.toNat 64 p) x.ram (atReadRam s x) := by
  have hi := stack.hi
  have a : (s+32).toNat = s.toNat + 32 := addr_sum s 32 (by omega)
  have b : (s+40).toNat = s.toNat + 40 := addr_sum s 40 (by omega)
  have c : (s+48).toNat = s.toNat + 48 := addr_sum s 48 (by omega)
  have d : (s+56).toNat = s.toNat + 56 := addr_sum s 56 (by omega)
  unfold atReadRam saved
  repeat' first
    | exact Frame.refl _
    | (refine Frame.afterWrite _ _ _ ?_ (by omega) ?_
       case refine_2 => intro p hp l u; exact hp ⟨by omega,by omega⟩)

end Kernel.Proofs.Direct.NanoTime.Sys
