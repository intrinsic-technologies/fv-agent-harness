import Kernel.Proofs.UserCopyRunAccessSites
import Kernel.Proofs.Loop

namespace Kernel.Proofs.Direct.UserCopy.Access
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3600000

structure Caller (s ret : Addr) (x : View) : Prop where
  pc : x.pc = 0x205890
  sp : x.regs[4] = s+8
  stack : Inside Workspace s 16
  fetch : memLoad x.ram (s+8) 64 = ret
  target : ret.toNat < 2^30

structure Post (s ret result : Addr) (x y : View) : Prop where
  pc : y.pc = ret
  sp : y.regs[4] = s+16
  value : y.regs[0] = result
  regs : KeepsRegs [0,1,2,4,6,7,8,9] x.regs y.regs
  frame : Frame (fun p => ¬ Window s.toNat 8 p) x.ram y.ram

variable {s ret : Addr} {x : View}

theorem Caller.saved (h : Caller s ret x) : x.regs[4]-8 = s := by
  rw [h.sp,BitVec.add_sub_cancel]

theorem Caller.area (h : Caller s ret x) : Inside Workspace s 8 := by
  simpa using h.stack.sub 0 8 (by decide)

theorem Caller.read (h : Caller s ret x) :
    memLoad (memStore x.ram s x.regs[5]) (s+8) 64 = ret := by
  have bound := h.stack.1
  rw [read_past _ _ _ _ _ ?_, h.fetch]
  unfold Separate
  rw [show (s+8).toNat = s.toNat+8 from addr_sum _ 8 (by omega)]
  omega

theorem Caller.frame (h : Caller s ret x) :
    Frame (fun p => ¬ Window s.toNat 8 p) x.ram (memStore x.ram s x.regs[5]) :=
  Frame.afterWrite _ _ _ (Frame.refl _) (by have := h.stack.1; omega)
    fun _ hp lo hi => hp ⟨lo,hi⟩

theorem carry (a b : Addr) :
    condHolds 3#4 (addSpec a b).2 = decide (a.toNat + b.toNat < 2^64) := by
  change (!decide ((a+b).toNat ≠ a.toNat+b.toNat)) = _
  by_cases fit : a.toNat + b.toNat < 2^64
  · simp [fit,BitVec.toNat_add,Nat.mod_eq_of_lt fit]
  · simp [fit]

theorem zero (h : Caller s ret x) (len : x.regs[2] = 0) : Cert 7 x (Post s ret 0 x) := by
  have area := h.area
  have first : Inside Inputs s 8 := area.mono fun _ => .inl
  have second : Inside Inputs (s+8) 8 := (h.stack.sub 8 8 (by decide)).mono fun _ => .inl
  have off : x.regs[4] - 8#64 = s := h.saved
  have test (af : Bool) (u : Addr) : condHolds 4#4 (testSpec af u u) = (u == 0) :=
    Form.test_equal _ _
  apply Cert.atPc h.pc
  access_entry [off,len]
  simp [test]
  direct_step ip2058a7
  direct_step ip2058a9
  · exact first
  refine Cert.retTo ip2058aa ret h.target rfl ?_ ?_ ?_
  · simpa [View.sp,View.reg] using second
  · simpa [View.sp,View.reg] using h.read
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,h.frame⟩
  · simp [View.put,View.sp,View.reg,BitVec.add_assoc]
  · simp [View.put,Form.xor_self]
  intro j hj keep
  simp at keep
  by_cases bp : j = 5
  · subst j
    simp [View.put,word64_at]
  · simp [View.put,Ne.symm keep.1,Ne.symm keep.2.2.2.1,Ne.symm bp]

theorem overflow (h : Caller s ret x) (wrap : 2^64 ≤ x.regs[6].toNat + x.regs[2].toNat) :
    Cert 9 x (Post s ret 0xfffffffffffffff2 x) := by
  have area := h.area
  have first : Inside Inputs s 8 := area.mono fun _ => .inl
  have second : Inside Inputs (s+8) 8 := (h.stack.sub 8 8 (by decide)).mono fun _ => .inl
  have ne : x.regs[2] ≠ 0#64 := by
    intro e
    rw [e] at wrap
    have := x.regs[6].isLt
    simp at wrap
    omega
  have fail : ¬ x.regs[2].toNat + x.regs[6].toNat < 2^64 := by omega
  have off : x.regs[4] - 8#64 = s := h.saved
  have test (af : Bool) (u : Addr) : condHolds 4#4 (testSpec af u u) = (u == 0) :=
    Form.test_equal _ _
  apply Cert.atPc h.pc
  access_entry [off]
  simp [test,ne]
  access_wrap [off]
  simp only [carry,decide_eq_false fail,Bool.false_eq_true,ite_false]
  direct_step ip2058a5
  · exact first
  refine Cert.retTo ip2058a6 ret h.target rfl ?_ ?_ ?_
  · simpa [View.sp,View.reg] using second
  · simpa [View.sp,View.reg] using h.read
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,h.frame⟩
  · simp [View.put,View.sp,View.reg,BitVec.add_assoc]
  · simp [View.put]
  intro j hj keep
  simp at keep
  by_cases bp : j = 5
  · subst j
    simp [View.put,word64_at]
  · simp [View.put,Ne.symm keep.1,Ne.symm keep.2.2.1,Ne.symm keep.2.2.2.1,Ne.symm bp]

end Kernel.Proofs.Direct.UserCopy.Access
