import Kernel.Proofs.UserCopyRunLeafSites
import Kernel.Proofs.UserCopyRunAccess
import Kernel.Proofs.PrepParamsBranches

namespace Kernel.Proofs.Direct.UserCopy.Leaf
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

structure Caller (s ret : Addr) (x : View) : Prop where
  pc : x.pc = 0x207d00
  sp : x.regs[4] = s+8
  stack : Inside Workspace s 16
  fetch : memLoad x.ram (s+8) 64 = ret
  target : ret.toNat < 2^30

def savedBP (s : Addr) (x : View) := memStore x.ram s x.regs[5]

structure Fixed (s : Addr) (x y : View) : Prop where
  sp : y.regs[4] = s
  mem : y.ram = savedBP s x
  regs : KeepsRegs [0,1,2,4,5,6,7,8,9] x.regs y.regs

structure Selected (s : Addr) (x y : View) : Prop extends Fixed s x y where
  va : y.regs[6] = x.regs[6]
  endVA : y.regs[2] = x.regs[2]
  mode : y.regs[1] = x.regs[1]
  slot : y.regs[7] = (x.regs[7].setWidth 32).setWidth 64

variable {s ret : Addr} {x y z : View}

theorem Fixed.step (h : Fixed s x y) (mem : z.ram = y.ram)
    (regs : KeepsRegs [0,1,2,6,7,8,9] y.regs z.regs) : Fixed s x z :=
  ⟨(regs 4 (by decide) (by decide)).trans h.sp,mem.trans h.mem,
    h.regs.trans (regs.mono (by intro i hi; simp at hi ⊢; grind))⟩

theorem Caller.read (h : Caller s ret x) :
    memLoad (savedBP s x) (s+8) 64 = ret := by
  have bound := h.stack.1
  unfold savedBP
  rw [read_past _ _ _ _ _ ?_, h.fetch]
  unfold Separate
  rw [show (s+8).toNat = s.toNat+8 from addr_sum _ 8 (by omega)]
  omega

theorem Caller.frame (h : Caller s ret x) :
    Frame (fun p => ¬ Window s.toNat 8 p) x.ram (savedBP s x) :=
  Frame.afterWrite _ _ _ (Frame.refl _) (by have := h.stack.1; omega)
    fun _ hp lo hi => hp ⟨lo,hi⟩

theorem high (f : StatusFlags) (of af : Bool) (a : Addr) :
    condHolds 4#4 (shrSpec f of af 32 a).2 = decide (a.toNat < 2^32) := by
  change ((a >>> 32) == 0#64) = _
  by_cases h : a.toNat < 2^32
  · simp [Form.high_zero a h,h]
  · have ne : (a >>> 32) ≠ 0#64 := by
      intro e
      have q := congrArg BitVec.toNat e
      simp only [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,BitVec.reduceToNat] at q
      omega
    simp [ne,h]

theorem enter (h : Caller s ret x) :
    Cert 6 x (fun y => Selected s x y ∧
      y.pc = if x.regs[6].toNat < 2^32 then 0x207da9 else 0x207d13) := by
  have area : Inside Workspace s 8 := by simpa using h.stack.sub 0 8 (by decide)
  have off : x.regs[4] - 8#64 = s := by rw [h.sp]; exact BitVec.add_sub_cancel _ _
  apply Cert.atPc h.pc
  leaf_enter [off]
  apply Cert.done
  refine ⟨⟨⟨?_,?_,?_⟩,?_,?_,?_,?_⟩,?_⟩
  case refine_3 =>
    intro j hj keep
    simp at keep
    obtain ⟨a,_,_,b,c,_,d,_⟩ := keep
    simp [Ne.symm a,Ne.symm b,Ne.symm c,Ne.symm d]
  all_goals simp [high,savedBP]

theorem choose (pc : y.pc = 0x207d13) (h : Selected s x y) :
    Cert 3 y (fun z => Selected s x z ∧
      z.pc = if 0x104000000 < x.regs[2].toNat then 0x207da9 else 0x207d26) := by
  have above (a b : Addr) : condHolds 7#4 (cmpSpec a b) = decide (b.toNat < a.toNat) :=
    PrepParams.cmp_ja _ _
  apply Cert.atPc pc
  leaf_select [h.endVA]
  apply Cert.done
  refine ⟨⟨⟨?_,h.mem,?_⟩,?_,?_,?_,?_⟩,?_⟩
  case refine_2 =>
    intro j hj keep
    have k := h.regs j hj keep
    simp at keep
    simp [Ne.symm keep.1,k]
  all_goals simp [h.va,h.sp,h.mode,h.slot,h.endVA,above]

inductive Exit where
  | success | unchanged | failure

def Exit.pc : Exit → Addr
  | .success => 0x207e80
  | .unchanged => 0x207e84
  | .failure => 0x207e86

def Exit.n : Exit → Nat
  | .unchanged => 2
  | _ => 3

def Exit.value (y : View) : Exit → Addr
  | .success => 0
  | .unchanged => y.regs[0]
  | .failure => 0xfffffffffffffff2

theorem finish (e : Exit) (h : Caller s ret x) (pc : y.pc = e.pc) (f : Fixed s x y) :
    Cert e.n y (Access.Post s ret (e.value y) x) := by
  have area : Inside Inputs s 8 := by
    simpa using (h.stack.sub 0 8 (by decide)).mono (Q := Inputs) (fun _ => .inl)
  have second : Inside Inputs (s+8) 8 := (h.stack.sub 8 8 (by decide)).mono fun _ => .inl
  have fetch : memLoad y.ram (s+8) 64 = ret := f.mem.symm ▸ h.read
  have bp : memLoad y.ram s 64 = x.regs[5] := by rw [f.mem,savedBP,word64_at]
  apply Cert.atPc pc
  cases e
  case' success =>
    direct_step ip207e80
    direct_step ip207e82
    · rw [f.sp]; exact area
    refine Cert.retTo ip207e83 ret h.target rfl ?_ ?_ ?_
  case' unchanged =>
    direct_step ip207e84
    · rw [f.sp]; exact area
    refine Cert.retTo ip207e85 ret h.target rfl ?_ ?_ ?_
  case' failure =>
    reg_step ip207e86 with [bp]
    direct_step ip207e8d
    · rw [f.sp]; exact area
    refine Cert.retTo ip207e8e ret h.target rfl ?_ ?_ ?_
  all_goals
    first
    | simpa [View.sp,View.reg,f.sp] using second
    | simpa [View.sp,View.reg,f.sp] using fetch
    | apply Cert.done
  all_goals
    refine ⟨rfl,?_,?_,?_,f.mem.symm ▸ h.frame⟩
    · simp [View.put,View.sp,View.reg,f.sp,BitVec.add_assoc]
    · simp [View.put,Exit.value,Form.xor_self]
    intro j hj keep
    by_cases jb : j = 5
    · subst j; simp [View.put,f.sp,bp]
    have k := f.regs j hj (by simp at keep ⊢; grind)
    simp at keep
    simp [View.put,Ne.symm jb,Ne.symm keep.1,Ne.symm keep.2.2.2.1,k]

end Kernel.Proofs.Direct.UserCopy.Leaf
