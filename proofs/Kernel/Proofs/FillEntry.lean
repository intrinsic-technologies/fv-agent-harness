import Kernel.Proofs.FillCycle

namespace Kernel.Proofs.Direct.Fill
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

structure Caller (s ret a : Addr) (n : Nat) (x : View) : Prop where
  pc : x.pc = 0x206ef0
  sp : x.regs[4] = s+8
  arg : x.regs[7] = a
  len : x.regs[2] = bump n
  area : n ≠ 0 → Inside Workspace a n
  stack : Inside Workspace s 16
  disjoint : n ≠ 0 → Separate s 16 a n
  target : ret.toNat < 2^30
  fetch : memLoad x.ram (s+8) 64 = ret

variable {s ret a : Addr} {n : Nat} {x y : View}

theorem Caller.saved (h : Caller s ret a n x) : x.regs[4]-8 = s := by
  rw [h.sp,BitVec.add_sub_cancel]

theorem Caller.low (h : Caller s ret a n x) : Inside Workspace s 8 :=
  ⟨by have := h.stack.1; omega,h.stack.2.1,fun p lo hi => h.stack.2.2 p lo (by omega)⟩

theorem Caller.stackArea (h : Caller s ret a n x) : Inside (away a n) s 16 := by
  refine ⟨h.stack.1,h.stack.2.1,?_⟩
  intro p lo hi
  unfold away Window
  by_cases he : n = 0
  · omega
  obtain ⟨_,_,sep⟩ := h.disjoint he
  omega

def setup (n : Nat) := if n = 0 then 0 else 2

theorem entry (h : Caller s ret a n x) : Cert (5+setup n) x (Loop x s a n 0) := by
  have off : x.regs[4] - 8#64 = s := h.saved
  have safe : Inside Workspace (x.regs[4]-8#64) 8 := off.symm ▸ h.low
  have area := h.low
  have form (af : Bool) (u : Addr) : condHolds 4#4 (testSpec af u u) = (u == 0) :=
    Form.test_equal _ _
  by_cases he : n = 0
  · subst n
    change Cert 5 _ _
    apply Cert.atPc h.pc
    fill_entry [off,h.arg,h.len]
    apply Cert.done
    refine ⟨?_,?_,?_,?_,?_,?_,⟨_,rfl⟩,by omega,fun _ => ⟨_,rfl⟩,fun _ hi => by omega,Frame.refl _⟩
    · simp [form,next,bump]
    · simp
    · simp
    · simp [h.len]
    · simp
    · intro j hj keep
      simp at keep
      obtain ⟨ne,_,sp,bp⟩ := keep
      simp [Ne.symm ne,Ne.symm sp,Ne.symm bp]
  · have bound := (h.area he).1
    have ne : bump n ≠ 0 := by
      intro eq
      have t := congrArg BitVec.toNat eq
      rw [bump,addr_nat (by omega)] at t
      change n = 0 at t
      omega
    rw [setup,ite_eq_right he]
    apply Cert.atPc h.pc
    fill_entry [off,h.arg,h.len]
    simp only [form,beq_eq_false_iff_ne.mpr ne,Bool.false_eq_true,ite_false]
    fill_start []
    apply Cert.done
    refine ⟨?_,?_,?_,?_,?_,?_,⟨_,rfl⟩,by omega,fun e => False.elim (he e),
      fun _ hi => by omega,Frame.refl _⟩
    · simp [next,Ne.symm he]
    · simp
    · simp [he,bump]
    · simp [h.len]
    · simp
    · intro j hj keep
      simp at keep
      obtain ⟨na,nc,sp,bp⟩ := keep
      simp [Ne.symm na,Ne.symm nc,Ne.symm sp,Ne.symm bp]

theorem fill (h : Caller s ret a n x) (start : Loop x s a n 0 y) :
    Cert (4*n) y (Loop x s a n n) := by
  by_cases he : n = 0
  · subst n; exact .done start
  exact Cert.iterate (Loop x s a n) (fun hi => cycle (h.area he) hi) n (Nat.zero_add n) start

end Kernel.Proofs.Direct.Fill
