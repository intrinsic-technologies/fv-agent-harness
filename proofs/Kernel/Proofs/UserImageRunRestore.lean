import Kernel.Proofs.UserImageRunInvoke

namespace Kernel.Proofs.Direct.UserImage
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

def restores := Window 0x123fec8 40

structure Restoring (x : View) (v : Addr) (y : View) : Prop where
  pc : y.pc = 0x2057d9
  sp : y.regs[4] = 0x123fec0
  bx : y.regs[3] = v
  r12 : y.regs[12] = x.regs[12]
  r13 : y.regs[13] = x.regs[13]
  stack : Frame restores (savedArgs x) y.ram

structure Restored (x y : View) : Prop where
  pc : y.pc = 0x201497
  sp : y.regs[4] = 0x123fef0
  bx : y.regs[3] = x.regs[3]
  bp : y.regs[5] = x.regs[5]
  r12 : y.regs[12] = x.regs[12]
  r13 : y.regs[13] = x.regs[13]
  r14 : y.regs[14] = x.regs[14]
  r15 : y.regs[15] = x.regs[15]

variable {s d : Fin 16} {x y z : View} {v a : Addr}

theorem restore_word (lo : 0x123fec8 ≤ a.toNat) (hi : a.toNat ≤ 0x123fee8) :
    Inside restores a 8 :=
  ⟨by omega,by omega,fun p lower upper => by unfold restores Window; omega⟩

theorem Restoring.restore (h : Restoring x v y) (ret : memLoad x.ram 0x123fee8#64 64 = 0x201497#64) :
    Cert 7 y (fun z => Restored x z ∧ z.regs[0] = v ∧ z.ram = y.ram) := by
  have sp : y.regs[4] = 0x123fec0#64 := h.sp
  have savedBx := h.stack.load (a := 0x123fec8#64) (n := 64) (restore_word (by decide) (by decide))
  have saved14 := h.stack.load (a := 0x123fed0#64) (n := 64) (restore_word (by decide) (by decide))
  have saved15 := h.stack.load (a := 0x123fed8#64) (n := 64) (restore_word (by decide) (by decide))
  have savedBp := h.stack.load (a := 0x123fee0#64) (n := 64) (restore_word (by decide) (by decide))
  have back := h.stack.load (a := 0x123fee8#64) (n := 64) (restore_word (by decide) (by decide))
  simp (disch := decide +kernel) [savedArgs,read_back,read_past,ret] at savedBx saved14 saved15 savedBp back
  apply Cert.atPc h.pc
  image_wrapper_pop [sp,Form.add_value,savedBx,saved14,saved15,savedBp,back]
  apply Cert.done
  refine ⟨⟨rfl,?_,?_,?_,?_,?_,?_,?_⟩,?_,rfl⟩
  all_goals simp [h.bx,h.r12,h.r13,savedBp]

theorem test_error (pc : y.pc = 0x2057c4) (ax : y.regs[0] = noMem) :
    Cert 2 y (fun z => z.pc = 0x2057d9 ∧ z.regs = y.regs ∧ z.ram = y.ram) := by
  apply Cert.atPc pc
  image_wrapper_result [ax]
  apply Cert.done
  exact ⟨rfl,rfl,rfl⟩

theorem test_success (pc : y.pc = 0x2057c4) (ax : y.regs[0] = 0) :
    Cert 2 y (fun z => z.pc = 0x2057c9 ∧ z.regs = y.regs ∧ z.ram = y.ram) := by
  apply Cert.atPc pc
  image_wrapper_result [ax]
  apply Cert.done
  exact ⟨rfl,rfl,rfl⟩

theorem nested_restores (x : View) : Frame restores (savedArgs x) (nested x) := by
  unfold nested
  refine Frame.afterWrite _ _ _ (Frame.refl _) (by decide) ?_
  intro p hp _ hi
  change p.toNat < 0x123fec0 at hi
  unfold restores Window at hp
  omega

theorem saved_restores (x : View) : Frame restores x.ram (stored x) := by
  apply (stored_frame x).mono
  intro p hp
  unfold restores Window at hp
  unfold Window
  omega

theorem Passing.restore_error (p : Passing s d x y) (q : LeavesReturned y noMem z)
    (mem : z.ram = stored y) (h : Caller s d x) :
    Cert 9 z (fun t => Restored x t ∧ t.regs[0] = noMem ∧ t.ram = stored y) := by
  refine (test_error q.pc q.ax).bind (m := 7) ?_
  rintro u ⟨pc,regs,ram⟩
  have exit : Restoring x noMem u := by
    refine ⟨pc,?_,?_,?_,?_,?_⟩
    · rw [regs,q.sp]
    · rw [regs,q.bx,p.bx]
    · rw [regs,q.r12,p.r12]
    · rw [regs,q.r13,p.r13]
    · rw [ram,mem]
      refine Frame.trans ?_ (saved_restores y)
      rw [p.mem]
      exact nested_restores x
  exact (exit.restore h.ret).weaken fun _ post =>
    ⟨post.1,post.2.1,post.2.2.trans (ram.trans mem)⟩

end Kernel.Proofs.Direct.UserImage
