import Kernel.Proofs.UserImageRunFrame

namespace Kernel.Proofs.Direct.UserImage
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec.Layout Kernel.Spec.Platform
open ProcessRun (entryAddr)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2100000

def acceptable (m : Ram) (s d : Fin 16) := tooMany m s d = false ∧ Fits m s d

structure Post (s d : Fin 16) (x y : View) : Prop extends Restored x y where
  frame : Frame (outside d) x.ram y.ram
  result :
    (acceptable x.ram s d ∧ y.regs[0] = 0 ∧ WordAt y.ram (counter d) (mapped x.ram s) ∧
      Cloned s d x.ram y.ram) ∨
    (¬acceptable x.ram s d ∧ y.regs[0] = noMem ∧ Frame (fun p => ¬scratch p) x.ram y.ram)

variable {s d : Fin 16} {x y z : View}

theorem Post.reject (bad : ¬acceptable x.ram s d) (r : Restored x y)
    (ax : y.regs[0] = noMem) (f : Frame (fun p => ¬scratch p) x.ram y.ram) :
    Post s d x y := ⟨r,f.mono fun _ hp => hp.1,.inr ⟨bad,ax,f⟩⟩

theorem Counted.reject (c : Counted s d x y) (h : Caller s d x) (too : tooMany x.ram s d = true) :
    Cert 7 y (Post s d x) := by
  have exit : Restoring x noMem y :=
    ⟨c.pc.trans (ite_eq_left too),c.sp,c.bx,c.r12,c.r13,by rw [c.mem]; exact Frame.refl _⟩
  refine (exit.restore h.ret).weaken fun z post =>
    Post.reject (fun ok => Bool.false_ne_true (ok.1.symm.trans too)) post.1 post.2.1 ?_
  rw [post.2.2,c.mem]
  apply (args_frame x).mono
  unfold scratch Window
  intros; omega

theorem Passing.fits (p : Passing s d x y) : Fits y.ram s d ↔ Fits x.ram s d := by
  rw [p.mem]
  exact ⟨fun a => a.frame fun q hq => (nested_pages x s q hq).symm,
    fun a => a.frame (nested_pages x s)⟩

theorem Passing.rejected (p : Passing s d x y) (h : Caller s d x) (fail : ¬Fits y.ram s d)
    (q : LeavesReturned y noMem z) (mem : z.ram = stored y) : Cert 9 z (Post s d x) := by
  refine (p.restore_error q mem h).weaken fun _ post =>
    Post.reject (fun ok => fail (p.fits.mpr ok.2)) post.1 post.2.1 ?_
  rw [post.2.2]
  exact p.reject_frame

theorem update_count (pc : z.pc = 0x2057c9) (src : z.regs[15] = entryAddr s)
    (dst : z.regs[14] = entryAddr d) (sp : z.regs[4] = 0x123fec0)
    (r12 : z.regs[12] = x.regs[12]) (r13 : z.regs[13] = x.regs[13])
    (stack : Frame restores (savedArgs x) z.ram) (same : mapped z.ram s = mapped x.ram s) :
    Cert 3 z (fun y => Restoring x 0 y ∧ y.ram = countedRam s d x.ram z.ram) := by
  have input : Inside Inputs (entryAddr s + 0x2f8#64) 8 :=
    (counter_workspace s).mono fun _ => .inl
  have output : Inside Workspace (entryAddr d + 0x2f8#64) 8 := counter_workspace d
  have get : memLoad z.ram (entryAddr s + 0x2f8#64) 64 = mapped x.ram s := same
  apply Cert.atPc pc
  image_wrapper_count [src,dst,get]
  apply Cert.done
  have eq := stack.trans (counted_stack s d x.ram z.ram)
  refine ⟨⟨rfl,?_,?_,?_,?_,?_⟩,?_⟩
  · simp [sp]
  · simp [Form.xor_self]
  · simp [r12]
  · simp [r13]
  · simp [dst]; exact eq
  · simp [dst,countedRam,counter]

theorem Passing.success (p : Passing s d x y) (h : Caller s d x) (ok : acceptable x.ram s d)
    (q : LeavesCopied s d y z) : Cert 12 z (Post s d x) := by
  refine (test_success q.pc q.ax).bind (m := 10) ?_
  rintro u ⟨ip,regs,ram⟩
  have step : Cert 3 u (fun t => Restoring x 0 t ∧ t.ram = countedRam s d x.ram u.ram) :=
    update_count ip (by rw [regs,q.r15,p.r15]) (by rw [regs,q.r14,p.r14])
      (by rw [regs,q.sp]) (by rw [regs,q.r12,p.r12]) (by rw [regs,q.r13,p.r13])
      (by rw [ram]; exact p.stack q) (by rw [ram]; exact p.counter q)
  refine step.bind (m := 7) ?_
  rintro t ⟨exit,mem⟩
  refine (exit.restore h.ret).weaken fun v post => ?_
  have endMem : v.ram = countedRam s d x.ram z.ram := by rw [post.2.2,mem,ram]
  refine ⟨post.1,?_,.inl ⟨ok,post.2.1,?_,?_⟩⟩
  · rw [endMem]; exact p.frame q
  · rw [endMem]; exact WordAt.write _ _ _
  · rw [endMem]; exact p.clone q

end Kernel.Proofs.Direct.UserImage
