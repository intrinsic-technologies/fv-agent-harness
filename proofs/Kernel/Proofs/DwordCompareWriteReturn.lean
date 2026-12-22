import Kernel.Proofs.DwordCompareWriteDispatch

namespace Kernel.Proofs.Direct.SlotModel.DwordCompare.Write
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.KernelObjects.FdPipe (slotNumber)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {x y z : View} {a ret v : Addr} {i : Fin 16} {d : Fin 32} {k : Fin 128}

structure Held (x : View) (a ret : Addr) (y : View) : Prop where
  sp : y.regs[4] = a
  saved : Saved x.regs a ret y.ram
  keep : KeepsRegs [0,1,2,3,4,5,6,7,8,9,10,11,14] x.regs y.regs
  present : ∀ p, (peek x.ram p).isSome → (peek y.ram p).isSome

theorem Pushed.held (h : Pushed x a ret y) : Held x a ret y :=
  ⟨h.sp,h.saved,h.keep.mono (by intro j hj; simp at hj ⊢; omega),
    by rw [h.ram]; exact stackPresent x a⟩

theorem Chosen.held (h : Chosen x a ret k y) : Held x a ret y :=
  ⟨h.sp,h.saved,h.keep.mono (by intro j hj; simp at hj ⊢; omega),
    by rw [h.ram]; exact stackPresent x a⟩

theorem Held.step (h : Held x a ret y) (ram : z.ram = y.ram)
    (keep : KeepsRegs [0,1,2,3,5,6,7,8,9,10,11,14] y.regs z.regs) :
    Held x a ret z :=
  ⟨(keep 4 (by decide) (by decide)).trans h.sp,by rw [ram]; exact h.saved,
    h.keep.trans (keep.mono (by intro j hj; simp at hj ⊢; omega)),by rw [ram]; exact h.present⟩

theorem Held.branch {dest : Addr} (h : Held x a ret y) (q : Branch y dest z) :
    Held x a ret z :=
  h.step q.ram (by rw [q.regs]; exact KeepsRegs.refl _ _)

structure Returned (x : View) (a ret v : Addr) (z : View) : Prop where
  pc : z.pc = ret
  sp : z.regs[4] = a+32
  ax : z.regs[0] = v
  keep : KeepsRegs [0,1,2,4,6,7,8,9,10,11] x.regs z.regs
  present : ∀ p, (peek x.ram p).isSome → (peek z.ram p).isSome

theorem Held.finish (h : Held x a ret y) (call : Caller i a ret x)
    (pc : y.pc = 0x2028b9) (value : y.regs[0] = v) :
    Cert 4 y (fun z => Returned x a ret v z ∧ z.ram = y.ram) := by
  refine (exit pc h.sp call.area call.target h.saved).weaken ?_
  intro z r
  refine ⟨⟨r.pc,r.sp,r.value.trans value,?_,by rw [r.ram]; exact h.present⟩,r.ram⟩
  intro j hj free
  by_cases bx : j = 3
  · subst j; exact r.bx
  by_cases bp : j = 5
  · subst j; exact r.bp
  by_cases r14 : j = 14
  · subst j; exact r.r14
  exact (r.keep j hj (by simp at free ⊢; omega)).trans (h.keep j hj (by simp at free ⊢; omega))

structure Quick (x : View) (a ret v : Addr) (z : View) : Prop extends Returned x a ret v z where
  ram : z.ram = stack x a
  frame : Frame (fun p => ¬ Window a.toNat 24 p) x.ram z.ram

theorem Held.quick (h : Held x a ret y) (call : Caller i a ret x)
    (pc : y.pc = 0x2028b9) (value : y.regs[0] = v) (ram : y.ram = stack x a) :
    Cert 4 y (Quick x a ret v) := by
  refine (h.finish call pc value).weaken ?_
  rintro z ⟨out,eq⟩
  exact ⟨out,eq.trans ram,by rw [eq,ram]; exact stackFrame x call.area⟩

theorem Pushed.reject {n : Nat} (h : Pushed x a ret y) (call : Caller i a ret x)
    (c : Cert n y (Invalid y)) : Cert (n+4) y (Quick x a ret ebadf) := by
  refine c.bind ?_
  intro z q
  have held := h.held.step (z := z) q.ram (q.keep.mono (by intro j hj; simp at hj ⊢; omega))
  exact held.quick call q.pc q.value (q.ram.trans h.ram)

theorem aboveLimit (call : Caller i a ret x) (high : 32 ≤ x.regs[6].toNat) :
    Cert 15 x (Quick x a ret ebadf) := by
  refine call.start.bind (m := 11) ?_
  intro y h
  exact h.reject (n := 7) call (highFd h.pc (by rw [h.keep 6 (by decide) (by decide)]; exact high))

theorem invalidSlot (call : Caller i a ret x) (fd : x.regs[6] = bump d.val)
    (bad : ¬ (0 < slotNumber x.ram i d ∧ slotNumber x.ram i d ≤ 128)) :
    Cert 19 x (Quick x a ret ebadf) := by
  refine call.start.bind (m := 15) ?_
  intro y h
  have fr : Frame belowBuffer x.ram y.ram := by rw [h.ram]; exact metadata x call.area
  have eq : slotNumber y.ram i d = slotNumber x.ram i d := by
    rw [← slotValue,slotFrame fr,slotValue]
  exact h.reject (n := 11) call (badWord h.pc ((h.keep 7 (by decide) (by decide)).trans call.proc)
    ((h.keep 6 (by decide) (by decide)).trans fd) (by rw [eq]; exact bad))

theorem wrongKind (call : Caller i a ret x) (fd : x.regs[6] = bump d.val)
    (slot : slotNumber x.ram i d = k.val+1) (file : ofKind x.ram k.val ≠ 1)
    (pipe : ofKind x.ram k.val ≠ 4) : Cert 31 x (Quick x a ret ebadf) := by
  have c := dispatch call fd slot
  rw [kindSteps,ite_eq_right file] at c
  refine c.bind (m := 4) ?_
  intro y h
  exact h.held.quick call (by rw [h.pc,dest,ite_eq_right file,ite_eq_right pipe]) h.ax h.ram

theorem readOnly (call : Caller i a ret x) (fd : x.regs[6] = bump d.val)
    (slot : slotNumber x.ram i d = k.val+1) (file : ofKind x.ram k.val = 1)
    (deny : accessBits x.ram k = 0) : Cert 31 x (Quick x a ret ebadf) := by
  have c := dispatch call fd slot
  rw [file] at c
  refine c.bind (m := 6) ?_
  intro y h
  have fr : Frame belowBuffer x.ram y.ram := by rw [h.ram]; exact metadata x call.area
  have deny' : accessBits y.ram k = 0 := by
    have eq : accessBits y.ram k = accessBits x.ram k :=
      congrArg (fun v : BitVec 8 => v &&& 3) (rowFrame fr k 12 8 (by decide))
    exact eq.trans deny
  refine (checkMode (x := y) (k := k) (by rw [h.pc,file]; rfl) h.ptr).bind (m := 4) ?_
  intro z q
  exact (h.held.branch q).quick call (q.pc.trans (ite_eq_left deny')) (by rw [q.regs,h.ax])
    (q.ram.trans h.ram)

end Kernel.Proofs.Direct.SlotModel.DwordCompare.Write
