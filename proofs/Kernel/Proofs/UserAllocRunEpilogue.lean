import Kernel.Proofs.UserAllocRunSlotCalls
import Kernel.Proofs.UserAllocRunLeaf

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc.Unmap
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.UserAlloc.Unmap (stack stack_frame)
open Kernel.Proofs.Direct.UserAlloc (kept brkArea BrkBounds)
open Kernel.Proofs.Direct.UserMap (leaves count_nat)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def safe (s : Fin 16) (p : Addr) := ¬ Window 0x123fe18 256 p ∧ outside s p

structure EffectOn (s : Fin 16) (m n : Ram) : Prop where
  frame : Frame (safe s) m n
  image : UserState.Image m → UserState.Image n

structure Epilogue (s : Fin 16) (x : View) (pc : Addr) (y : View) : Prop where
  rip : y.pc = pc
  sp : y.regs[4] = 0x123fef0
  r12 : y.regs[12] = x.regs[12]
  r13 : y.regs[13] = x.regs[13]
  words : Frame (Window 0x123fef8 40) (stack x) y.ram
  effect : EffectOn s x.ram y.ram

structure Returned (s : Fin 16) (x : View) (v : Addr) (y : View) : Prop where
  pc : y.pc = 0x200cae
  sp : y.regs[4] = 0x123ff20
  value : y.regs[0] = v
  bx : y.regs[3] = x.regs[3]
  bp : y.regs[5] = x.regs[5]
  r12 : y.regs[12] = x.regs[12]
  r13 : y.regs[13] = x.regs[13]
  r14 : y.regs[14] = x.regs[14]
  r15 : y.regs[15] = x.regs[15]
  effect : EffectOn s x.ram y.ram

variable {s : Fin 16} {x y : View} {m n : Ram} {pc v : Addr}

theorem EffectOn.scratch (h : Frame (fun p => ¬ Window 0x123fe18 256 p) m n) :
    EffectOn s m n := by
  refine ⟨h.mono fun _ hp => hp.1,fun img => img.frame (h.mono ?_)⟩
  intro p hp
  unfold UserState.Protected BootPT.area Descriptors.Area at hp
  unfold Window
  omega

theorem EffectOn.kept (h : EffectOn s m n) : Frame (kept s) m n :=
  h.frame.mono fun _ hp => ⟨hp.1,outside_kept s hp⟩

theorem EffectOn.brk (h : EffectOn s m n) (b : BrkBounds m s) : BrkBounds n s := by
  apply b.frame
  apply h.frame.mono
  intro p hp
  have cnt := count_nat s
  have tbl := (BootPT.slot_bounds s).1
  have base := (SlotMap.table_geometry s (p := 3) (by decide)).1
  unfold safe outside leaves Window
  unfold brkArea Window at hp
  omega

theorem Epilogue.load (h : Epilogue s x pc y) (a : Addr) (lo : 0x123fef8 ≤ a.toNat)
    (hi : a.toNat+8 ≤ 0x123ff20) : memLoad y.ram a 64 = memLoad (stack x) a 64 :=
  h.words.load ⟨by omega,by omega,fun _ l u => ⟨by omega,by omega⟩⟩

theorem Epilogue.wordsAt (h : Epilogue s x pc y) (ret : memLoad x.ram 0x123ff18 64 = 0x200cae) :
    memLoad y.ram 0x123fef8#64 64 = x.regs[3] ∧
    memLoad y.ram 0x123ff00#64 64 = x.regs[14] ∧
    memLoad y.ram 0x123ff08#64 64 = x.regs[15] ∧
    memLoad y.ram 0x123ff10#64 64 = x.regs[5] ∧
    memLoad y.ram 0x123ff18#64 64 = 0x200cae := by
  rw [h.load 0x123fef8#64 (by decide) (by decide),h.load 0x123ff00#64 (by decide) (by decide),
    h.load 0x123ff08#64 (by decide) (by decide),h.load 0x123ff10#64 (by decide) (by decide),
    h.load 0x123ff18#64 (by decide) (by decide)]
  have fetch : memLoad x.ram 0x123ff18#64 64 = 0x200cae := ret
  direct_readback [stack,fetch]

theorem restore (h : Epilogue s x 0x20bb31 y) (ret : memLoad x.ram 0x123ff18 64 = 0x200cae)
    (result : y.regs[0] = v) : Cert 6 y (Returned s x v) := by
  obtain ⟨bx,r14,r15,bp,ra⟩ := h.wordsAt ret
  have rsp : y.regs[4] = 0x123fef0#64 := h.sp
  apply Cert.atPc h.rip
  slot_step ip20bb31 with [rsp]
  slot_step ip20bb35 with [bx]
  · exact (stack8 (by decide) (by decide)).mono fun _ => Workspace.input
  slot_step ip20bb36 with [r14]
  · exact (stack8 (by decide) (by decide)).mono fun _ => Workspace.input
  slot_step ip20bb38 with [r15]
  · exact (stack8 (by decide) (by decide)).mono fun _ => Workspace.input
  slot_step ip20bb3a with [bp]
  · exact (stack8 (by decide) (by decide)).mono fun _ => Workspace.input
  refine Cert.retTo ip20bb3b 0x200cae (by decide) rfl ?_ ?_ ?_
  · simpa [View.sp,View.reg] using (stack8 (p := 0x123ff18#64) (by decide)
      (by decide)).mono (Q := Inputs) (fun _ => Workspace.input)
  · simpa [View.sp,View.reg] using ra
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_,h.effect⟩
  · simp [View.put,View.sp,View.reg]
  · simpa [View.put] using result
  · simp [View.put]
  · simp [View.put]
  · simpa [View.put] using h.r12
  · simpa [View.put] using h.r13
  · simp [View.put]
  · simp [View.put]

theorem success (h : Epilogue s x 0x20bb2f y) (ret : memLoad x.ram 0x123ff18 64 = 0x200cae) :
    Cert 7 y (Returned s x 0) := by
  apply Cert.atPc h.rip
  slot_step ip20bb2f with []
  refine restore ⟨rfl,?_,?_,?_,h.words,h.effect⟩ ret ?_
  · simpa using h.sp
  · simpa using h.r12
  · simpa using h.r13
  · simp

theorem smallSuccess (h : Epilogue s x 0x20bacc y) (ret : memLoad x.ram 0x123ff18 64 = 0x200cae) :
    Cert 8 y (Returned s x 0) := by
  refine Cert.jump ip20bacc 0x20bb2f (by decide +kernel) (by decide) h.rip ?_
  exact success ⟨rfl,h.sp,h.r12,h.r13,h.words,h.effect⟩ ret

end Kernel.Proofs.Direct.SlotModel.UserAlloc.Unmap
