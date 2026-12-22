import Kernel.Proofs.UserAllocRunBrkEntry

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc.Brk
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.UserAlloc (kept BrkBounds brkCur brkStart)
open Kernel.Proofs.Direct.ProcessRun (entryAddr)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

structure Result (s : Fin 16) (x : View) (v : Addr) (m : Ram) : Prop where
  frame : Frame (kept s) x.ram m
  image : UserState.Image x.ram → UserState.Image m
  bounds : BrkBounds m s
  start : brkStart m s = brkStart x.ram s
  cur : brkCur m s = v

structure Exit (s : Fin 16) (x : View) (v : Addr) (y : View) : Prop where
  pc : y.pc = 0x201179
  sp : y.regs[4] = 0x123fee0
  value : y.regs[0] = v
  saves : Frame (Window 0x123fee8 56) (stack x) y.ram
  result : Result s x v y.ram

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
  result : Result s x v y.ram

variable {s : Fin 16} {x y : View} {v : Addr}

theorem Exit.load (h : Exit s x v y) (a : Addr)
    (lo : 0x123fee8 ≤ a.toNat) (hi : a.toNat + 8 ≤ 0x123ff20) :
    memLoad y.ram a 64 = memLoad (stack x) a 64 :=
  h.saves.load ⟨by omega,by omega,fun _ l u => ⟨by omega,by omega⟩⟩

theorem Exit.words (h : Exit s x v y) (ret : memLoad x.ram 0x123ff18 64 = 0x200cae) :
    memLoad y.ram 0x123fee8#64 64 = x.regs[3] ∧
    memLoad y.ram 0x123fef0#64 64 = x.regs[12] ∧
    memLoad y.ram 0x123fef8#64 64 = x.regs[13] ∧
    memLoad y.ram 0x123ff00#64 64 = x.regs[14] ∧
    memLoad y.ram 0x123ff08#64 64 = x.regs[15] ∧
    memLoad y.ram 0x123ff10#64 64 = x.regs[5] ∧
    memLoad y.ram 0x123ff18#64 64 = 0x200cae := by
  rw [h.load 0x123fee8#64 (by decide) (by decide),h.load 0x123fef0#64 (by decide) (by decide),
    h.load 0x123fef8#64 (by decide) (by decide),h.load 0x123ff00#64 (by decide) (by decide),
    h.load 0x123ff08#64 (by decide) (by decide),h.load 0x123ff10#64 (by decide) (by decide),
    h.load 0x123ff18#64 (by decide) (by decide)]
  have fetch : memLoad x.ram 0x123ff18#64 64 = 0x200cae := ret
  direct_readback [stack,fetch]

theorem restore (h : Exit s x v y) (ret : memLoad x.ram 0x123ff18 64 = 0x200cae) :
    Cert 8 y (Returned s x v) := by
  obtain ⟨bx,r12,r13,r14,r15,bp,ra⟩ := h.words ret
  have rsp : y.regs[4] = 0x123fee0#64 := h.sp
  apply Cert.atPc h.pc
  slot_step ip201179 with [rsp]
  slot_step ip20117d with [bx]
  · exact (stack8 (by decide) (by decide)).mono fun _ => Workspace.input
  slot_step ip20117e with [r12]
  · exact (stack8 (by decide) (by decide)).mono fun _ => Workspace.input
  slot_step ip201180 with [r13]
  · exact (stack8 (by decide) (by decide)).mono fun _ => Workspace.input
  slot_step ip201182 with [r14]
  · exact (stack8 (by decide) (by decide)).mono fun _ => Workspace.input
  slot_step ip201184 with [r15]
  · exact (stack8 (by decide) (by decide)).mono fun _ => Workspace.input
  slot_step ip201186 with [bp]
  · exact (stack8 (by decide) (by decide)).mono fun _ => Workspace.input
  refine Cert.retTo ip201187 0x200cae (by decide) rfl ?_ ?_ ?_
  · simpa [View.sp,View.reg] using (stack8 (p := 0x123ff18#64) (by decide)
      (by decide)).mono (Q := Inputs) (fun _ => Workspace.input)
  · simpa [View.sp,View.reg] using ra
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_,h.result⟩
  · simp [View.put,View.sp,View.reg]
  · simpa [View.put] using h.value
  all_goals simp [View.put]

theorem reject (h : Entered s x 0x201153 y) (b : BrkBounds x.ram s) :
    Cert 2 y (Exit s x (brkCur x.ram s)) := by
  have effect : Unmap.EffectOn s x.ram y.ram := by
    rw [h.ram]
    exact Unmap.EffectOn.scratch (stack_scratch x)
  apply Cert.atPc h.rip
  slot_step ip201153 with [h.proc,h.cur]
  · exact fieldInput s (off := 0x2f0) (by decide)
  refine Cert.jump ip20115a 0x201179 (by decide +kernel) (by decide) rfl ?_
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,effect.kept,effect.image,effect.brk b,h.start,h.cur⟩
  · simpa using h.sp
  · simp
  · rw [h.ram]
    exact .refl _

theorem refused (ip : x.pc = 0x201090) (arg : x.regs[7] = entryAddr s)
    (sp : x.regs[4] = 0x123ff18) (ret : memLoad x.ram 0x123ff18 64 = 0x200cae)
    (b : BrkBounds x.ram s) (bad : ¬ allowed s x) :
    Cert (guardCost x + 10) x (Returned s x (brkCur x.ram s)) := by
  have guards := check ip arg sp
  rw [ite_eq_right bad] at guards
  exact guards.bind fun _ h => (reject h b).bind (m := 8) fun _ p => restore p ret

end Kernel.Proofs.Direct.SlotModel.UserAlloc.Brk
