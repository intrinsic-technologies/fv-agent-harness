import Kernel.Proofs.UserMapRunFlush
import Kernel.Proofs.UserStateLeaf

namespace Kernel.Proofs.Direct.UserMap
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

structure Unmapped (s : Fin 16) (bp ret : Addr) (x y : View) : Prop where
  pc : y.pc = if current x.ram s then 0x2074ec else ret
  sp : y.regs[4] = if current x.ram s then bp+8 else bp+16
  regs : KeepsRegs [0,1,2,4,6,7,8] x.regs y.regs
  root : current x.ram s → y.regs[7] = c6iMetalLayout.slotPml4 s
  fetch : memLoad y.ram (bp+8) 64 = ret
  count : WordAt y.ram (countAddr s) 0
  installed : SlotInit.Installed s y.ram
  frame : Frame (outsideReset s bp) x.ram y.ram

variable {s : Fin 16} {bp ret : Addr} {x y : View}

theorem UnmapCaller.saved (h : UnmapCaller s bp ret x) : Inside Inputs bp 8 := by
  have stack : Inside Workspace bp 8 := by simpa using h.stack.sub 0 8 (by decide)
  exact stack.mono fun _ => .inl

theorem UnmapCaller.returnWord (h : UnmapCaller s bp ret x) : Inside Inputs (bp+8) 8 :=
  (h.stack.sub 8 8 (by decide)).mono fun _ => .inl

theorem ExitAt.fetch (e : ExitAt s bp x y) (h : UnmapCaller s bp ret x) :
    memLoad y.ram (bp+8) 64 = ret := (e.frame.load h.stackRet).trans h.fetch

theorem cr3_input (s : Fin 16) :
    Inside Inputs (Transport.proc KernelLinkMap.pinned s + 0x2d8#64) 8 := by
  have eq := cr3_nat s
  unfold cr3Addr at eq
  refine ⟨by omega,by omega,fun p lo hi => .inl ?_⟩
  unfold Workspace
  omega

theorem inactive (h : UnmapCaller s bp ret x) (e : ExitAt s bp x y)
    (other : ¬ current x.ram s = true) : Cert 2 y (Unmapped s bp ret x) := by
  have pc := e.pc.trans (ite_eq_right other)
  have sp := e.sp
  have old := e.saved.read
  have get := e.fetch h
  apply Cert.atPc pc
  direct_step ip2056a4
  · rw [sp]; exact h.saved
  refine Cert.retTo ip2056a5 ret h.target rfl ?_ ?_ ?_
  · simpa [View.sp,View.reg,sp] using h.returnWord
  · simpa [View.sp,View.reg,sp] using get
  apply Cert.done
  refine ⟨(ite_eq_right other).symm,?_,?_,fun eq => (other eq).elim,get,e.count,e.installed,e.frame⟩
  · simp [View.put,View.sp,View.reg,sp,other,BitVec.add_assoc]
  · intro j hj free
    by_cases bp' : j = 5
    · subst j
      simp [View.put,sp,old]
    · simp at free
      simp (disch := omega) [View.put]
      exact e.regs j hj (by simp; omega)

theorem active (h : UnmapCaller s bp ret x) (e : ExitAt s bp x y)
    (same : current x.ram s = true) : Cert 3 y (Unmapped s bp ret x) := by
  have pc := e.pc.trans (ite_eq_left same)
  have sp := e.sp
  have old := e.saved.read
  have arg : y.regs[7] = Transport.proc KernelLinkMap.pinned s :=
    (e.regs 7 (by decide) (by decide)).trans h.proc
  have root : memLoad y.ram (Transport.proc KernelLinkMap.pinned s + 0x2d8#64) 64 =
      c6iMetalLayout.slotPml4 s := (e.frame.load h.cr3).trans (h.rootField same)
  apply Cert.atPc pc
  read_step ip205697 with [arg,root]
  · exact cr3_input s
  direct_step ip20569e
  · rw [sp]; exact h.saved
  direct_jump ip20569f to 0x2074ec
  apply Cert.done
  refine ⟨(ite_eq_left same).symm,?_,?_,?_,e.fetch h,e.count,e.installed,e.frame⟩
  · simp [sp,same]
  · intro j hj free
    by_cases bp' : j = 5
    · subst j
      simp [sp,old]
    · simp at free
      simp (disch := omega)
      exact e.regs j hj (by simp; omega)
  · intro _
    simp

theorem user_unmap_all (h : UnmapCaller s bp ret x) :
    Cert (131094 + if current x.ram s then 3 else 2) x (Unmapped s bp ret x) := by
  refine (unmap_to_exit h).bind fun y e => ?_
  by_cases same : current x.ram s = true
  · rw [ite_eq_left same]
    exact active h e same
  · rw [ite_eq_right same]
    exact inactive h e same

end Kernel.Proofs.Direct.UserMap
