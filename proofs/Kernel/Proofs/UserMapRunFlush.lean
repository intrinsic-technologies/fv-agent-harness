import Kernel.Proofs.UserMapRunReset
import Kernel.Proofs.UserMapRunCmp
import Kernel.Proofs.UserMapRunJmp

namespace Kernel.Proofs.Direct.UserMap
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

theorem ip205695 : Site 0x205695 (Form.jcc 5 0xd) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip205697 : Site 0x205697 (Form.load64 0x48 7 (.base 7 (.d32 0x2d8))) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide)
    rfl rfl, Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20569e : Site 0x20569e (Form.pop 0x5d) :=
  ⟨Form.pop_ok _ (by decide), Form.pop_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2056a4 : Site 0x2056a4 (Form.pop 0x5d) :=
  ⟨Form.pop_ok _ (by decide), Form.pop_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2056a5 : Site 0x2056a5 Form.ret :=
  ⟨Form.ret_ok, Form.ret_local, by decide +kernel, by intro s t; rfl⟩

def current (m : Ram) (s : Fin 16) : Bool :=
  memLoad m 0x20d1f0 32 == (bump s.val).setWidth 32

def cr3Addr (s : Fin 16) := Transport.proc KernelLinkMap.pinned s + 0x2d8#64

theorem cr3_nat : ∀ s : Fin 16, (cr3Addr s).toNat = 0x20d210 + 912*s.val + 0x2d8 :=
  by decide +kernel

structure UnmapCaller (s : Fin 16) (bp ret : Addr) (x : View) : Prop extends UnmapEntry s bp x where
  head : Head s x.ram
  target : ret.toNat < 2^30
  fetch : memLoad x.ram (bp+8) 64 = ret
  rootField : current x.ram s → memLoad x.ram (cr3Addr s) 64 = c6iMetalLayout.slotPml4 s

structure ExitAt (s : Fin 16) (bp : Addr) (x y : View) : Prop where
  pc : y.pc = if current x.ram s then 0x205697 else 0x2056a4
  sp : y.regs[4] = bp
  regs : KeepsRegs [0,1,2,4,5,6,8] x.regs y.regs
  saved : WordAt y.ram bp x.regs[5]
  count : WordAt y.ram (countAddr s) 0
  installed : SlotInit.Installed s y.ram
  frame : Frame (outsideReset s bp) x.ram y.ram

variable {s : Fin 16} {bp ret : Addr} {x y : View}

theorem current_input : Inside Inputs 0x20d1f0 4 := by direct_bounds

theorem UnmapCaller.cur (h : UnmapCaller s bp ret x) :
    Inside (outsideReset s bp) 0x20d1f0 4 := by
  have := h.lo
  have := (SlotInit.bounds s 3 (by decide)).1
  have := count_nat s
  refine ⟨by decide,by decide,?_⟩
  intro p l u
  simp only [BitVec.reduceToNat] at l u
  unfold outsideReset leaves Window
  omega

theorem UnmapCaller.cr3 (h : UnmapCaller s bp ret x) :
    Inside (outsideReset s bp) (cr3Addr s) 8 := by
  have := h.lo
  have := (SlotInit.bounds s 3 (by decide)).1
  have := count_nat s
  have := cr3_nat s
  refine ⟨by omega,by omega,?_⟩
  intro p l u
  unfold outsideReset leaves Window
  omega

theorem UnmapCaller.stackRet (h : UnmapCaller s bp ret x) :
    Inside (outsideReset s bp) (bp+8) 8 := by
  have := h.lo
  have := h.hi
  have := (SlotInit.bounds s 3 (by decide)).1
  have := count_nat s
  exact Inside.plus (k := 8) (by omega) (by omega) fun p l u => by
    unfold outsideReset leaves Window
    omega

theorem choose_exit (h : UnmapCaller s bp ret x) (c : Reset s bp x y) :
    Cert 2 y (ExitAt s bp x) := by
  have old : memLoad y.ram 0x20d1f0#64 32 = memLoad x.ram 0x20d1f0 32 :=
    c.frame.load h.cur
  apply Cert.atPc c.pc
  refine Cert.issue ip20568f rfl ?_ fun _ => ?_
  · exact current_input
  · change Cert 1 ⟨0x205695,y.regs,(cmpSpec (memLoad y.ram 0x20d1f0#64 32)
        (y.regs[0].setWidth 32)).store y.flags,y.ram⟩ _
    direct_jcc ip205695 to 0x2056a4 else 0x205697
    apply Cert.done
    refine ⟨?_,c.sp,c.regs,c.saved,c.count,c.installed h.head,c.frame⟩
    have nb (a b : BitVec 32) : condHolds 5#4 (cmpSpec a b) = !(a == b) := neq_branch a b
    simp only [old,c.slot,nb,current]
    have flip (b : Bool) : (if !b then 0x2056a4#64 else 0x205697#64) =
        (if b then 0x205697 else 0x2056a4) := by cases b <;> rfl
    exact flip _

theorem unmap_to_exit (h : UnmapCaller s bp ret x) : Cert 131094 x (ExitAt s bp x) :=
  (unmap_reset h.toUnmapEntry).bind (m := 2) fun _ c => choose_exit h c

end Kernel.Proofs.Direct.UserMap
