import Kernel.Proofs.SysCallTxCompleteSites
import Kernel.Proofs.DwordCompareTxStack
import Kernel.Proofs.NanoTimeSlotCall

namespace Kernel.Proofs.Direct.SlotModel.NetRun.TxComplete
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

variable {z y : View}

def saved (z : View) : Ram :=
  memStore (memStore (memStore (memStore (memStore (memStore (memStore z.ram
    0x123ff10 z.regs[5]) 0x123ff08 z.regs[15]) 0x123ff00 z.regs[14]) 0x123fef8 z.regs[13])
    0x123fef0 z.regs[12]) 0x123fee8 z.regs[3]) 0x123fee0 z.regs[0]

theorem stack8 {a : Addr} (lo : 0x1220000 ≤ a.toNat) (hi : a.toNat + 8 ≤ 0x1240000) :
    Inside Workspace a 8 :=
  DwordCompare.Area.inside ⟨lo,hi⟩

theorem saved_frame (z : View) :
    Frame (fun p => ¬ Window 0x123fee0 56 p) z.ram (saved z) := by
  unfold saved
  repeat' first
    | exact Frame.refl _
    | (refine Frame.afterWrite _ _ _ ?_ (by decide) ?_
       case refine_2 => intro p hp lo hi; exact hp ⟨by simp at lo; omega,by simp at hi; omega⟩)

structure Framed (z y : View) : Prop where
  pc : y.pc = 0x2095ee
  sp : y.regs[4] = 0x123fee0
  bp : y.regs[5] = 0x123ff10
  keep : KeepsRegs [4,5] z.regs y.regs
  ram : y.ram = saved z

structure Pushed (z y : View) : Prop where
  pc : y.pc = 0x209605
  sp : y.regs[4] = 0x123fee0
  bp : y.regs[5] = 0x123ff10
  bx : y.regs[3] = z.regs[7]
  r12 : y.regs[12] = (memLoad z.ram 0x62a9e4#64 8).setWidth 64
  r13 : y.regs[13] = 0xf423f
  r15 : y.regs[15] = 0x1603000
  keep : KeepsRegs [3,4,5,12,13,15] z.regs y.regs
  ram : y.ram = saved z

theorem headAddr : (0x2095f7 : Addr) + 8 + (0x4213e5#32).signExtend 64 = 0x62a9e4#64 := by
  decide

theorem headInside : Inside Inputs (0x62a9e4#64) 1 :=
  ⟨by decide,by decide,fun p lo hi => Workspace.input (.inl ⟨by simp at lo; omega,by simp at hi; omega⟩)⟩

theorem site209605 : NanoTime.Invocation 0x209605 0x20960a :=
  ⟨0xffffd756,ip209605,by decide +kernel,by decide,by decide⟩

theorem site209627 : NanoTime.Invocation 0x209627 0x20962c :=
  ⟨0xffffd734,ip209627,by decide +kernel,by decide,by decide⟩

structure Poll (z y : View) : Prop where
  pc : y.pc = 0x209610
  sp : y.regs[4] = 0x123fee0
  bp : y.regs[5] = 0x123ff10
  bx : y.regs[3] = z.regs[7]
  r12 : y.regs[12] = (memLoad z.ram 0x62a9e4#64 8).setWidth 64
  r13 : y.regs[13] = 0xf423f
  r15 : y.regs[15] = 0x1603000
  start : ∃ tick, y.regs[14] =
    Direct.NanoTime.nanos (tick - Direct.NanoTime.boot z.ram) (Direct.NanoTime.mhz z.ram)
  frame : Frame (fun p => ¬ Window 0x123fec8 24 p) (saved z) y.ram

end Kernel.Proofs.Direct.SlotModel.NetRun.TxComplete
