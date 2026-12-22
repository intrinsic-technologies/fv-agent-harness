import Kernel.Proofs.Loop
import Kernel.Proofs.SlotModelWrites

namespace Kernel.Proofs.Direct.SlotModel.NetRun.TxComplete
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {x u : View}

theorem tailAddr : (0x209680 : Addr) + 7 + (0x42135d#32).signExtend 64 = 0x62a9e4#64 := by
  decide

theorem headStore : Inside Workspace (0x62a9e4#64) 2 :=
  ⟨by decide,by decide,fun p lo hi => .inl ⟨by simp at lo; omega,by simp at hi; omega⟩⟩

structure Epi (x y : View) : Prop where
  pc : y.pc = 0x200cae
  sp : y.regs[4] = 0x123ff20
  ax : y.regs[0] = x.regs[3]
  bx : y.regs[3] = memLoad x.ram 0x123fee8 64
  r12 : y.regs[12] = memLoad x.ram 0x123fef0 64
  r13 : y.regs[13] = memLoad x.ram 0x123fef8 64
  r14 : y.regs[14] = memLoad x.ram 0x123ff00 64
  r15 : y.regs[15] = memLoad x.ram 0x123ff08 64
  bp : y.regs[5] = memLoad x.ram 0x123ff10 64
  keep : KeepsRegs [0,3,4,5,12,13,14,15] x.regs y.regs
  ram : y.ram = x.ram

structure Cut (x y : View) : Prop where
  pc : y.pc = 0x209420
  sp : y.regs[4] = 0x123fed8
  di : y.regs[7] = 1
  keep : KeepsRegs [4,7] x.regs y.regs
  ram : y.ram = memStore x.ram 0x123fed8 (0x209667 : Addr)

end Kernel.Proofs.Direct.SlotModel.NetRun.TxComplete
