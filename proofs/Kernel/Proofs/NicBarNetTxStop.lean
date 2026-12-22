import Kernel.Proofs.Loop

namespace Kernel.Proofs.Direct.NetRun.Stop
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {x : View}

def runStack (x : View) : Ram :=
  memStore (memStore (memStore x.ram 0x123fed0 x.regs[5]) 0x123fec8 x.regs[3])
    0x123fec0 x.regs[0]

structure RunPushed (x y : View) : Prop where
  pc : y.pc = 0x209426
  sp : y.regs[4] = 0x123fec0
  arg : y.regs[7] = 1
  bp : y.regs[5] = 0x123fed0
  bx : y.regs[3] = x.regs[3]
  ram : y.ram = runStack x

variable {y : View} {r : Regs}

structure RunSaved (r : Regs) (m : Ram) : Prop where
  bx : memLoad m 0x123fec8 64 = r[3]
  bp : memLoad m 0x123fed0 64 = r[5]
  ret : memLoad m 0x123fed8 64 = 0x209667

theorem runSaved (ret : memLoad x.ram 0x123fed8 64 = 0x209667) :
    RunSaved x.regs (memStore (runStack x) 0x62a9d8 0#32) := by
  constructor <;> direct_readback [runStack]
  exact ret

structure Popped (r : Regs) (pc sp : Addr) (y z : View) : Prop where
  pc : z.pc = pc
  sp : z.regs[4] = sp
  bx : z.regs[3] = r[3]
  bp : z.regs[5] = r[5]
  ram : z.ram = y.ram

variable {bp : Addr}

end Kernel.Proofs.Direct.NetRun.Stop
