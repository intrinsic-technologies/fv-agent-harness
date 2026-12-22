import Kernel.Proofs.FamilyVectorIOWriteEnter
import Kernel.Proofs.FamilyVectorIOEnter
import Kernel.Proofs.FamilyVectorIOCopy

namespace Kernel.Proofs.Direct.SlotModel.VectorIO.Writev
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 400000

variable {t ret : Addr} {x y : View}

structure AtCopy (t : Addr) (x y : View) : Prop where
  pc : y.pc = 0x205970
  sp : y.regs[4] = t+56
  bp : y.regs[5] = t+368
  cnt : y.regs[3] = x.regs[1]
  proc : y.regs[15] = x.regs[7]
  procArg : y.regs[7] = x.regs[7]
  len : y.regs[1] = x.regs[1] <<< 4
  dst : y.regs[6] = t+64
  src : y.regs[2] = x.regs[2]
  r12 : y.regs[12] = einval
  mem : y.ram = memStore (memStore (UserCopy.saved (t+328) x) (t+320) x.regs[6]) (t+56) (0x2029ff : Addr)

end Kernel.Proofs.Direct.SlotModel.VectorIO.Writev
