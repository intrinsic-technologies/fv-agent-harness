import Kernel.Proofs.FlowCertAdminSites
import Kernel.Proofs.Loop

namespace Kernel.Proofs.Direct.FlowCert
open X86 X86.Helpers X86.Machine X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

structure CountedTail (reg : Fin 32) (i limit : Nat) (back exit : Addr) (x y : View) : Prop where
  pc : y.pc = if i = limit then exit else back
  keep : KeepsRegs [reg.val] x.regs y.regs
  index : y.regs[reg] = bump i
  flags : y.flags = (cmpSpec (bump i) (bump limit)).store x.flags
  ram : y.ram = x.ram

end Kernel.Proofs.Direct.FlowCert
