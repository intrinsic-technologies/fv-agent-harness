import Kernel.Proofs.ProcessPipeCall

namespace Kernel.Proofs.Direct.ProcessPipeCall
open Kernel.Spec.Guarantees
set_option autoImplicit false

structure Arguments (s : TraceStates) (j : Nat) (x : View) : Prop where
  fd : x.regs[6] = (s j).cpu.GPR[7]
  ptr : x.regs[2] = (s j).cpu.GPR[6]
  len : x.regs[1] = (s j).cpu.GPR[2]

end Kernel.Proofs.Direct.ProcessPipeCall
