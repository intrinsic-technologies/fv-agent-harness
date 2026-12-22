import Kernel.Proofs.UserMapRunTranslate

namespace Kernel.Proofs.Direct.UserMap
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

structure LiveTranslation (s : Fin 16) (va stack ret : Addr) (x z : View) : Prop where
  pc : z.pc = ret
  sp : z.regs[4] = stack+8
  regs : KeepsRegs [0,1,2,4,6,7,8,9] x.regs z.regs
  result : z.regs[0] = translatePA x.ram s va
  current : z.regs[0] = translatePA z.ram s va
  tree : UserState.Tree z.ram s
  layout : LayoutWords z.ram
  frame : Frame (fun p => Inputs p ∧ offStack stack p) x.ram z.ram

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Nat}
variable {b : PlatformState} {x y z : View} {s : Fin 16} {va sp ret : Addr}

end Kernel.Proofs.Direct.UserMap
