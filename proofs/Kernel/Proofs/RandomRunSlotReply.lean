import Kernel.Proofs.RandomRunSlotCopy

namespace Kernel.Proofs.Direct.SlotModel.RandomRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Direct.RandomRun (Returned Answer capped fault park protectedByReturn deniedAnswer)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

structure Reply (i : Fin 16) (x y : View) : Prop extends Returned x y where
  result : y.regs[0] = fault ∨ y.regs[0] = bump (capped (SysTransition.saved x 0x250))
  active : y.regs[0] ≠ park
  frame : Frame (protectedByReturn i (capped (SysTransition.saved x 0x250))) x.ram y.ram

variable {i : Fin 16} {x y z : View}

end Kernel.Proofs.Direct.SlotModel.RandomRun
