import Kernel.Proofs.ByteFrame
import Kernel.Proofs.Effects

namespace Kernel.Proofs.Direct.SlotModel.NanoTime.Sys
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {u : Fin 16} {s ret tick : Addr} {x y z : View} {n : Nat}
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Nat}
variable {b₀ b : PlatformState}

structure Fault (s : Addr) (z y : View) : Prop where
  pc : y.pc = 0x206e46
  sp : y.regs[4] = s+8
  ax : y.regs[0] = 0xfffffffffffffff2
  r12 : y.regs[12] = z.regs[12]
  r13 : y.regs[13] = z.regs[13]
  frame : Frame (fun p => ¬ Window (s-88).toNat 88 p) z.ram y.ram

def intact (s : Addr) (p : Addr) := Inputs p ∧ ¬ Window (s-88).toNat 152 p

end Kernel.Proofs.Direct.SlotModel.NanoTime.Sys
