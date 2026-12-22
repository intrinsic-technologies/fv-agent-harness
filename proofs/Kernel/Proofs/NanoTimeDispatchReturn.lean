import Kernel.Proofs.NanoTimeDispatchPlan
import Kernel.Proofs.NanoTimeSysActual

namespace Kernel.Proofs.Direct.SlotModel.NanoTime.Sys
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {s ret tick : Addr} {u : Fin 16} {x y z : View}
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Nat}
variable {b : PlatformState}

structure Exit (ret value : Addr) (x y : View) : Prop where
  pc : y.pc = ret
  sp : y.regs[4] = x.regs[4]+8
  ax : y.regs[0] = value
  bx : y.regs[3] = x.regs[3]
  bp : y.regs[5] = x.regs[5]
  r12 : y.regs[12] = x.regs[12]
  r13 : y.regs[13] = x.regs[13]
  r14 : y.regs[14] = x.regs[14]
  r15 : y.regs[15] = x.regs[15]

theorem Selected.words (sel : Selected u s ret x y)
    (source : Direct.NanoTime.Sys.CopyInput s ret y tick z) :
    Direct.NanoTime.Sys.Words s ret x z.ram :=
  ⟨source.words.bx.trans (sel.regs 3 (by decide) (by decide)),
   source.words.r14.trans (sel.regs 14 (by decide) (by decide)),
   source.words.r15.trans (sel.regs 15 (by decide) (by decide)),
   source.words.bp.trans (sel.regs 5 (by decide) (by decide)),source.words.fetch⟩

end Kernel.Proofs.Direct.SlotModel.NanoTime.Sys
