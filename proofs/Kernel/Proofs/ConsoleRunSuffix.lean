import Kernel.Proofs.ConsoleRunOutput
import Kernel.Proofs.ConsoleRunReturn

namespace Kernel.Proofs.Direct.Console.Report
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {dest : Destination}
  {b₀ b : PlatformState} {i entry : Nat} {r : Regs}
  {report : List Uart.Write} {bytes : List UInt8}

theorem Restored.ofMatches {x y : View} (h : Restored r x) (mt : Matches x y) :
    Restored r y := by
  refine ⟨mt.pc.trans h.pc,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals rw [mt.regs]
  · exact h.sp
  · exact h.bx
  · exact h.bp
  · exact h.r12
  · exact h.r13
  · exact h.r14
  · exact h.r15

end Kernel.Proofs.Direct.Console.Report
