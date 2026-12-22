import Kernel.Proofs.NanoTimeSlot

namespace Kernel.Proofs.Direct.SlotModel.NanoTime.Sys
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {s : Addr} {x y : View} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {i : Nat} {b₀ b : PlatformState}

def stamped (y : View) (tick : Addr) : View :=
  ⟨0x2074f2,ClockRead.stamp y.regs tick,y.flags,y.ram⟩

theorem afterStamp (stack : Direct.NanoTime.Sys.Stack s) (h : Direct.NanoTime.Sys.Entered s x y)
    (nz : Direct.NanoTime.mhz x.ram ≠ 0) (tick : Addr) :
    Cert (29 + Direct.NanoTime.Sys.extra x) (stamped y tick)
      (Direct.NanoTime.Sys.AtCopy s x tick) := by
  have input : Inside Inputs s 8 := (Stack.low stack).mono fun _ => Workspace.input
  have fetch : memLoad y.ram s 64 = 0x206dcc := by
    rw [h.ram,Direct.NanoTime.Sys.atReadRam,word64_at]
    rfl
  let n := Direct.NanoTime.Sys.extra x
  rw [show 29 + Direct.NanoTime.Sys.extra x = 3 + (8 + (7 + (6 + (n + 5)))) by unfold n; omega]
  apply (NanoTime.readReturn h.sp input (by decide) fetch tick).bind (m := 8 + (7 + (6 + (n + 5))))
  intro a ra
  have keep := Direct.NanoTime.Sys.held h ra
  have boot : Direct.NanoTime.boot a.ram = Direct.NanoTime.boot x.ram := by
    rw [keep.ram]; exact (Direct.NanoTime.Sys.globals stack x).1
  have freq : Direct.NanoTime.mhz a.ram = Direct.NanoTime.mhz x.ram := by
    rw [keep.ram]; exact (Direct.NanoTime.Sys.globals stack x).2
  apply (NanoTime.convert NanoTime.inlined ra.pc ra.ax boot freq nz).bind (m := 7 + (6 + (n + 5)))
  intro c converted
  apply (splitTime keep converted).bind (m := 6 + (n + 5))
  intro d parts
  apply (store stack parts).bind (m := n + 5)
  intro f saved
  exact (adjust stack saved).bind fun _ real => call_copy stack real

end Kernel.Proofs.Direct.SlotModel.NanoTime.Sys
