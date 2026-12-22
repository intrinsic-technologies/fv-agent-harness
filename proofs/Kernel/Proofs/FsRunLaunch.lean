import Kernel.Proofs.FsRunReply
import Kernel.Proofs.ScheduleRunSource

namespace Kernel.Proofs.Direct.FsRun
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Proofs.KernelObjects.Ramfs Kernel.Proofs.KernelObjects.FdPipe
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
open X86 Kernel.Spec.Layout Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.Schedule (Popped Restored flagsRam)
open Kernel.Proofs.Direct.Schedule.UserReturn (Entered)
open scoped X86.Machine.Hardware

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {i : Fin 16} {j k n : Nat} {on : Bool} {ip sp ret : Addr}
  {a b c d : PlatformState} {x y z : View}

theorem TableBytes.popped (rest : Restored i ret x y) (pop : Popped (flagsRam y.ram) z) :
    Frame TableBytes x.ram z.ram := by
  rw [pop.ram,flagsRam]
  refine Frame.afterWrite _ _ _ (rest.frame.mono fun _ hp => hp.restore i) (by decide) ?_
  intro q h lo _
  have := h.records.2
  change 0x123ffe8 ≤ q.toNat at lo
  omega

end Kernel.Proofs.Direct.FsRun
