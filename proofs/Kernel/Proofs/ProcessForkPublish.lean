import Kernel.Proofs.ProcessForkChild
import Kernel.Proofs.FamilyForkTamePid

namespace Kernel.Proofs.Direct.ProcessFiles
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct.ProcessRun
open Kernel.Proofs.Direct.NetRun (pidOf pidCounter)
open Kernel.Proofs.Direct.SlotModel.ProcessRun (CopySource)
open Kernel.Proofs.Direct.SlotModel.ProcessRun.Family (ForkPoint StageReply PidEffect SuccessTameTick)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {s : TraceStates} {k t d initial : Nat}
  {p c q : Fin 16} {rs : Regs} {z : View}

theorem publicationSlot (step : PidEffect c initial x y)
    (free : field x q lm.procStateOff = 0) (live : Transport.live lm y q) : q = c := by
  cases step with
  | kept _ same | increment same _ _ _ _ _ =>
    exact (free_not_live free (live_before (same q).1 live)).elim
  | publish _ store _ _ _ _ _ =>
    apply Classical.byContradiction
    intro ne
    exact free_not_live free (store.other (by decide) (Ne.symm ne) live).1

end Kernel.Proofs.Direct.ProcessFiles
