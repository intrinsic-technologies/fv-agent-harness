import Kernel.Proofs.VisitClockCallPlan
import Kernel.Proofs.NanoTimeReceipt
import Kernel.Proofs.NanoTimeReselect

namespace Kernel.Proofs.Direct.SlotModel.ProcessClock
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SysTransition (fetchedFlags sanitize returnFlags savedRegs savedRegs_get)
open Kernel.Proofs.Direct.Schedule (procTF Logged)
open Kernel.Proofs.Direct.ProcessRun (field lm)
open Kernel.Proofs.Direct.RunGuardCold.Fresh (FreshKeep)
open Kernel.Proofs.Direct.SlotModel.SysTransition (AnswerWords FastResult ExitRecord procWord)
open Kernel.Proofs.Direct.SlotModel.NanoTime.Sys (Receipt)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z : PlatformState} {j n k l t : Nat} {i : Fin 16} {ip r ret f : Addr}

theorem receiptFrame {m : Nat} {u v : Ram} (tree : UserState.Tree u i)
    (kept : NanoTime.Sys.PreservedSlot i u v)
    (saved : Receipt e sig b j m k i u r) : Receipt e sig b j m k i v r := by
  cases saved with
  | invalid bad frame => exact .invalid bad (frame.trans kept.slot)
  | fault id bad frame => exact .fault id bad (frame.trans kept.slot)
  | ok id good lo hi event data => exact .ok id good lo hi event (kept.bytes tree data)

end Kernel.Proofs.Direct.SlotModel.ProcessClock
