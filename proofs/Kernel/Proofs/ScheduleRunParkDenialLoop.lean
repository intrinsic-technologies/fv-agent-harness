import Kernel.Proofs.ScheduleRunParkDenialRank
import Kernel.Proofs.ScheduleRunParkDenialAdvance

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Assembly.Slice (StrongTick StrongCosted strongAfter familyPoll ScanStop)
open NetRun.DenialVisit (Waiting Answer AnswerFrom Transfer)
open BootPair (VisitAt)
open SlotModel.Schedule (roundSlot stateWord AtPop)
open SlotModel.SysTransition (slotNum procWord)
open SlotModel.FaultDispatch (IdleControl)
open SlotModel.FaultDispatch.PrepCleanup (RootRich)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 420000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y a base : PlatformState} {k l j n first m : Nat} {v : Fin 16} {ret : Addr}
  {u : Option (Fin 16)} {idle flag : Bool}

theorem ParkEntry.waitingOfAnswer (p : ParkEntry w e sig b u ret idle first n flag k x)
    (ans : Answer x v) : Waiting (traceWith e sig b k) v := by
  rw [p.facts.actual]
  apply ans.2
  intro use
  have bad := p.facts.ready.core.priv.symm.trans use.1
  contradiction

end Kernel.Proofs.Direct.RunGuardCold
