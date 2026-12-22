import Kernel.Proofs.ScheduleRunParkDenialCarry

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Assembly.Slice (StrongTick StrongCosted strongAfter familyPoll ScanStop)
open NetRun.DenialVisit (Waiting Answer AnswerFrom Transfer)
open BootPair (VisitAt)
open SlotModel.Schedule (roundSlot retryWrite wakeRam Rechecked retryCheckCost stateWord)
open SlotModel.SysTransition (procWord)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y a z : PlatformState} {u : Option (Fin 16)} {ret : Addr}
  {k j l m first n : Nat} {idle flag : Bool}

def WaitingCut (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b x : PlatformState) (n : Nat) : Resume.Post := fun l y =>
  ParkCut w e sig b x (ParkNext w e sig b x n) l y ∧ KeepsWaiting x y ∧ y.cpu.CPL = 0

end Kernel.Proofs.Direct.RunGuardCold
