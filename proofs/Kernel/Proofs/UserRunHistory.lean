import Kernel.Proofs.UserRunAdvance
import Kernel.Proofs.RunNmiAtUser
import Kernel.Proofs.SlotModelTables
import Kernel.Proofs.PrepTablesUserInstrGdt

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.UserRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option pp.structureInstances false

variable {I : Invariant} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k : Nat} {a b c d z : PlatformState} {i : Fin 16} {o r : StepObs}

theorem Transition.tables (h : Transition w e sig b k c i d o)
    (atK : RunSecurity.At I w e sig b k c) : TableFrame c d := by
  obtain ⟨t,ret,eq⟩ := h.retirement
  have state : d = (complete e (raiseSignal (sig k) c) t).1 := congrArg Prod.fst eq
  rw [state]
  exact ret.tables atK

theorem TableFrame.userEnter (trip : RunNmi.UserRoundTrip i w e sig k c d z o r) :
    TableFrame c d :=
  .stable trip.arrival.world trip.arrival.stable

theorem TableFrame.userLeave (trip : RunNmi.UserRoundTrip i w e sig k c d z o r) :
    TableFrame d z :=
  .leave trip.arrival.world (.userEnter trip) trip.trip

end Kernel.Proofs.Direct.UserRun
