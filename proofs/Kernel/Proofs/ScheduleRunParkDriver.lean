import Kernel.Proofs.AssemblyPhysicalFamily
import Kernel.Proofs.ScheduleRunParkDenialLoop

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open NetRun.DenialVisit (AnswerFrom Transfer PhysicalTick PhysicalPlan AtCut)
open SlotModel.Schedule (roundSlot)
open SlotModel.SysTransition (procWord)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 520000

def PhysicalParkTick (H : Invariant) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) : Check := fun k a c o =>
  PhysicalTick H w e sig b k a c o ∧ ParkTick w e sig b k a c o

variable {H : Invariant} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {start k l first n : Nat} {u : Option (Fin 16)}
  {ret : Addr} {idle flag : Bool}

theorem ParkEntry.transferAnswer (p : ParkEntry w e sig b u ret idle first n flag k x)
    (order : start ≤ k) (le : k ≤ l) (act : traceWith e sig b l = y)
    (old : Transfer (traceWith e sig b) start k)
    (next : AnswerFrom (traceWith e sig b) k l y) :
    Transfer (traceWith e sig b) start l := by
  intro q call live
  have known := old q call (fun t lo hi => live t lo (Nat.le_trans hi le))
  rw [p.facts.actual] at known
  rw [act]
  exact next q (p.waitingOfAnswer known) fun t lo hi => live t (Nat.le_trans order lo) hi

end Kernel.Proofs.Direct.RunGuardCold
