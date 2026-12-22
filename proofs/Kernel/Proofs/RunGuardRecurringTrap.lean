import Kernel.Proofs.RunGuardRecurring
import Kernel.Proofs.AssemblySliceCostRelease
import Kernel.Proofs.UserFaultRegistration
import Kernel.Proofs.RunServiceGuarded
import Kernel.Proofs.KeyAfterTrapLanding

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Assembly (Here Device)
open Assembly.Slice (LaterUser CheckedTick Costed)
open SlotModel
open SlotModel.TrapLanding (UserStep GuardedUser normalize_raise)
open SlotModel.FaultDispatch (AtProc landingQuiet)
open UserFault (Hardware index)
open RunService (Registration GuardedCpu)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {k : Nat} {i : Fin 16} {o : StepObs}

theorem trapNic (hw : valid w) (step : UserStep w e sig k x y o) :
    EgressRun.NicFrame w e sig k x := by
  rcases step with hit | ⟨shade,edge,hit⟩
  · exact .trap hw hit
  obtain ⟨t,bus,_⟩ := retired_iff.mp edge
  have fr := (EgressRun.NicFrame.trap hw hit).bus bus
  rw [normalize_raise] at bus
  exact ⟨_,((shade.raise _).bus bus).ram,fr⟩

theorem trapService (hw : valid w) (step : GuardedUser w e sig k x y o) :
    GuardedCpu w e sig k x y o :=
  ⟨landingQuiet step.1,trapNic hw step.1,step.2.cpu,step.2.skip.flag⟩

structure TrapExit (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (k : Nat) (x y : PlatformState) (i : Fin 16) (v : Int)
    (hv : Hardware v) (l : Nat) (d : PlatformState) : Prop where
  proc : AtProc w e sig k x y i v hv l d
  history : ∃ j c, Span e sig (TrapLanding.ControlledUser w e sig) (k+1) y j c ∧
    k+1+TrapLanding.cost v ≤ j ∧ TrapLanding.Dispatched w e i v y c ∧
    Span e sig (fun t a z obs => Trap.ProtectedStep w e sig t a z obs ∧ RunControl a) j c l d ∧
    j+FaultDispatch.steps (index v hv) ≤ l ∧ FaultDispatch.ExitReached w e i (index v hv) c d
  covered : CoveredPrefix e sig b l
  actual : traceWith e sig b l = d
  device : Device w e sig b l d
  registered : Registration e sig b l d

end Kernel.Proofs.Direct.RunGuardCold
