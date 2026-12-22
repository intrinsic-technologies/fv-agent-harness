import Kernel.Proofs.AssemblyDenialHistory
import Kernel.Proofs.AssemblyPidVisits
import Kernel.Proofs.RunGuardClockFirst

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.DenialVisit
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct.Assembly Kernel.Proofs.Direct.Assembly.Slice
open BootPair (VisitAt)
open RunGuardCold (adminPath)
open ProcessRun (lm)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {o : StepObs} {i k d t : Nat} {poll : Invariant}

structure LocalStep (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (i k : Nat) (x y : PlatformState) (o : StepObs) : Prop where
  head : x.cpu.CPL = 3 → k = i
  ledger : Ledger w e sig b k → Ledger w e sig b (k+1)
  clock : ClockCut e sig b (k+1) y
  pid : PidRun (traceWith e sig b) k → PidRun (traceWith e sig b) (k+1)
  checked : Transport.denial lm pin (traceWith e sig b) k (CoveredPrefix e sig b) →
    TransportEdge w e sig b k x y o

theorem LocalStep.kernel (priv : x.cpu.CPL = 0)
    (tick : TransportTick w e sig b k x y o)
    (clock : ClockCut e sig b (k+1) y)
    (pid : PidRun (traceWith e sig b) k → PidRun (traceWith e sig b) (k+1)) :
    LocalStep w e sig b i k x y o :=
  ⟨fun user => by rw [priv] at user; contradiction,fun old => old.advance tick.2,
    clock,pid,fun _ => tick.edge⟩

structure Cases (poll : Invariant) : Prop where
  visit : ∀ {w e sig b k}, Booted pin w e b → CoveredPrefix e sig b (k+1) →
    VisitAt w e sig b (poll w e sig b) k (traceWith e sig b k) → Ledger w e sig b k →
    ClockCut e sig b k (traceWith e sig b k) → PidCut (traceWith e sig b) k →
    ∃ n, 0 < n ∧ Resume.PlanCost e sig (LocalStep w e sig b k) n k (traceWith e sig b k)
      (fun l y => VisitAt w e sig b (poll w e sig b) l y ∧ Transfer (traceWith e sig b) k l)

structure Landing (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (poll : Invariant) (k : Nat) : Prop where
  hit : VisitAt w e sig b (poll w e sig b) k (traceWith e sig b k)
  ledger : Ledger w e sig b k
  clock : ClockCut e sig b k (traceWith e sig b k)
  pid : PidRun (traceWith e sig b) k
  history : History (traceWith e sig b) k

theorem Landing.first (hb : Booted pin w e b) (first : Kernel.Proofs.Checked.FirstUser (traceWith e sig b) d) :
    Landing w e sig b poll d := by
  have start := adminStartup hb (adminPath hb sig)
  obtain ⟨here,chosen,_⟩ := fromStartup hb start.toPrefix first
  have cal : Calibrated e sig b d (traceWith e sig b d) := clockFirst hb first
  exact ⟨.inl ⟨here,0,afterFirst chosen hb⟩,
    Ledger.initial hb (RoleLoader.Budget.first hb first) (AdminCount.first hb first),
    cal.cut,.first hb first,.first first⟩

end Kernel.Proofs.Direct.NetRun.DenialVisit
