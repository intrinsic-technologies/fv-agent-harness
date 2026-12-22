import Kernel.Proofs.AssemblyQueueFirst

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Assembly Kernel.Proofs.Direct.Assembly.Slice
open RunGuardCold (StrongParkCases StrongParkCase)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000

theorem RunGuardCold.earlyGuards {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} {k : Nat} (hb : Booted pin w e b)
    (past : Console.PreUser (traceWith e sig b) (k+1)) :
    RunIngress.BootInputsAt e (steppedWith e sig b k) := by
  obtain ⟨alt,i,same,_,bound,first⟩ := NetRun.firstBeyond hb past
  rw [same.raised (e := e) (b := b) (Nat.lt_succ_self k)]
  exact firstBootCoverage hb (RunGuardCold.txAdminOfBoot hb) first k bound

theorem RunGuardCold.earlyInputs {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} {k : Nat} (hb : Booted pin w e b)
    (past : Console.PreUser (traceWith e sig b) (k+1)) :
    RunIngress.InputsAt e (steppedWith e sig b k) :=
  (RunGuardCold.earlyGuards hb past).inputs

end Kernel.Proofs.Direct
