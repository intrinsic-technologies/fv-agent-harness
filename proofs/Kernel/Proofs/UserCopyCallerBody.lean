import Kernel.Proofs.UserCopyCallerCostReplay
import Kernel.Proofs.VisitReadFreshAccess

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun.DenialVisit (PassiveBytes PassiveEffects PassiveAccess PhysicalTick
  VisitInvariant passivePlanKeep)
open Kernel.Proofs.Direct.NetRun.DeferredTx (Retained)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000

variable {test : CopyGuard.Caller.Test} [Kernel.Proofs.NetworkConfig] {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {j k n : Nat} {V : Resume.Post} {T : Check} {p : Addr}
  {J : Addr → UInt8 → Prop}

theorem parkPhysicalRowsChecked (hb : Booted pin w e b) (cv : CoveredPrefix e sig b j)
    (origin : PipeOrigin e sig b j)
    (dev : Kernel.Proofs.Direct.Assembly.Device w e sig b j (traceWith e sig b j))
    (reg : Kernel.Proofs.Direct.RunService.Registration e sig b j (traceWith e sig b j))
    (ledger : Kernel.Proofs.Direct.NetRun.Ledger w e sig b j)
    (cal : Kernel.Proofs.Direct.NetRun.Calibrated e sig b j (traceWith e sig b j))
    (held : Retained w (traceWith e sig b) (obsWith e sig b) j)
    (path : CopyGuard.Caller.PlanCost test e sig T n j (traceWith e sig b j) V)
    (raw : ∀ {t a c o}, T t a c o →
      CodeCheck (fun _ => False) J w e sig (WithRx (TameKc (NonRow PhysKeep) e sig)) t a c o ∧
        RunGuardCold.StrongParkTick w e sig b t a c o)
    (rows : ∀ {t a c o}, T t a c o → LocalRowEdge w e sig j (traceWith e sig b j) t a c o)
    (nic : ∀ p v, J p v → ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p)
    (access : ∀ {t}, CoveredPrefix e sig b t →
      Span e sig T j (traceWith e sig b j) t (traceWith e sig b t) →
      Edge e sig t (traceWith e sig b t) (traceWith e sig b (t+1)) (obsWith e sig b t) →
      T t (traceWith e sig b t) (traceWith e sig b (t+1)) (obsWith e sig b t) →
      PassiveAccess e sig b t) :
    CopyGuard.Caller.PlanCost test e sig (fun t a c o => PhysicalTick VisitInvariant w e sig b t a c o ∧ T t a c o)
      n j (traceWith e sig b j) V := by
  have kept := parkPhysicalRows hb cv origin dev reg ledger cal held path
    (fun t => raw t.1) (fun t => rows t.1) nic
    (fun covered span edge t =>
      access covered (span.map fun _ _ _ _ _ x => x.1) edge t.1)
  exact kept.map (fun _ _ _ _ _ h => ⟨⟨h.1,h.2.1⟩,h.2.2⟩)

end Kernel.Proofs.Direct.SlotModel.SysTransition

set_option maxHeartbeats 4000000 in
caller_cost [
  Kernel.Proofs.Direct.SlotModel.SysTransition.parkPhysicalRows =>
    Kernel.Proofs.Direct.SlotModel.SysTransition.parkPhysicalRowsChecked
] in
  Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitRead.bodyPlan
  Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitRead.bodyPlan0
