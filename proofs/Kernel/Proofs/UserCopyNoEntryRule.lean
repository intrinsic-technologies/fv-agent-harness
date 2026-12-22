import Kernel.Proofs.UserCopyNoEntryDriver
import Kernel.Proofs.UserCopyDriverEntry
import Kernel.Proofs.UserCopyPhysicalLift
import Kernel.Proofs.UserCopyPlainReplay

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.CopyGuard.NonCopy
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Assembly Kernel.Proofs.Direct.Assembly.Slice
open NetRun.DenialVisit
open NetRun (Ledger Calibrated)
open NetRun.DeferredTx (Retained)
open SlotModel.SysTransition SlotModel.TrapLanding.Debug
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

theorem entry {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {j n : Nat} {i : Fin 16} {ip : Addr} {b : PlatformState} (h : IssuedCall w e sig b j i n ip) :
    ∃ cost, (cost = 0 ∨ cost = 13) ∧
      NoPlan e sig (Visits.DriverPC.Guard e sig (Logged.Checked w e sig))
        cost (j+1) (traceWith e sig b (j+1)) (AtDispatchEntry w e sig b j i ip) := by
  rcases h.call.dispatch with ⟨_,ready⟩ | ⟨_,pending,db⟩
  · exact ⟨0,.inl rfl,Resume.PlanCost.here (h.direct ready)⟩
  have work := Visits.CopyPC.plan h.env pending db h.clean h.start.off h.call.conditions
  exact ⟨13,.inr rfl,(work.map (Q := WithNoEntry
    (Visits.DriverPC.Guard e sig (Logged.Checked w e sig))) fun _ _ _ _ _ s =>
      ⟨⟨s.1,s.2.1⟩,s.2⟩).weaken fun endState => h.resumed endState⟩

variable {H : Invariant} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {j n : Nat} {V : Resume.Post} {P T : Check}

theorem passivePlan (hb : Booted pin w e b) (cv : CoveredPrefix e sig b j)
    (dev : Assembly.Device w e sig b j (traceWith e sig b j))
    (reg : RunService.Registration e sig b j (traceWith e sig b j))
    (ledger : Ledger w e sig b j) (cal : Calibrated e sig b j (traceWith e sig b j))
    (held : Retained w (traceWith e sig b) (obsWith e sig b) j)
    (path : NoPlan e sig P n j (traceWith e sig b j) V)
    (check : ∀ {k a c obs}, P k a c obs →
      StrongTick w e sig b k a c obs ∧ RunService.GuardedCpu w e sig k a c obs)
    (effects : ∀ {k}, CoveredPrefix e sig b k →
      Span e sig P j (traceWith e sig b j) k (traceWith e sig b k) →
      Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k) →
      P k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k) →
      PassiveEffects H w e sig b k) :
    NoPlan e sig (NetRun.DenialVisit.PhysicalTick H w e sig b) n j (traceWith e sig b j) V := by
  refine (NetRun.DenialVisit.passivePlanKeep hb cv dev reg ledger cal held path ?_ ?_).map
    (fun _ _ _ _ _ step => ⟨step.1,step.2.2⟩)
  · exact fun step => check step.1
  exact fun cov span edge step =>
    effects cov (span.map fun _ _ _ _ _ h => h.1) edge step.1

theorem guardedUpdatePlan (hb : Booted pin w e b) (cv : CoveredPrefix e sig b j)
    (dev : Assembly.Device w e sig b j (traceWith e sig b j))
    (reg : RunService.Registration e sig b j (traceWith e sig b j))
    (ledger : Ledger w e sig b j) (cal : Calibrated e sig b j (traceWith e sig b j))
    (held : Retained w (traceWith e sig b) (obsWith e sig b) j)
    (path : NoPlan e sig T n j (traceWith e sig b j) V)
    (check : ∀ {k a c obs}, Edge e sig k a c obs → T k a c obs →
      StrongTick w e sig b k a c obs ∧ RunService.GuardedCpu w e sig k a c obs)
    (effects : ∀ {k}, CoveredPrefix e sig b k →
      Span e sig T j (traceWith e sig b j) k (traceWith e sig b k) →
      Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k) →
      T k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k) →
      GuardedUpdate H w e sig b k) :
    NoPlan e sig (NetRun.DenialVisit.PhysicalTick H w e sig b) n j (traceWith e sig b j) V := by
  refine (NetRun.DenialVisit.guardedUpdatePlanKeep hb cv dev reg ledger cal held path ?_ ?_).map
    (fun _ _ _ _ _ step => ⟨step.1,step.2.2⟩)
  · exact fun edge step => check edge step.1
  exact fun cov span edge step =>
    effects cov (span.map fun _ _ _ _ _ h => h.1) edge step.1

end Kernel.Proofs.Direct.CopyGuard.NonCopy

namespace Kernel.Proofs.CopyReplay
open Lean Elab Command
open Kernel.Proofs.Direct
set_option autoImplicit false

def rowRules : NameMap Name := Id.run do
  let rules : List (Name × Name) :=
    [(``Registry.PC.Avoid.followOther, ``CopyGuard.followPlain),
     (``NetRun.Pid.Checked, ``SlotModel.SysTransition.Driver.Framed.NoCopy.Mark),
     (``NetRun.Pid.stamp, ``SlotModel.SysTransition.Driver.Framed.NoCopy.stamp),
     (``SlotModel.SysTransition.Driver.Framed.Safe.Proof, ``SlotModel.SysTransition.Driver.Framed.NoCopy.Proof),
     (``SlotModel.SysTransition.Driver.Framed.follow, ``SlotModel.SysTransition.Driver.Framed.NoCopy.follow),
     (``SlotModel.SysTransition.IssuedCall.entryDriverChecked, ``CopyGuard.NonCopy.entry),
     (``NetRun.DenialVisit.passivePlan, ``CopyGuard.NonCopy.passivePlan),
     (``NetRun.DenialVisit.guardedUpdatePlan, ``CopyGuard.NonCopy.guardedUpdatePlan)]
  let mut base : NameMap Name := {}
  for (src,tgt) in noPlanRules do
    if src == ``Registry.PC.Avoid.OtherStep || src == ``NetRun.DenialVisit.Leaf then continue
    base := base.insert src tgt
  return rules.foldl (fun table rule => table.insert rule.1 rule.2) base

elab "copy_row_replay " "[" rules:copyReplayRule,* "] " "in " roots:ident+ : command => do
  let mut table := rowRules
  for r in rules.getElems do
    table := table.insert r.raw[0].getId r.raw[2].getId
  liftCoreM (run ⟨`Kernel.Proofs.CopyFree, table⟩ (roots.map (·.getId)))

end Kernel.Proofs.CopyReplay
