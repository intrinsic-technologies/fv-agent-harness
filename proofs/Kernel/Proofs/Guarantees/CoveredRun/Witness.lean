import Kernel.Proofs.ProcessBoundary

variable [Kernel.Proofs.NetworkConfig]

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true

namespace Kernel.Proofs.CoveredRun

open Kernel.Spec Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Proofs.Direct

theorem reachesUser : ReachesUser pin := by
  intro w env initial hb
  have plan := Assembly.Slice.adminStartup hb (RunGuardCold.adminPath hb noSignals)
  have quiet : Resume.Ceases noSignals 0 := fun _ _ => by simp [noSignals]
  obtain ⟨t, x, path, _, chosen⟩ := plan.run quiet

  let sig : SignalSchedule := fun k => if k = t then some .nmi else none
  have replay := path.fold (fun k y => k ≤ t →
      Checked.Execution.CoveredPrefix env sig initial k ∧
      Checked.Execution.traceWith env sig initial k = y)
    (fun _ => ⟨Checked.Execution.covered_zero, rfl⟩) (by
      intro k a b o prev edge _ le
      obtain ⟨cov, atK⟩ := prev (Nat.le_of_succ_le le)
      have same : sig k = noSignals k := by
        simp [sig, noSignals, Nat.ne_of_lt (show k < t from le)]
      have step : Edge env sig k a b o := by
        unfold Edge
        rw [same]
        exact edge
      obtain ⟨after, atB, _⟩ := step.actual atK cov
      exact ⟨after, atB⟩)
  obtain ⟨cov, atT⟩ := replay (Nat.le_refl t)

  have clear : x.cpu.Event_Blocked.MOVSS_BLOCKING = false ∧
      x.cpu.Debug_Single_Step_Trap_Detected = false := by
    obtain ⟨_, _, _, out, _⟩ := chosen.2.landing
    obtain ⟨_, _, _, _, iret, rfl⟩ := out.issue
    exact ⟨iret.ready.run.movss, iret.ready.run.singleStep⟩
  have ready := chosen.1.cpu.ready
  have src := ready.toSource.raise (some .nmi)
  have take : UserRun.TakeNmi (input env (raiseSignal (some .nmi) x)) :=
    ⟨rfl, src.free, clear.1, clear.2, src.task, src.breakpt, src.busLock⟩
  have delivery := src.delivered hb.2.1 take
  have step : Checked.Execution.RetiresAt env (Checked.Execution.steppedWith env sig initial t) := by
    change Checked.Execution.RetiresAt env
      (raiseSignal (sig t) (Checked.Execution.traceWith env sig initial t))
    rw [atT, show sig t = some .nmi by simp [sig]]
    exact ⟨_, _, BusStep.retire delivery.step⟩

  have sim : Refinement.Match env sig initial := ProcessBoundary.replay hb
  have next : CoveredPrefix env sig initial (t + 1) :=
    sim.covered.mpr (Checked.Execution.covered_succ_iff.mpr ⟨cov, fun gap => gap.not_retires step⟩)
  refine ⟨sig, t, next, ?_⟩
  rw [sim.state (sim.covered.mpr cov), atT]
  exact ready.slot.user.cpl

end Kernel.Proofs.CoveredRun
