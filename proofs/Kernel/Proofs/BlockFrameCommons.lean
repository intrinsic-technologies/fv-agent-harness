import Kernel.Proofs.BlockedOriginLive
import Kernel.Proofs.BlockFrameEndpoint

namespace Kernel.Proofs.Direct.BlockFrame
open Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.ProcessView Kernel.Spec.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 550000

variable {s r : TraceStates} {t k : Nat}

private theorem transferBoot (eq : ∀ u, u ≤ t → s u = r u) (le : k ≤ t) {p : Nat}
    (boot : Transport.bootPipe link s k p) : Transport.bootPipe link r k p := by
  obtain ⟨small,j,early,first,hist⟩ := boot
  refine ⟨small,j,early,⟨?_,?_⟩,?_⟩
  · rw [← eq j (by omega)]
    exact first.1
  · intro u lt
    rw [← eq u (by omega)]
    exact first.2 u lt
  intro u lo hi
  rw [← eq u (by omega)]
  exact hist u lo hi

variable [Kernel.Proofs.NetworkConfig]

theorem History.transfer (hist : History s t) (eq : ∀ u, u ≤ t → s u = r u) :
    History r t := by
  intro i j jt h
  have start := eq j (Nat.le_of_lt jt)
  have finish := eq t (Nat.le_refl _)
  have pending : Guard s i j t := by
    refine ⟨?_,?_,?_,?_⟩
    · rw [start]
      exact h.start
    · intro call
      unfold nr
      rw [start]
      apply h.allowed
      unfold Call Transport.entered at call ⊢
      rw [start,eq (j+1) jt] at call
      exact call
    · intro u lo hi
      unfold User
      rw [eq u (by omega)]
      exact h.away u lo hi
    intro u lo hi
    rw [eq u hi]
    exact h.alive u lo hi
  have frame := hist i j jt pending
  refine ⟨?_,?_,?_,?_⟩
  · rw [← start,← finish]
    exact frame.index
  · rw [← start,← finish]
    exact frame.fields
  · rw [← start]
    intro f o idx tag boot
    exact transferBoot eq (Nat.le_refl _) (frame.boot f o idx tag
      (transferBoot (fun u hi => (eq u hi).symm) (Nat.le_of_lt jt) boot))
  rw [← start,← finish]
  exact frame.word

theorem commons {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b x : PlatformState} (c : Assembly.Commons w e sig b t x) :
    History (Checked.Execution.traceWith e sig b) t :=
  c.fixed.history

theorem atUser : AtUser := by
  intro w e sig b t v boot cov user
  have sim := ProcessBoundary.replay (sig := sig) boot
  exact (commons (ProcessBoundary.visit boot cov user).2.user.system).transfer
    fun _ hi => (sim.state (cov.mono hi)).symm

theorem toolsFrame : ToolsFrame := by
  intro w e sig b t j boot cov
  dsimp only
  intro user jt start away allowed
  have src := (ProcessBoundary.visit boot cov user).2.user
  have sim := ProcessBoundary.replay (sig := sig) boot
  have orig := (src.system.roles.boot 1 (.inl src.runnable) (by decide)).1
  obtain ⟨_,k,_,first,hist⟩ := orig
  have lo : k ≤ j := Nat.le_of_not_lt fun lt => first.2 j lt (by
    rw [← sim.state (cov.mono (Nat.le_of_lt jt))]
    exact start)
  refine atUser boot cov user 1 j jt ⟨start,allowed,away,?_⟩
  intro u ju ut
  rw [sim.state (cov.mono ut)]
  exact (hist u (Nat.le_trans lo ju) ut).1

theorem atRetry : AtRetry := by
  intro w e sig b u ret idle first n flag d x t a j h
  dsimp only
  intro jd pending
  have sim := ProcessBoundary.replay (sig := sig) h.facts.boot
  have cov := sim.covered.mpr h.facts.covered
  have hist : History (traceWith e sig b) t :=
    (commons h.facts.common).transfer fun _ hi => (sim.state (cov.mono hi)).symm
  exact hist.pending (by have := h.elapsed; omega) pending

theorem blockedEndpoint : PipeRetry.BlockedEndpoint :=
  endpointOfRetry PipeRetry.blockedLive atRetry

end Kernel.Proofs.Direct.BlockFrame
