import Kernel.Proofs.ProcessPipeCallOnce
import Kernel.Proofs.CheckedRefinement

namespace Kernel.Proofs.Direct.ProcessPipeCall
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Execution
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
set_option autoImplicit false

variable {e : PlatformEnv} {sig : SignalSchedule} {P : Check} {b c : PlatformState}
  {s : TraceStates} {j l t old new : Nat} {p : Rings.Pipe}

theorem publicAttempt (sim : Refinement.Match e sig b) (cov : CoveredPrefix e sig b j)
    (path : Span e sig P j (traceWith e sig b j) l c) :
    CoveredPrefix e sig b l ∧ traceWith e sig b l = c ∧
    ∀ t, j ≤ t → t < l →
      P t (traceWith e sig b t) (traceWith e sig b (t+1)) (obsWith e sig b t) := by
  obtain ⟨covered,last,steps⟩ := path.traced (sim.state cov).symm (sim.covered.mp cov)
  have full := sim.covered.mpr covered
  refine ⟨full,(sim.state full).trans last,?_⟩
  intro u lo hi
  have step := full.mono (show u+1 ≤ l by omega)
  rw [sim.state (full.mono (show u ≤ l by omega)),sim.state step,sim.obs step]
  exact steps u lo hi

theorem OneChange.before (h : OneChange s p old new j l)
    (lo : j ≤ t) (hi : t < l) (changed : Rings.count s (t+1) p ≠ Rings.count s t p) :
    Rings.count s j p = old := by
  by_cases eq : Rings.count s t p = Rings.count s j p
  · exact eq.symm.trans (h t lo hi changed).1
  have pre : OneChange s p old new j t := fun _ le lt => h _ le (Nat.lt_trans lt hi)
  obtain ⟨u,a,b,_,_,ne⟩ := pre.locate lo eq
  exact (Nat.ne_of_lt b (h.unique a (Nat.lt_trans b hi) lo hi ne changed)).elim

theorem OneChange.unchanged (h : OneChange s p old new j l)
    (same : Rings.count s l p = Rings.count s j p)
    (lo : j ≤ t) (hi : t < l) : Rings.count s (t+1) p = Rings.count s t p := by
  apply Decidable.byContradiction
  intro changed
  obtain ⟨a,b⟩ := h t lo hi changed
  have start := h.before lo hi changed
  have last := h.after lo hi changed hi (Nat.le_refl _)
  exact changed (by rw [a,b,← start,← last,same])

end Kernel.Proofs.Direct.ProcessPipeCall
