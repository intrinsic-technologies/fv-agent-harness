import Kernel.Proofs.Assembly
import Kernel.Proofs.CheckedRefinement

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true

namespace Kernel.Proofs.Direct.ProcessDescriptors
open Kernel.Spec Kernel.Spec.Execution Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
  {i : Slot} {fd : Fin 32} {j : Nat}

private theorem bootIndex_unique :
    ∀ (q p : Rings.Pipe) (dir write : Bool),
      bootIndex q dir + 1 = bootIndex p write + 1 → q = p ∧ dir = write := by
  decide

theorem Bound.endpointAt {s : TraceStates} {p : Rings.Pipe} {write : Bool}
    (h : Bound s i j fd) (sel : fd.val = (s j).cpu.GPR[7].toNat)
    (idx : Transport.endpoint i.val fd.val = bootIndex p write + 1) :
    Endpoint s i j p write := by
  obtain ⟨q,dir,num,ep⟩ := h.endpoint sel
  obtain ⟨rfl,rfl⟩ := bootIndex_unique q p dir write (num.trans idx)
  exact ep

private theorem physicalBound (sim : Refinement.Match e sig b) (cov : CoveredPrefix e sig b j)
    (h : Bound (Checked.Execution.traceWith e sig b) i j fd) :
    Bound (traceWith e sig b) i j fd := by
  obtain ⟨p,dir,num,⟨small,k,le,first,used⟩,rest⟩ := h
  refine ⟨p,dir,num,⟨small,k,le,⟨?_,?_⟩,?_⟩,?_⟩
  · rw [sim.state (cov.mono le)]
    exact first.1
  · intro t lt
    rw [sim.state (cov.mono (Nat.le_trans (Nat.le_of_lt lt) le))]
    exact first.2 t lt
  · intro t lo hi
    rw [sim.state (cov.mono hi)]
    exact used t lo hi
  · rw [sim.state cov]
    exact rest

variable [Kernel.Proofs.NetworkConfig]

theorem boundAtUser (sim : Refinement.Match e sig b) (cov : CoveredPrefix e sig b j)
    (src : Assembly.User w e sig b j (Checked.Execution.traceWith e sig b j) i)
    (nz : Transport.endpoint i.val fd.val ≠ 0)
    (hist : ∀ t, t < j → Call pin (traceWith e sig b) i t →
      pid (traceWith e sig b) t i = pid (traceWith e sig b) j i →
      ¬ Rebinds (traceWith e sig b t) fd.val) :
    Bound (traceWith e sig b) i j fd := by
  have small : i.val < 3 := by
    rcases FsRun.endpoint_cases (i := i) (fd := fd) rfl nz with
      ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> decide
  have orig := (src.system.roles.boot i (.inl src.runnable) small).1
  refine physicalBound sim cov (src.system.fixed.bound i fd orig nz ?_)
  obtain ⟨_,k,le,first,roles⟩ := orig
  intro t lt call
  have lo : k ≤ t := Nat.le_of_not_lt fun early => first.2 t early call.1
  have pre := cov.mono (Nat.le_of_lt lt)
  have eq := sim.state pre
  rw [← eq]
  apply hist t lt
  · unfold Call Transport.entered
    rw [eq,sim.state (cov.mono lt)]
    exact call
  · unfold pid
    rw [eq,sim.state cov]
    exact (roles t lo (Nat.le_of_lt lt)).2.1.trans (roles j le (Nat.le_refl _)).2.1.symm

end Kernel.Proofs.Direct.ProcessDescriptors
