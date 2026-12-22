import Kernel.Proofs.RunGuardCost

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
open Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Execution
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees
set_option autoImplicit false

variable {e : PlatformEnv} {sig : SignalSchedule} {T : Check}
  {Iter : Nat → Nat → PlatformState → Prop} {Exit : Resume.Post}

theorem boundedLoop
    (step : ∀ {k j a}, k < 32 → Iter k j a →
      ∃ n, Resume.PlanCost e sig T n j a (fun l c => (k+1 < 32 ∧ Iter (k+1) l c) ∨ Exit l c)) :
    ∀ f k j a, 32 - k ≤ f → k < 32 → Iter k j a → ∃ n, Resume.PlanCost e sig T n j a Exit := by
  intro f
  induction f with
  | zero => intro k _ _ hf hk _; omega
  | succ f ih =>
    intro k j a hf hk it
    obtain ⟨n,p⟩ := step hk it
    obtain ⟨m,q⟩ := RunGuardCold.Cost.bindVariable (S := Exit) p (by
      intro l c h
      rcases h with ⟨lt,it'⟩ | ex
      · exact ih (k+1) l c (by omega) lt it'
      · exact ⟨0,.here ex⟩)
    exact ⟨n+m,q⟩

theorem loopPlan
    (step : ∀ {k j a}, k < 32 → Iter k j a →
      ∃ n, Resume.PlanCost e sig T n j a (fun l c => (k+1 < 32 ∧ Iter (k+1) l c) ∨ Exit l c))
    {j : Nat} {a : PlatformState} (start : Iter 0 j a) :
    ∃ n, Resume.PlanCost e sig T n j a Exit :=
  boundedLoop step 32 0 j a (by omega) (by omega) start

end Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
