import Kernel.Proofs.HighCopyIngressRest

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunIngress
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b y : PlatformState}
  {t : Nat} {o : StepObs}

theorem PrivateStep.actualEdge (step : PrivateStep w e sig b t (traceWith e sig b t) y o)
    (cov : CoveredPrefix e sig b (t+1)) :
    Edge e sig t (traceWith e sig b t) (traceWith e sig b (t+1)) (obsWith e sig b t) := by
  apply next_actual
  rcases step with ⟨_,_,chk⟩ | rep
  · obtain ⟨_,ret⟩ := chk.attempt.resolve_left fun g => cov t (Nat.lt_succ_self t) g.1
    exact ⟨_,_,ret.step.retire⟩
  · exact rep.retires

def PrivateSteps : Prop :=
  ∀ {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState} {d t : Nat},
    Booted pin w e b → Kernel.Proofs.Checked.FirstUser (traceWith e sig b) d → d ≤ t → CoveredPrefix e sig b (t+1) →
    PrivateStep w e sig b t (traceWith e sig b t) (traceWith e sig b (t+1)) (obsWith e sig b t)

theorem PrivateSteps.presence (steps : PrivateSteps) : PrivatePresence := by
  intro w e sig b d t hb first le cov pre
  have step := steps hb first le cov
  exact step.backed (step.actualEdge cov) pre

theorem PrivateSteps.ofRest
    (cases : ∀ {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
      {d t : Nat}, Booted pin w e b → Kernel.Proofs.Checked.FirstUser (traceWith e sig b) d → d ≤ t →
      CoveredPrefix e sig b (t+1) →
      (∃ i, (traceWith e sig b t).cpu.CPL = 3 ∧
        UserRun.Checked w e sig b t (traceWith e sig b t) i) ∨
      NicAdmin.Mac.RestTick w e sig b t (traceWith e sig b t)
        (traceWith e sig b (t+1)) (obsWith e sig b t)) : PrivateSteps := by
  intro w e sig b d t hb first le cov
  rcases cases hb first le cov with user | rest
  · exact Or.inl user
  · exact PrivateStep.restTick rest

theorem laterBackingOfSteps (steps : PrivateSteps) : LaterBacking :=
  laterBackingOfPrivate steps.presence

end Kernel.Proofs.Direct.RunIngress
