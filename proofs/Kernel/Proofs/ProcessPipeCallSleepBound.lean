import Kernel.Proofs.ProcessPipeCallSleepSource

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessPipeCall
open Kernel.Spec Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.ProcessView
open PipeRetry ProcessSwitch
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 550000

theorem scalarFreshBound (fresh : StrongFreshScalar) (other : StrongUnselectedFresh)
    (carries : PeerCarries)
    (answer : ∀ {w e sig b}, Booted pin w e b → AnswerReturns w e sig b) :
    FreshBound (fun n => n < 2) := by
  intro w e sig b j i n ip d entry issued small lt gap bound
  have sim : Refinement.Match e sig b := ProcessBoundary.replay entry.start.boot
  have pre := sim.covered.mpr entry.here.covered
  have user : User (Checked.Execution.traceWith e sig b) j i :=
    ⟨issued.start.origin.entered.1,issued.start.origin.entered.2.1⟩
  have source : AtSource e sig b i j d ∨ ScheduledBy w e sig b i j ip d := by
    cases bound with
    | user cov atD =>
      have pub := sim.covered.mpr cov
      exact .inr (scalarUserCut fresh other entry issued small lt pub
        (by rw [sim.state pub]; exact atD))
    | change first cov event kernel =>
      exact scalarAtChange fresh other (answer entry.start.boot) entry issued small lt
        first cov event kernel
  rcases source with origin | ⟨m,a,jm,md,cut⟩
  · exact .inl origin
  exact .inr ⟨m,a,jm,md,cut.approach,cut.carry carries
    (sim.state (pre.mono (Nat.le_succ j))) user jm
    (fun t lo hi => gap t lo (Nat.lt_of_lt_of_le hi md))⟩

end Kernel.Proofs.Direct.ProcessPipeCall
