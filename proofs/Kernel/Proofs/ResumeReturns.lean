import Kernel.Proofs.ResumeRoundTrip

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Resume
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Proofs.Checked.Execution
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
variable {e : PlatformEnv} {sig : SignalSchedule} {P : Check}
variable {i : Nat} {b c d b₀ : PlatformState}
variable {w : InitialWorld} {o r : StepObs} {I : Invariant}

theorem nmiReturns (run : InductiveRun I) (localProof : LocalReturns I) :
    Kernel.Proofs.Checked.NmiReturns pin awsInterruptProfile := by
  intro w e sig b₀ iBoot i cov
  dsimp only
  intro del
  have pre := Boundary.of_run run iBoot (cov.mono (Nat.le_succ i))
  have edge : Edge e sig i (traceWith e sig b₀ i) (traceWith e sig b₀ (i+1))
      (obsWith e sig b₀ i) :=
    next_actual (next_of_coverage (run.safe.boundary iBoot sig) i cov)
  obtain ⟨c,r,h⟩ := localProof pre edge del
  obtain ⟨cover,atC,obsR⟩ := h.leave.actual (b₀ := b₀) rfl cov
  subst c
  subst r
  have hd := h.delivery
  have hr := h.restore
  refine ⟨2,by decide,by decide,cover,hd.quiet,hd.uart,hd.reads,hd.stores,hd.rsp,hd.rip,
    hd.saved,?_,hr.unblocked,hr.resumes,?_⟩
  · intro t lo hi
    have eq : t = i+1 := by omega
    subst t
    exact ⟨hr.stores,hr.quiet,hr.uart,hr.reads⟩
  · exact fun p hf hn => hr.frame p ⟨hf,hn⟩
end Kernel.Proofs.Direct.Resume
