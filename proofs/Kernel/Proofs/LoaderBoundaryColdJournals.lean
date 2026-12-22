import Kernel.Proofs.KeyColdJournalLaunchRoles
import Kernel.Proofs.LoaderBoundaryColdPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.LoaderBoundary
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions KeyHandoff
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 220000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i j : Nat}
  {model b c : PlatformState} {o : StepObs}

theorem ColdEvidence.clean (h : ColdEvidence w e sig i b c o) :
    Clean e sig i b c o := by
  rcases h.1.1.1.2 with (⟨_,_,issue⟩ | pause) | high
  · exact Clean.extraIssued issue
  · exact Clean.quiet pause.quiet
  · exact Clean.high high

theorem coldJournals (h : Journals e sig model i) (atI : traceWith e sig model i = b)
    (span : Span e sig (ColdEvidence w e sig) i b j c) :
    Journals e sig model j :=
  h.span atI span (fun step _ => step.clean)

end Kernel.Proofs.Direct.LoaderBoundary
