import Kernel.Proofs.AssemblyMatchedRest
import Kernel.Proofs.AssemblyMatchedTransport
import Kernel.Proofs.AssemblyRxComparison
import Kernel.Proofs.PhysicalDevice
import Kernel.Proofs.PhysicalRingDma
import Kernel.Proofs.AssemblyQueueInputs

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.DenialVisit
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Execution
open Kernel.Proofs.Direct.Assembly Kernel.Proofs.Direct.Assembly.Slice
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem MatchedFamily.coverage (f : MatchedFamily) : RunIngress.VisitCoverage :=
  fun hb cov seen => (f.work.physical.cut hb cov seen).2.1.1.1

theorem MatchedFamily.kernel (f : MatchedFamily) : RunIngress.KernelCoverageWithFilter :=
  fun hb first lo priv cov => (f.work.physical.facts hb first lo cov).2 priv

theorem MatchedFamily.inputs (f : MatchedFamily) : RunIngress.InputRule :=
  RunIngress.InputRule.of_cases (fun hb past => RunGuardCold.earlyInputs hb past)
    (fun hb first lo cov => (f.work.physical.step hb first lo cov).inputs)

theorem MatchedFamily.guards (f : MatchedFamily) : Refinement.GuardRule := by
  intro w e sig b k t hb cov x bus
  rcases RunIngress.pre_or_first (Checked.Execution.traceWith e sig b) (k+1) with
    past | ⟨d,lt,first⟩
  · exact (RunGuardCold.earlyGuards hb past).guards bus
  exact (f.work.physical.step hb first (Nat.le_of_lt_succ lt) cov).guards bus

theorem MatchedFamily.dma (f : MatchedFamily) : Ring3DmaReadConfined pin :=
  RunSecurity.physicalRingDma f.rest.costed.remaining.driver.run Assembly.liveSlot
    f.rest.costed.remaining.ring (fun h u => (Assembly.userBoundary h u).choose_spec.2.2)
    (Refinement.GuardRule.replays f.guards)

theorem MatchedFamily.targets (f : MatchedFamily) :
    Kernel.Proofs.Checked.Results :=
  f.rest.costed.targets f.work.physical.networkIsolation
    (RunIngress.localFromFilter f.rest f.coverage f.kernel
      (f.rest.costed.remaining.runAndKey RunGuardCold.adminPath).1 f.inputs)
    (NicAdmin.Mac.RestCostedCases.macAdoption f.rest)

theorem queueTargetsOfTwo
    (exec : LiveQueueRow (fun r i s k => r = 23 ∧ ¬ ExecClosed i s k) ExecStop)
    (tx : LiveQueueRow (fun r _ s k => r = 34 ∧ Transport.service KernelLinkMap.pinned s k) AnswerStop) :
    Kernel.Proofs.Checked.Results :=
  MatchedFamily.targets ⟨exec,tx⟩

end Kernel.Proofs.Direct.NetRun.DenialVisit
