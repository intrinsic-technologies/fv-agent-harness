import Kernel.Proofs.Guarantees
import Harness.Proofs.ProcessKernel
import Harness.Proofs.SpecSupport.Integration.Budget
import Harness.Proofs.ProcessWire

namespace Harness.Proofs.Headline

open Harness.Spec.Headline JobChannel.HTTPS.Agent
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000

theorem pinned : JobChannel.HTTPS.Agent.Kernel :=
  let g := Kernel.Proofs.Guarantees.everyDestination Harness.Spec.Deployment.destination
  ⟨g.1, g.2.1, g.2.2⟩

variable {r : KernelRun} {t : Nat}

theorem framesFromService (cov : r.Covered t) : FramesFromService r t :=
  ProcessKernel.frames pinned cov

theorem rolesAndReads (cov : r.Covered t) : RoleRights r t ∧ HiddenReadsConfined r t :=
  ⟨ProcessKernel.roles pinned cov, ProcessKernel.hiddenReads pinned cov⟩

theorem kernelSafeAt (cov : r.Covered t) : KernelSafeAt r t :=
  ProcessKernel.safe pinned cov

theorem rejectedFramesIsolated (cov : r.Covered t) : RejectedFramesIsolated r t :=
  ProcessKernel.rejected pinned cov

end Harness.Proofs.Headline
