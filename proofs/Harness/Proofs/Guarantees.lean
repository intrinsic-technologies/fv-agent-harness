import Kernel.Proofs.Guarantees
import Harness.Spec.Headline.Conversation
import Harness.Spec.Agent.BootWitness
import Harness.Proofs.SpecBridge.Boot

set_option autoImplicit false

namespace Harness.Proofs.Guarantees

theorem pinnedKernelRelease : JobChannel.HTTPS.Agent.Kernel :=
  let g := Kernel.Proofs.Guarantees.everyDestination Harness.Spec.Deployment.destination
  ⟨g.1, g.2.1, g.2.2⟩

end Harness.Proofs.Guarantees

namespace Harness.Proofs.Selected

open Kernel.Spec.Execution
open JobChannel.HTTPS.Agent
open Harness.Spec.Headline

theorem pinnedBootWitness : Harness.Spec.Headline.BootGuarantee := by
  apply Witness.everyTask
  unfold Harness.Spec.Headline.BootFor
  obtain ⟨q,r,eq,⟨k,hk,hq⟩,intr,⟨j,hj,hr,ev⟩⟩ :=
    Harness.Proofs.SpecBridge.Boot.bootWitness_of_kernel Harness.Proofs.Guarantees.pinnedKernelRelease
  exact ⟨q,r,eq,⟨hq.service,hq.tools,hq.controller⟩,⟨hr.service,hr.tools,hr.controller⟩,
    ⟨k,hk,hq.launch.covered,hq⟩,intr,⟨j,hj,hr.launch.covered,hr,ev⟩⟩

end Harness.Proofs.Selected
