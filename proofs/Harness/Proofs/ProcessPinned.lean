import Harness.Proofs.FamilyChoice
import Kernel.Proofs.World

namespace Kernel.Proofs.Direct

theorem pin_eq_pinned : pin = @Harness.Spec.Runtime.large Harness.Proofs.selectedDeployment := rfl

end Kernel.Proofs.Direct
