import Kernel.Proofs.ProcessSwitchImage

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch
set_option autoImplicit false

def VmImages : Prop := ImageCalls (fun n => (18 ≤ n ∧ n ≤ 21) ∨ n = 23)

end Kernel.Proofs.Direct.ProcessSwitch
