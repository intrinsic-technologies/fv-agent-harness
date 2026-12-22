import Kernel.Proofs.ProcessSwitchImage

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch
set_option autoImplicit false

def PathImages : Prop := ImageCalls (fun n => n = 4 ∨ 8 ≤ n ∧ n ≤ 17)

end Kernel.Proofs.Direct.ProcessSwitch
