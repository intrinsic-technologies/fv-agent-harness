import Kernel.Proofs.ProcessSwitchImage

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch
set_option autoImplicit false

def WaitImages : Prop := ImageCalls (fun n => n = 24 ∨ n = 30)

end Kernel.Proofs.Direct.ProcessSwitch
