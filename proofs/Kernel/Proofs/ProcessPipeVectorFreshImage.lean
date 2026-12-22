import Kernel.Proofs.ProcessSwitchImage

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessPipeVector

def VectorImages : Prop := ProcessSwitch.ImageCalls (fun n => n = 2 ∨ n = 3)

end Kernel.Proofs.Direct.ProcessPipeVector
