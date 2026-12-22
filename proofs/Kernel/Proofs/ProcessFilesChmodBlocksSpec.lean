import Kernel.Proofs.ProcessFilesChmodRowSpec
import Kernel.Proofs.ProcessFileBlocksState

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.Regular
set_option autoImplicit false

def ChmodBlocks : Prop := AtResult WriteLeaf.CheckedBlocks ChmodStop

end Kernel.Proofs.Direct.ProcessFiles.Regular
