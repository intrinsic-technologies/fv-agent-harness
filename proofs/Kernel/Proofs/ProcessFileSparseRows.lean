import Kernel.Proofs.ProcessFileSparse
import Kernel.Proofs.ProcessFileRegularState

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.WriteLeaf
set_option autoImplicit false

def BlocksAtStart : Prop := Regular.AtStart Blocks

def WriteRows : Prop := Regular.CallRow Blocks (fun nr => nr = 1 ∨ nr = 3)

end Kernel.Proofs.Direct.ProcessFiles.WriteLeaf
