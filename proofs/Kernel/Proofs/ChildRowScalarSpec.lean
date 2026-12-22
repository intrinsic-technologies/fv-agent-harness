import Kernel.Proofs.ChildRowReadSpec
import Kernel.Proofs.ProcessPipeVectorRowsLookup
import Kernel.Proofs.ProcessPipeVectorRowsSource

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ChildRow
set_option autoImplicit false

def ScalarLink : Prop :=
  ReadCommit → ProcessPipeVector.Rows.Lookup → ProcessPipeVector.Rows.Scalar true

end Kernel.Proofs.Direct.ChildRow
