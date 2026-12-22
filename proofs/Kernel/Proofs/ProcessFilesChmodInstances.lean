import Kernel.Proofs.ProcessFilesChmodRowSpec
import Kernel.Proofs.ProcessFilesDomain

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.Regular
set_option autoImplicit false

def ChmodDomain : Prop := AtResult Domain ChmodStop
def ChmodTables : Prop := AtResult Tables ChmodStop

end Kernel.Proofs.Direct.ProcessFiles.Regular
