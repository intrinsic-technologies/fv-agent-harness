import Kernel.Proofs.ProcessExecValidateJoin
import Kernel.Proofs.ProcessExecValidateElf

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.Exec
set_option autoImplicit false

theorem validate : Validate :=
  Validation.compose Validation.vectors Validation.elf

end Kernel.Proofs.Direct.ProcessFiles.Exec
