import Kernel.Proofs.ProcessLaunchGuard
import Kernel.Proofs.ProcessLaunchLoad

namespace Kernel.Proofs.Direct.ProcRecovery.Cold
open Kernel.Proofs.KernelObjects.ElfLoader Registry LoaderBoundary.Direction
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 750000

elf_guard Load.finishBytes
boundary_direction ProcRecovery.Cold.Load.finishBytes
elf_path ProcRecovery.Load.oneBytes
elf_path ProcRecovery.Load.rowsBytes
elf_path ProcRecovery.Load.bootBytes

end Kernel.Proofs.Direct.ProcRecovery.Cold
