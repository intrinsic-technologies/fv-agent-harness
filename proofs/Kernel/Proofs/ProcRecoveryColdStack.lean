import Kernel.Proofs.ProcRecoveryColdRule
import Kernel.Proofs.RoleLoaderMapCalls

namespace Kernel.Proofs.Direct.ProcRecovery.Cold
open X86.Machine RoleLoader LoaderBoundary.Direction
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

theorem Area.RoleLoader.Scratch.safe {s : Addr} (h : Scratch s) :
    Inside Workspace.cold s 40 := bound h.safe (by have := h.lo; omega)

theorem Area.RoleLoader.Scratch.pair {s : Addr} (h : Scratch s) :
    Inside Workspace.cold s 16 := bound h.pair (by have := h.lo; omega)

elf_stack_guard first_page_call
elf_stack_guard first_page_back
elf_stack_guard MapLoop.call
elf_stack_guard MapLoop.exit
elf_stack_guard page_back

boundary_direction ProcRecovery.Cold.Library.RoleLoader.first_page_call
boundary_direction ProcRecovery.Cold.Library.RoleLoader.first_page_back
boundary_direction ProcRecovery.Cold.Library.RoleLoader.MapLoop.call
boundary_direction ProcRecovery.Cold.Library.RoleLoader.MapLoop.exit
boundary_direction ProcRecovery.Cold.Library.RoleLoader.page_back

end Kernel.Proofs.Direct.ProcRecovery.Cold
