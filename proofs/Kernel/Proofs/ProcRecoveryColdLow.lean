import Kernel.Proofs.ProcRecoveryColdHeader
import Kernel.Proofs.ProcRecoveryLoadPublic

namespace Kernel.Proofs.Direct.ProcRecovery
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

elf_guard Load.beginRows
boundary_direction ProcRecovery.Cold.Load.beginRows
elf_guard Load.classify
boundary_direction ProcRecovery.Cold.Load.classify
elf_guard Load.advance
boundary_direction ProcRecovery.Cold.Load.advance
elf_guard Load.segment
boundary_direction ProcRecovery.Cold.Load.segment
elf_guard Load.mapCall
boundary_direction ProcRecovery.Cold.Load.mapCall
elf_guard Load.mapTail
boundary_direction ProcRecovery.Cold.Load.mapTail
elf_guard Load.copyStart
boundary_direction ProcRecovery.Cold.Load.copyStart
elf_guard Load.copyTest
boundary_direction ProcRecovery.Cold.Load.copyTest
elf_guard Load.callLookup
boundary_direction ProcRecovery.Cold.Load.callLookup
elf_guard Load.clip
boundary_direction ProcRecovery.Cold.Load.clip
elf_guard Load.selectFile
boundary_direction ProcRecovery.Cold.Load.selectFile
elf_guard Load.rangeCheck
boundary_direction ProcRecovery.Cold.Load.rangeCheck
elf_guard Load.moduleBranch
boundary_direction ProcRecovery.Cold.Load.moduleBranch
elf_guard Load.fillCall
boundary_direction ProcRecovery.Cold.Load.fillCall
elf_guard Load.fillReturn
boundary_direction ProcRecovery.Cold.Load.fillReturn
elf_guard Load.copyCall
boundary_direction ProcRecovery.Cold.Load.copyCall
elf_guard Load.copyReturn
boundary_direction ProcRecovery.Cold.Load.copyReturn
elf_guard Load.endCopy
boundary_direction ProcRecovery.Cold.Load.endCopy
elf_guard Load.copyDone
boundary_direction ProcRecovery.Cold.Load.copyDone
elf_guard Load.finish
boundary_direction ProcRecovery.Cold.Load.finish

open LoaderBoundary.Direction
end Kernel.Proofs.Direct.ProcRecovery
