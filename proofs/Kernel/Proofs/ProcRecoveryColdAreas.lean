import Kernel.Proofs.ProcRecoveryColdStack
import Kernel.Proofs.ProcRecoveryValidatePublic

namespace Kernel.Proofs.Direct.ProcRecovery.Cold
open X86.Machine LoaderBoundary.Direction
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {s ret src off info ph size : Addr} {n : Nat} {x : View}

namespace Area.ProcRecovery

theorem Validate.Caller.localArea (h : Direct.ProcRecovery.Validate.Caller s ret src info x) :
    Inside Workspace.cold s 160 := bound h.localArea (by have := h.low; omega)

theorem Table.Stack.store (h : Direct.ProcRecovery.Table.Stack s x) :
    Inside Workspace.cold (s+24) 8 := by
  have := h.high
  have := h.low
  exact bound h.store (by have pos : (s+24).toNat = s.toNat+24 := addr_sum s 24 (by omega); omega)

theorem Source.Caller.push (h : Direct.ProcRecovery.Source.Caller s src off n x) :
    Inside Workspace.cold (s-8) 8 := by
  have := h.low
  have e : (s-8).toNat = s.toNat-8 := h.below 8 (by decide)
  exact bound h.push (by omega)

theorem Check.Caller.saved (h : Direct.ProcRecovery.Check.Caller s ph size x) :
    Inside Workspace.cold s 8 := bound h.saved (by have := h.low; omega)

end Area.ProcRecovery

elf_guard Check.start
elf_guard Check.restore
elf_guard Scan.start
elf_guard Scan.setup
elf_guard Scan.segmentArgs
elf_guard Scan.resume
elf_guard Table.offsetArgs
elf_guard Table.entryArgs
elf_guard Validate.copyArgs
elf_guard Validate.release
elf_guard Source.finishCopy

boundary_direction ProcRecovery.Cold.Check.start
boundary_direction ProcRecovery.Cold.Check.restore
boundary_direction ProcRecovery.Cold.Scan.start
boundary_direction ProcRecovery.Cold.Scan.setup
boundary_direction ProcRecovery.Cold.Scan.segmentArgs
boundary_direction ProcRecovery.Cold.Scan.resume
boundary_direction ProcRecovery.Cold.Table.offsetArgs
boundary_direction ProcRecovery.Cold.Table.entryArgs
boundary_direction ProcRecovery.Cold.Validate.copyArgs
boundary_direction ProcRecovery.Cold.Validate.release
boundary_direction ProcRecovery.Cold.Source.finishCopy

end Kernel.Proofs.Direct.ProcRecovery.Cold
