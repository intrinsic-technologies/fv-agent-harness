import Kernel.Proofs.ColdGuardSlotFcntlTrail
import Kernel.Proofs.PrepCopyPipeStep
import Kernel.Proofs.FsRunTables

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl.History
open X86 X86.Helpers X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Proofs.KernelObjects.FdPipe
open Kernel.Proofs.Direct.SlotModel.WordCompare.Alloc (cell cell_nat)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

open Kernel.Proofs.Direct.FsRun (lm)

open Kernel.Spec.Layout Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Transport Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.FsRun (ChannelEdge ChannelPath Channels Owners RuntimeTables)
open Kernel.Proofs.Direct.ProcessRun (RoleStep Roles)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i j n : Nat}
  {b c init : PlatformState} {x y : View} {Q : View → Prop} {p : Fin 16} {ret : Addr}

def Observed (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k a d o => KernelChecked w e sig k a d o ∧ ChannelEdge a d ∧ RoleStep a d

omit [Kernel.Proofs.NetworkConfig] in
theorem ProtectedByte.input {q : Addr} (h : ProtectedByte q) : Inputs q := by
  apply PrepCopy.Pipe.tableInput
  unfold PrepCopy.Pipe.tableByte
  rcases h with ⟨i,role⟩ | pipes
  · unfold Window at role
    omega
  · omega

omit [Kernel.Proofs.NetworkConfig] in
theorem channel (fr : Frame ProtectedByte b.cpu.external c.cpu.external)
    (skip : b.cpu.RIP ≠ lm.execCloexecPc) : ChannelEdge b c := by
  refine ⟨skip,?_⟩
  intro p
  apply LoaderSpan.word32 fr
  intro t lt
  have base := Direct.FsRun.pipe_nat (p := p.val) (by omega)
  right
  rw [addr_sum _ t (by omega)]
  omega

end Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl.History
