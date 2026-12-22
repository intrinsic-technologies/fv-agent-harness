import Kernel.Proofs.FsSyscallPipe2Ends
import Kernel.Proofs.SysCallDup2Channels

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Pipe2
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.KernelObjects.FdPipe
open Kernel.Proofs.Direct.FsRun (RuntimeTables Channels Owners number fileKind object
  SkipsExec marked channels_of_rights allocate created)
open Kernel.Proofs.Direct.ProcessRun (Roles)
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close (UsedAt NoAllocationOn continuousOn
  file_index file_fields active_used)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
local notation "lm" => KernelLinkMap.pinned

variable {w : InitialWorld} {t : TraceStates} {k l : Nat} {owner : Owners}
  {i qp : Fin 16} {f0 f1 : Fin 32} {j1 j2 : Fin 128}

theorem allocate_other {p : Nat} (ne : p ≠ qp.val) : allocate owner qp.val i p = owner p := by
  unfold allocate
  exact ite_eq_right ne

end Kernel.Proofs.Direct.SlotModel.FsRun.Pipe2
