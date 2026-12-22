import Kernel.Proofs.PlanHistory
import Kernel.Proofs.PrepCopyPipeHistory
import Kernel.Proofs.SlotModelHandlers

namespace Kernel.Proofs.Direct.PrepCopy.Pipe
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel (Ready KernelState DataKept KernelChecked KernelPause)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i n : Nat}
  {b c d : PlatformState} {o r : StepObs} {p : Fin 16} {Q : View → Prop}

theorem tableWorkspace {q : Addr} (h : tableByte q) : SlotModel.Workspace q := by
  unfold tableByte at h
  exact .inl (by omega)

theorem tableInput {q : Addr} (h : tableByte q) : Inputs q :=
  SlotModel.Workspace.input (tableWorkspace h)

def Checked [NetworkConfig] (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (p : Fin 16) : Check :=
  fun k a c o => KernelChecked w e sig k a c o ∧ HistoryEdge p a c

end Kernel.Proofs.Direct.PrepCopy.Pipe
