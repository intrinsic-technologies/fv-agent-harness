import Kernel.Proofs.FileExecStages
import Kernel.Proofs.AssemblySliceCostRelease

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.Exec
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open SlotModel.ProcessRun.Family (AtImageCall ExecImageVisit)
set_option autoImplicit false

def CommitFromFiles : Prop :=
  (∀ {w e sig b k i j a n l c}, valid w →
    AtImageCall w e sig b i a l c → ExecImageVisit w e sig b k i j a n l c →
    Survive a.cpu.external c.cpu.external ∧
      Frame c6iMetalLayout.ramfsPool.contains a.cpu.external c.cpu.external) →
  (∀ {w e sig s i ad ret j a l c}, valid w → SlotModel.FaultDispatch.ExitStack ad →
    SlotModel.ReleaseVisit w e sig s i ad ret j a l c →
    Survive a.cpu.external c.cpu.external ∧
      Frame c6iMetalLayout.ramfsPool.contains a.cpu.external c.cpu.external) →
  Commit

end Kernel.Proofs.Direct.ProcessFiles.Exec
