import Kernel.Proofs.FamilyExecCommitPlan
import Kernel.Proofs.FamilyExecCommitAdvance
import Kernel.Proofs.FamilyVmMapLoggedVm
import Kernel.Proofs.AssemblyPhysicalLeaf
import Kernel.Proofs.RunServiceCleanupLogged

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {i : Fin 16} {k : Nat} {c d : PlatformState} {o : StepObs}

theorem ExecLeafTick.guarded (hw : valid w) (h : ExecLeafTick w e sig k c d o) :
    RunService.GuardedCpu w e sig k c d o :=
  (Direct.NetRun.DenialVisit.Leaf.checked (b := c) hw h).2

theorem ExecImageTick.guarded (hw : valid w) (h : ExecImageTick i w e sig k c d o) :
    RunService.GuardedCpu w e sig k c d o :=
  RunService.GuardedCpu.kernel hw (ExecImageTick.logged h).kernel (ExecImageTick.logged h).safe

theorem ExecMapTick.guarded (hw : valid w) (h : ExecMapTick w e sig b i k c d o) :
    RunService.GuardedCpu w e sig k c d o := by
  rcases h with s | ⟨_,_,s⟩
  · exact ExecLeafTick.guarded hw s
  · exact Selected.MapTameTick.guarded hw (execMapTame s)

theorem ExecRestoreTick.guarded (hw : valid w) (h : ExecRestoreTick i w e sig k c d o) :
    RunService.GuardedCpu w e sig k c d o := by
  rcases h with (s | s) | s
  · exact ExecLeafTick.guarded hw s
  · exact ExecElfTick.guarded s.1.tame hw
  · exact RunService.GuardedCpu.start hw s.1.1.1.toStartCheck s.1.1.2.safe

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
