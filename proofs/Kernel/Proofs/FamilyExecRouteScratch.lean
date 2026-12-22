import Kernel.Proofs.FamilyExecCut
import Kernel.Proofs.FamilyExecCommitInput
import Kernel.Proofs.FamilyExecCommitReplay
import Kernel.Proofs.AssemblyRowPlan

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall PidStep AtDispatchEntry OutsideCall OutsideS ScratchAway)
open Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre (ExecPreScratch)
open Assembly.Slice (CheckedTick UserResources StrongTick ExecStop)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b y : PlatformState}
  {k n l : Nat} {i : Fin 16} {ip : Addr}

def ExecRouteScratch (q : Addr) : Prop := Window 0x123fee8 48 q ∨ ExecPreScratch q

theorem execRouteScratch_away : ScratchAway ExecRouteScratch := by
  refine ⟨fun q lo hi hs => ?_,fun q hq hs => ?_⟩
  · unfold ExecRouteScratch ExecPreScratch Window at hs
    omega
  · unfold Direct.BootPT.area at hq
    unfold ExecRouteScratch ExecPreScratch Window at hs
    omega

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
