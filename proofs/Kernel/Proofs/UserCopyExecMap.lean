import Kernel.Proofs.AssemblyExecLoadBranch
import Kernel.Proofs.UserCopyExecLeaf
import Kernel.Proofs.UserCopyExecUnmap

namespace Kernel.Proofs.Direct.CopyGuard
open Kernel.Spec.Platform Kernel.Spec.Execution
set_option autoImplicit false

theorem AwayPlan.slot {e : PlatformEnv} {sig : SignalSchedule} {P : Check}
    {m k : Nat} {a : PlatformState} {Q : Resume.Post}
    (plan : AwayPlan e sig P m k a Q) (i : Fin 16) :
    Caller.SlotCost i e sig P m k a Q :=
  Resume.PlanCost.map plan fun _ _ _ _ _ step =>
    ⟨step.1,(show Away _ from step.2).2.1,Site.other (Away.noEntry step.2)⟩

end Kernel.Proofs.Direct.CopyGuard

set_option maxRecDepth 24000
set_option maxHeartbeats 8000000
namespace Kernel.Proofs.Direct.SlotModel.Selected
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.PageTable
open Kernel.Proofs.Direct.UserMap (MapCaller LivePage frameBase pte mapCost mapJournal dir idx)
open Kernel.Proofs.Direct.UserAlloc (cursor2M)
open Kernel.Proofs.Direct.UserImage (hugePages)
open Kernel.Proofs.Direct.SlotModel.UserImage (MappedCall mapHugeCost mapHugeJournal HugeLive hugeBase)
open Kernel.Proofs.Direct.Assembly.Slice (CheckedTick StrongTick)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable [Kernel.Proofs.NetworkConfig]

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {model b : PlatformState} {s : Fin 16} {va sp ret : Addr} {i : Nat} {m : Ram}
  {t : Nat} {a d : PlatformState} {o : StepObs}

theorem mapCheckedPhysExec (sel : Selected w e s b) (he : EnvValid c6iMetalLayout e)
    (dma : FlowCert.DmaBacked b.cpu.external) (h : MapCaller s va sp ret (view b))
    (mem : restricted w b.cpu.external) :
    CopyGuard.Caller.SlotCost s e sig (MapPhysTickS w e sig model s va) (mapCost b.cpu.external s va) k b (fun l d =>
      Span e sig (MapPhysTickS w e sig model s va) k b l d ∧ k + mapCost b.cpu.external s va ≤ l ∧
      restricted w d.cpu.external ∧ d.cpu.CR3 = b.cpu.CR3 ∧ HighCert.Ready w e d ∧
      KernelState d ∧ Selected w e s d ∧ FlowCert.DmaBacked d.cpu.external ∧ Kept b d ∧
      DataKept b d ∧ LivePage w s va sp ret (view b) (view d)) := by
  exact CopyGuard.AwayPlan.slot
    (Kernel.Proofs.ExecAway.Kernel.Proofs.Direct.SlotModel.Selected.mapCheckedPhysS sel he dma h mem) s

end Kernel.Proofs.Direct.SlotModel.Selected

copy_other_replay Kernel.Proofs.CopyTrack [] in
  Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.execFirstPageBack
  Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.execNextPageCall
  Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.execPageBack
  Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.execPageExit
  Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.ExecElfReturn.first
  Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.ExecElfReturn.short

fs_handler [
  Kernel.Proofs.Direct.SlotModel.Selected.mapCheckedPhysS =>
    Kernel.Proofs.Direct.SlotModel.Selected.mapCheckedPhysExec
] in Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.ExecLoaded.branchQ
