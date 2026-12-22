import Kernel.Proofs.UserCopyExecLeaf
import Kernel.Proofs.UserCopyExecCopy
import Kernel.Proofs.FamilyExecSlotStrings

variable [Kernel.Proofs.NetworkConfig]

set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

copy_other_replay Kernel.Proofs.CopyTrack [] in
  Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.execStringCall
  Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.execStringBack
  Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.execVectorCallP
  Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.execVectorBack

fs_handler [
  Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.ExecStackState.copyPlanS =>
    Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.ExecStackState.copyPlanChecked
] in
  Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.ExecMapped.stackPlanQ

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Fin 16}
  {a b d : PlatformState} {k j n t : Nat} {ip : Addr}

theorem ExecMapped.stackPlanChecked (v : ExecMapped w e sig b i j a n t d)
    (cut : CommitInput w e sig b k i ip j a) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig
      (CopyGuard.WithSite e sig i (ExecStackTickS i w e sig)) cost t d (fun l f =>
      ExecVectors w e sig b i j a n l f ∧
        Frame (fun p => Window 0x62a9c0 22 p ∨ RunService.CounterBytes p ∨ EgressRun.TxIndices p)
          d.cpu.external f.cpu.external) :=
  Kernel.Proofs.CopyTrack.Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.ExecMapped.stackPlanQ v cut

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
