import Kernel.Proofs.UserCopyExecMap
import Kernel.Proofs.UserCopyExecInode

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotModel.UserAlloc.Vm (PLogR)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 4000000

variable {i : Fin 16} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {k j n l : Nat} {ip : Addr}

omit [Kernel.Proofs.NetworkConfig] in
theorem ExecImageVisit.unmapPlanChecked [Kernel.Proofs.NetworkConfig] (v : ExecImageVisit w e sig b k i j a n l c)
    (cut : CommitInput w e sig b k i ip j a) :
    Resume.PlanCost e sig (CopyGuard.WithSite e sig i (PLogR w e sig))
      131115 l c (ExecUnmapped w e sig b i l c) :=
  CopyGuard.AwayPlan.slot
    (Kernel.Proofs.ExecAway.Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.ExecImageVisit.unmapPlanS v cut) i

fs_handler [
  Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.ExecImageVisit.unmapPlanS =>
    Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.ExecImageVisit.unmapPlanChecked
] in Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.ExecImageVisit.loadQ

theorem ExecImageVisit.loadChecked (v : ExecImageVisit w e sig b k i j a n l c)
    (cut : CommitInput w e sig b k i ip j a) (hb : Booted pin w e b) :
    ∃ cost, Resume.PlanCost e sig (CopyGuard.WithSite e sig i (ExecBodyStep w e sig b i)) cost l c
      (fun q y => ExecLoadOutcome w e sig b i j a n q y ∧
        Frame ExecLoadQueueBytes c.cpu.external y.cpu.external) :=
  Kernel.Proofs.CopyTrack.Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.ExecImageVisit.loadQ v cut hb

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
