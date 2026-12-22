import Kernel.Proofs.ProcessFileBytesRegion
import Kernel.Proofs.ProcessFilePoolPlanSpec
import Kernel.Proofs.ProcessFilesArrival
import Kernel.Proofs.ProcessFilesDenied

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFileBytes
open X86.Machine Kernel.Spec Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open Kernel.Proofs.Checked.Execution
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open SlotModel.SysTransition (IssuedCall)
open RunGuardCold.Fresh (RepliedW)
open Assembly.Slice (AnswerStop)
set_option autoImplicit false

def Dispatch : Prop :=
  ∀ {w e sig b j i n ip num}, PhysicalEntry LiveQueueVisits w e sig b j i →
    IssuedCall w e sig b j i n ip → nr (traceWith e sig b) j = num → num < 34 →
    Resume.PrefixPlan e sig ProcessFilePool.Tick (j+1) (traceWith e sig b (j+1))
      (ProcessFiles.Arrived w e sig b j i ip num)

def Permitted (num : Nat) : Prop :=
  ∀ {w e sig b j i n ip l h}, PhysicalEntry LiveQueueVisits w e sig b j i →
    IssuedCall w e sig b j i n ip → ProcessFiles.Arrived w e sig b j i ip num l h →
    ProcessRun.field (traceWith e sig b j) i ProcessRun.lm.procFsCapOff ≠ 0 →
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (fun _ a _ _ => a.cpu.CPL = 0) cost l h (fun t c =>
      RepliedW w e sig b j i ip t c ∧ (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock ∧
      ∀ u : Files.Inode, 0 < Files.size c.cpu.external u →
        Span e sig (fun _ a d _ => Frame (Region u) a.cpu.external d.cpu.external) l h t c)

end Kernel.Proofs.Direct.ProcessFileBytes
