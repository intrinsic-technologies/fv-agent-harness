import Kernel.Proofs.ProcessOutsideRows
import Kernel.Proofs.ProcessFilesArrival
import Kernel.Proofs.ProcessFilesWide

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open ProcessFiles
open SlotModel.SysTransition (IssuedCall)
set_option autoImplicit false
set_option maxRecDepth 8192

def Enter : Prop :=
  ∀ {w e sig b j i n ip t num}, PhysicalEntry LiveQueueVisits w e sig b j i →
    IssuedCall w e sig b j i n ip → (regRax (traceWith e sig b j).cpu).toNat = num →
    num < 34 → j < t →
    Between (traceWith e sig b) (j+1) t ∨
      ∃ l, j < l ∧ l < t ∧ Between (traceWith e sig b) (j+1) l ∧
        ProcessFiles.Arrived w e sig b j i ip num l (traceWith e sig b l)

def WideReply : Prop :=
  ∀ {w e sig b j i n ip l t}, PhysicalEntry LiveQueueVisits w e sig b j i →
    IssuedCall w e sig b j i n ip →
    RunGuardCold.Fresh.RepliedW w e sig b j i ip l (traceWith e sig b l) →
    (view (traceWith e sig b l)).regs[0] ≠ KernelObjects.Dispatch.kBlock →
    j+1+1 ≤ l → l ≤ t → Between (traceWith e sig b) (j+1) l → Cut w e sig b j i t

def Deny : Prop :=
  ∀ {w e sig b j i n ip t}, PhysicalEntry LiveQueueVisits w e sig b j i →
    IssuedCall w e sig b j i n ip → CheckedNumber (regRax (traceWith e sig b j).cpu).toNat →
    ProcessRun.field (traceWith e sig b j) i ProcessRun.lm.procFsCapOff = 0 →
    j < t → Cut w e sig b j i t

end Kernel.Proofs.Direct.ProcessOutside
