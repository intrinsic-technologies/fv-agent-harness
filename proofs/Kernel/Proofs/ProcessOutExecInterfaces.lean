import Kernel.Proofs.ProcessOutsideRows
import Kernel.Proofs.ProcessFilesSurvive
import Kernel.Proofs.AssemblyExecFrontPost
import Kernel.Proofs.FamilyExecCommitImage
import Kernel.Proofs.AssemblySliceCostRelease

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside.Exec
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open SlotModel.SysTransition (IssuedCall)
open SlotModel.ProcessRun.Family (CommitInput ExecReplyWords AtImageCall ExecImageVisit)
open SlotModel.FaultDispatch (ExitStack)
open ProcessFiles (Survive)
set_option autoImplicit false
set_option maxRecDepth 8192

def Front : Prop :=
  ∀ {w e sig b j i n ip t}, PhysicalEntry LiveQueueVisits w e sig b j i →
    IssuedCall w e sig b j i n ip → (regRax (traceWith e sig b j).cpu).toNat = 23 →
    CoveredPrefix e sig b t → j < t → Cut w e sig b j i t ∨
    ∃ l, j < l ∧ l < t ∧ Between (traceWith e sig b) (j+1) l ∧
      CommitInput w e sig b j i ip l (traceWith e sig b l) ∧ i ≠ 0 ∧
      (∃ m, SlotModel.ProcessRun.ExecPre.InodeSource (traceWith e sig b l).cpu.external m ∧ m ≠ 2) ∧
      ExecReplyWords i (traceWith e sig b l).cpu.external

def ImageFiles : Prop :=
  ∀ {w e sig b k i j a n l c}, valid w →
    AtImageCall w e sig b i a l c → ExecImageVisit w e sig b k i j a n l c →
    Survive a.cpu.external c.cpu.external ∧
      Frame c6iMetalLayout.ramfsPool.contains a.cpu.external c.cpu.external

def ReleaseFiles : Prop :=
  ∀ {w e sig s i ad ret j a l c}, valid w → ExitStack ad →
    SlotModel.ReleaseVisit w e sig s i ad ret j a l c →
    Survive a.cpu.external c.cpu.external ∧
      Frame c6iMetalLayout.ramfsPool.contains a.cpu.external c.cpu.external

end Kernel.Proofs.Direct.ProcessOutside.Exec
