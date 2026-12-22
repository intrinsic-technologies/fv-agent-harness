import Kernel.Proofs.ProcessFilePoolVisitsSpec
import Kernel.Proofs.ProcessFilesRouted

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFilePool

open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Proofs.Checked.Execution
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open SlotModel.SysTransition (IssuedCall)
open Assembly.Slice (AnswerStop)
set_option autoImplicit false

def Tick : Check := fun _ x y _ =>
  x.cpu.CPL = 0 ∧ Frame FsRun.TableBytes x.cpu.external y.cpu.external ∧
    Frame c6iMetalLayout.ramfsPool.contains x.cpu.external y.cpu.external

def NumberPlan (num : Nat) : Prop :=
  ∀ {w e sig b j i n ip}, PhysicalEntry LiveQueueVisits w e sig b j i →
    IssuedCall w e sig b j i n ip → ProcessView.nr (traceWith e sig b) j = num →
    Resume.PrefixPlan e sig Tick (j+1) (traceWith e sig b (j+1)) (AnswerStop w e sig b j i)

def Dispatch : Prop :=
  ∀ {w e sig b j i n ip num}, IssuedCall w e sig b j i n ip →
    ProcessView.nr (traceWith e sig b) j = num → num < 34 →
    Resume.PrefixPlan e sig (fun k a c o =>
      ProcessFiles.Prior (SlotModel.SysTransition.Driver.Framed.Prefix w e sig) k a c o ∧
      Frame FsRun.Metadata a.cpu.external c.cpu.external)
      (j+1) (traceWith e sig b (j+1)) (ProcessFiles.Routed w e sig b j i ip num)

end Kernel.Proofs.Direct.ProcessFilePool
