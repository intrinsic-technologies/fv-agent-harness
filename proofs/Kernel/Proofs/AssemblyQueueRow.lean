import Kernel.Proofs.AssemblyQueueVisit

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.DenialVisit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Assembly Kernel.Proofs.Direct.Assembly.Slice
open SlotModel.SysTransition (IssuedCall)
open RunGuardCold (ParkLocal)
set_option autoImplicit false

def QueueRow (accepts : RowTest) (stop : RowPost) : Prop :=
  ∀ {w e sig b k i n ip}, PhysicalEntry ServiceVisits w e sig b k i → IssuedCall w e sig b k i n ip →
    accepts (regRax (traceWith e sig b k).cpu).toNat i (traceWith e sig b) k →
    QueueCut e sig b k (traceWith e sig b k) →
    PhysicalPlan VisitInvariant w e sig b (fun l y =>
      stop w e sig b k i l y ∧ Transfer (traceWith e sig b) k l ∧
      ParkLocal (traceWith e sig b) l y ∧ QueueCut e sig b l y)
      (k+1) (traceWith e sig b (k+1))

def QueueTrap : Prop :=
  ∀ {w e sig b k i}, PhysicalEntry ServiceVisits w e sig b k i →
    UserRun.AtTrap w sig (k+1) i (traceWith e sig b (k+1)) →
    QueueCut e sig b k (traceWith e sig b k) →
    PhysicalPlan VisitInvariant w e sig b (fun l y =>
      Scanned w e sig b k l y ∧ ParkLocal (traceWith e sig b) l y ∧ QueueCut e sig b l y)
      (k+1) (traceWith e sig b (k+1))

end Kernel.Proofs.Direct.NetRun.DenialVisit
