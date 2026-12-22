import Kernel.Proofs.VisitRefusal
import Kernel.Proofs.VisitPidQueue

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.DenialVisit.VisitRefusal
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Assembly Kernel.Proofs.Direct.Assembly.Slice
open Kernel.Proofs.Direct.NetRun.DenialVisit
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem refusedQueue : QueueRow (fun r _ s k => Refused r s k) AnswerStop := by
  intro w e sig b j i n ip entry call ok qc
  have h : Refused (regRax (traceWith e sig b j).cpu).toNat (traceWith e sig b) j := ok
  obtain ⟨r,m,cost,pos,deny,path⟩ :=
    Kernel.Proofs.Direct.SlotModel.SysTransition.History.VisitRefusal.refusalPlan call h
  have hb := entry.here.boot
  exact Kernel.Proofs.Direct.SlotModel.SysTransition.GetpidRow.framedAnswerQueue entry
    (fun act d en pre => Kernel.Proofs.Direct.NetRun.debugDeliveryProtected hb act d en pre)
    call deny pos qc path

end Kernel.Proofs.Direct.NetRun.DenialVisit.VisitRefusal
