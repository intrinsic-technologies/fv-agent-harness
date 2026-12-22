import Kernel.Proofs.VisitTokenQueue
import Kernel.Proofs.UserCopyTokenPlan
import Kernel.Proofs.UserCopyRandomQueue

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.CopyGuard
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Assembly.Slice (AnswerStop)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

theorem tokenQueue : QueueRow
    (fun r _ s k => r = 36 ∧ Transport.service KernelLinkMap.pinned s k) AnswerStop := by
  intro w e sig b k i n ip entry call ok src
  obtain ⟨num,svc⟩ := ok
  have nr : regRax (traceWith e sig b k).cpu = 36 := BitVec.eq_of_toNat_eq (by simpa using num)
  obtain rfl := SlotModel.NetRow.serviceSlot entry.src svc
  have visit := entry.backedVisit.forgetBacking
  obtain ⟨m,pos,path⟩ := SlotModel.TokenRow.tokenTypedLocalU visit call nr svc
  have run := SlotModel.RandomRow.liftCallU visit call nr (Caller.PlanCost.history path)
  refine ⟨m,pos,(Caller.PlanCost.history run).weaken ?_⟩
  rintro l d ⟨span,_,steps,_,r,cost,cpos,pick,res,keep,filter⟩
  exact SlotModel.TokenRow.finishQueue entry svc span cpos pick res keep filter
    (src.fresh entry steps fun hit => (SlotModel.RandomRow.CallTick.guarded entry.here.boot.1 hit).toQuietCpu)

end Kernel.Proofs.Direct.CopyGuard
