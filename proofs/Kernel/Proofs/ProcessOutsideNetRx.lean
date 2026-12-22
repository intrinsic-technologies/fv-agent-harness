import Kernel.Proofs.ProcessOutsideNetRxPath
import Kernel.Proofs.ProcessOutsidePlan
import Kernel.Proofs.ProcessOutsideVisits
import Kernel.Proofs.ProcessSwitchNet

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside.Net
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open SlotModel.SysTransition (IssuedCall)
open SlotModel.NetRow (serviceSlot RxResident rxCallCutOfEntry)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000

outside_cost Kernel.Proofs.OutsideNet [] in
  Kernel.Proofs.Direct.SlotModel.NetRow.rxAnswerPlanGuard

theorem receive {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} {i : Fin 16} {j n t : Nat} {ip : Addr}
    (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (nr : regRax (traceWith e sig b j).cpu = 35)
    (svc : Transport.service KernelLinkMap.pinned (traceWith e sig b) j)
    (lt : j < t) : Cut w e sig b j i t := by
  obtain rfl := serviceSlot ent.src svc
  have service := LiveReplay.Checked.Kernel.Proofs.Direct.NetRun.DenialVisit.PhysicalEntry.serviceEntry ent
  have queue := LiveReplay.Checked.Kernel.Proofs.Direct.NetRun.DenialVisit.PhysicalEntry.queue ent
  have resident : RxResident e sig b j (traceWith e sig b j) := by
    intro online
    obtain ⟨_,h,_,managed⟩ := queue.1 online
    exact ⟨h,managed.toMarked.toBetween.toResident⟩
  obtain ⟨_,_,plan⟩ :=
    Kernel.Proofs.OutsideNet.Kernel.Proofs.Direct.SlotModel.NetRow.rxAnswerPlanGuard
      (ProcessSwitch.handlerEntry ent) call svc nr (rxCallCutOfEntry service call resident)
  exact fromPlan ent lt plan.toPrefix (Preserves.of_step fun _ h => metadata h.2)
    (fun _ stop => .answer stop.2)

end Kernel.Proofs.Direct.ProcessOutside.Net
