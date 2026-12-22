import Kernel.Proofs.ScheduleRunQueuePollFrame
import Kernel.Proofs.AssemblyRetryCarry
import Kernel.Proofs.FamilyWait4SlotKeep
import Kernel.Proofs.SysTransitionWriteParkTypedServiceAccess

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun.DenialVisit (VisitInvariant AtCut WaitSlotAt)
open Kernel.Proofs.Direct.RunGuardCold (ParkHandler ParkReturn PhysicalParkTick)
open Kernel.Proofs.Direct.SlotModel.Schedule (roundSlot)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

theorem RetryAt.pollQueue :
  ∀ {w e sig b start u ret idle first n flag k x j a},
    AtCut VisitInvariant w e sig b start j a →
    ParkHandler w e sig b u ret idle first n flag k x j a →
    procWord (roundSlot first n) x.cpu.external 14 = 30 →
    WaitSlotAt (roundSlot first n) a →
    (roundSlot first n = 0 → (30 : Addr).toNat ∈ [0,1,2,3,30] →
      Transport.blockedRetry FsRun.lm pin (traceWith e sig b) j) →
    ∃ m, 0 < m ∧ Resume.PlanCost e sig (PhysicalParkTick VisitInvariant w e sig b) m j a
      (fun l y => ParkReturn w e sig b u ret idle flag 30 j a m l y ∧ RetryMemory a y ∧
        Frame (Window 0x62a9e4 8) a.cpu.external y.cpu.external) := by
  intro w e sig b start u ret idle first n flag k x j a cut h nr _ service
  obtain ⟨m,pos,plan⟩ := Borrow.Poll.pollServiceQueue cut h nr service
  refine ⟨m,pos,plan.weaken ?_⟩
  rintro l y ⟨out,fr⟩
  exact ⟨out,RetryMemory.ofFrame (fr.mono fun _ hp => .inl hp),fr.mono fun _ hp => .inr hp⟩

end Kernel.Proofs.Direct.SlotModel.SysTransition
