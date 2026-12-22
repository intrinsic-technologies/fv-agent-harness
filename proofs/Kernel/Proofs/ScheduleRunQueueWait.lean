import Kernel.Proofs.AssemblyRetryCarry
import Kernel.Proofs.FamilyWait4SlotKeep

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun.DenialVisit (VisitInvariant AtCut WaitSlotAt ServiceParent)
open Kernel.Proofs.Direct.RunGuardCold (ParkHandler ParkReturn PhysicalParkTick)
open Kernel.Proofs.Direct.SlotModel.Schedule (roundSlot retrySp)
open Kernel.Proofs.Direct.FamilyWait4 (Stack)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem RetryAt.wait4Queue :
    ∀ {w e sig b start u ret idle first n flag k x j a},
      AtCut VisitInvariant w e sig b start j a →
      ParkHandler w e sig b u ret idle first n flag k x j a →
      procWord (roundSlot first n) x.cpu.external 14 = 24 →
      WaitSlotAt (roundSlot first n) a →
      (roundSlot first n = 0 → (24 : Addr).toNat ∈ [0,1,2,3,30] →
        Transport.blockedRetry FsRun.lm pin (traceWith e sig b) j) →
      ∃ m, 0 < m ∧ Resume.PlanCost e sig (PhysicalParkTick VisitInvariant w e sig b) m j a
        (fun l y => ParkReturn w e sig b u ret idle flag 24 j a m l y ∧ RetryMemory a y ∧
          Frame (Window 0x62a9e4 8) a.cpu.external y.cpu.external) := by
  intro w e sig b start u ret idle first n flag k x j a cut h nr slot _
  obtain ⟨m,pos,raw⟩ := waitParkCaseTypedSKeep h nr slot
  have plan := raw.history.weaken (S := fun l y =>
      ParkReturn w e sig b u ret idle flag 24 j a m l y ∧ RetryMemory a y ∧
        Frame (Window 0x62a9e4 8) a.cpu.external y.cpu.external) (by
    rintro l y ⟨sp,_,out,fr⟩
    refine ⟨out,⟨waitReapMemory out fr,?_⟩,?_⟩
    · intro initial
      exact sp.fold (fun _ c => ServiceParent c.cpu.external) initial
        fun _ _ _ _ old _ hit => waitParentStep cut.boot.1 hit old
    · have stack : Stack (retrySp idle) := .inr (retrySp.choice idle)
      apply fr.mono
      intro p hp
      unfold Window at hp
      exact kept0_intro stack (.inl (by omega)) fun v _ => by have := v.isLt; omega)
  have act := cut.actual
  subst a
  refine ⟨m,pos,(parkGuardedPlan cut.boot cut.covered h.facts.common.device h.facts.registered
    cut.balance (cut.extra h.facts.seen).calibrated cut.held plan
    (fun hit => ⟨waitRaw (CodeCheck.dropWait hit.1),hit.2⟩) (slotStores_nic cut.boot.1)
    (fun _ span edge hit => waitAccess cut.boot span edge hit h.facts.back)
    (fun _ _ edge hit => waitRoles cut.boot edge ⟨CodeCheck.dropWait hit.1,hit.2⟩)).map
    fun _ _ _ _ _ hit => ⟨hit.1,hit.2.2.1⟩⟩

end Kernel.Proofs.Direct.SlotModel.SysTransition
