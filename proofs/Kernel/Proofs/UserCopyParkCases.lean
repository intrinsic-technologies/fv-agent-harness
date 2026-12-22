import Kernel.Proofs.UserCopyParkIO
import Kernel.Proofs.UserCopyCallerPoll
import Kernel.Proofs.UserCopyCallerWait
import Kernel.Proofs.ScheduleRunQueueDispatch

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition.CopyRetry
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun.DenialVisit (VisitInvariant AtCut WaitSlotAt ServiceParent)
open Kernel.Proofs.Direct.RunGuardCold (ParkHandler ParkReturn PhysicalParkTick)
open Kernel.Proofs.Direct.SlotModel.Schedule (roundSlot retrySp)
open Kernel.Proofs.Direct.FamilyWait4 (Stack)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem wait4Queue : RetryAtIO 24 := by
  intro w e sig b start u ret idle first n flag k x j a cut h _ nr slot _
  obtain ⟨m,pos,raw⟩ := CopyGuard.waitParkCaseTypedSKeep h nr slot
  have plan := raw.history.weaken (S := fun l y =>
      ParkReturn w e sig b u ret idle flag 24 j a m l y ∧ RetryMemory a y ∧
        Frame (Window 0x62a9e4 8) a.cpu.external y.cpu.external) (by
    rintro l y ⟨sp,_,out,fr⟩
    refine ⟨out,⟨waitReapMemory out fr,?_⟩,?_⟩
    · intro initial
      exact sp.fold (fun _ c => ServiceParent c.cpu.external) initial
        fun _ _ _ _ old _ hit => waitParentStep cut.boot.1 hit.1 old
    · have stack : Stack (retrySp idle) := .inr (retrySp.choice idle)
      apply fr.mono
      intro p hp
      unfold Window at hp
      exact kept0_intro stack (.inl (by omega)) fun v _ => by have := v.isLt; omega)
  have act := cut.actual
  subst a
  refine ⟨m,pos,(parkGuardedPlan cut.boot cut.covered h.facts.common.device h.facts.registered
    cut.balance (cut.extra h.facts.seen).calibrated cut.held plan
    (fun hit => ⟨waitRaw (CodeCheck.dropWait hit.1.1),hit.1.2⟩) (slotStores_nic cut.boot.1)
    (fun _ span edge hit => waitAccess cut.boot (span.map fun _ _ _ _ _ t => t.1) edge hit.1 h.facts.back)
    (fun _ _ edge hit => waitRoles cut.boot edge ⟨CodeCheck.dropWait hit.1.1,hit.1.2⟩)).map
    fun _ _ _ _ _ hit => ⟨⟨hit.1,hit.2.1.2.1⟩,hit.2.2⟩⟩

theorem pollQueue : RetryAtIO 30 := by
  intro w e sig b start u ret idle first n flag k x j a cut h _ nr _ service
  obtain ⟨m,pos,plan⟩ := CopyGuard.pollServiceQueue cut h nr service
  refine ⟨m,pos,plan.weaken ?_⟩
  rintro l y ⟨out,fr⟩
  exact ⟨out,RetryMemory.ofFrame (fr.mono fun _ hp => .inl hp),fr.mono fun _ hp => .inr hp⟩

end Kernel.Proofs.Direct.SlotModel.SysTransition.CopyRetry

namespace Kernel.Proofs.Direct.CopyGuard
open RunGuardCold
open SlotModel.SysTransition (queueCounters queueIndices RetryMemory)
open SlotModel.SysTransition.CopyRetry (RetryAtIO wait4Queue pollQueue)
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open NetRun.DenialVisit (ServiceParent VisitInvariant AtCut WaitSlotAt QueueCut)
open SlotModel.Schedule (roundSlot)
open SlotModel.SysTransition (procWord)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem retryQueueDispatcher :
  ∀ {w e sig b start u ret idle first n flag k x j a},
    AtCut VisitInvariant w e sig b start j a →
    Active (traceWith e sig b) (roundSlot first n) j →
    ParkHandler w e sig b u ret idle first n flag k x j a →
    RunGuardCold.ParkPrefix first n x.cpu.external →
    WaitSlotAt (roundSlot first n) a →
    (roundSlot first n = 0 →
      (procWord (roundSlot first n) x.cpu.external 14).toNat ∈ [0,1,2,3,30] →
      Transport.blockedRetry FsRun.lm pin (traceWith e sig b) j) →
    RankedVisitInputs a → ServiceParent a.cpu.external →
    QueueCut e sig b j a →
    ∃ m, 0 < m ∧ Resume.PlanCost e sig
      (WithBoundary e sig b (PhysicalParkTick VisitInvariant w e sig b)) m j a
      (fun l y => ParkReturn w e sig b u ret idle flag
        (procWord (roundSlot first n) x.cpu.external 14) j a m l y ∧
        ServiceParent y.cpu.external ∧ RankedVisitInputs y ∧ QueueCut e sig b l y) := by
  intro w e sig b start u ret idle first n flag k x j a cut active p prev slot service ready parent queue
  have pick : ∃ m, 0 < m ∧ Resume.PlanCost e sig
      (WithSite e sig (roundSlot first n) (PhysicalParkTick VisitInvariant w e sig b))
      m j a (fun l y => ParkReturn w e sig b u ret idle flag
        (procWord (roundSlot first n) x.cpu.external 14) j a m l y ∧ RetryMemory a y ∧
        Frame (Window 0x62a9e4 8) a.cpu.external y.cpu.external) := by
    obtain ⟨_,saved⟩ := p.entry.saved
    have eligible := saved.number
    simp only [Assembly.Slice.RetryNumber, List.mem_cons, List.not_mem_nil, or_false] at eligible
    rcases eligible with h | h | h | h | h | h
    · rw [h] at service ⊢
      exact RetryAtIO.read cut p prev h slot service
    · rw [h] at service ⊢
      exact RetryAtIO.write cut p prev h slot service
    · rw [h] at service ⊢
      exact RetryAtIO.readv cut p prev h slot service
    · rw [h] at service ⊢
      exact RetryAtIO.writev cut p prev h slot service
    · rw [h] at service ⊢
      exact wait4Queue cut p prev h slot service
    · rw [h] at service ⊢
      exact pollQueue cut p prev h slot service
  obtain ⟨m,pos,path⟩ := pick
  refine ⟨m,pos,(onTrace path cut.actual cut.covered active (fun t => t.1.priv)).weaken ?_⟩
  rintro l y ⟨h,mem,fr⟩
  exact ⟨h,mem.parent parent,mem.ranked p h ready,
    queue.guarded p.facts.boot p.facts.common.device.scheduled
      (h.history.map fun _ _ _ _ _ hit => hit.2.2.2.2.1) (queueCounters fr) (queueIndices fr)⟩

end Kernel.Proofs.Direct.CopyGuard
