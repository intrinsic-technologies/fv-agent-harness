import Kernel.Proofs.ScheduleRunQueueRetryIO
import Kernel.Proofs.ScheduleRunQueueWait
import Kernel.Proofs.ScheduleRunQueuePoll
import Kernel.Proofs.AssemblyRetryLocal
import Kernel.Proofs.AssemblyQueueCut
import Kernel.Proofs.RunServiceAssembly

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open NetRun.DenialVisit (ServiceParent VisitInvariant AtCut WaitSlotAt QueueCut)
open SlotModel.Schedule (roundSlot)
open SlotModel.SysTransition (procWord)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def ParkQueueDispatcher : Prop :=
  ∀ {w e sig b start u ret idle first n flag k x j a},
    AtCut VisitInvariant w e sig b start j a →
    ParkHandler w e sig b u ret idle first n flag k x j a →
    RunGuardCold.ParkPrefix first n x.cpu.external →
    WaitSlotAt (roundSlot first n) a →
    (roundSlot first n = 0 →
      (procWord (roundSlot first n) x.cpu.external 14).toNat ∈ [0,1,2,3,30] →
      Transport.blockedRetry FsRun.lm pin (traceWith e sig b) j) →
    RankedVisitInputs a → ServiceParent a.cpu.external →
    QueueCut e sig b j a →
    ∃ m, 0 < m ∧ Resume.PlanCost e sig (PhysicalParkTick VisitInvariant w e sig b) m j a
      (fun l y => ParkReturn w e sig b u ret idle flag
        (procWord (roundSlot first n) x.cpu.external 14) j a m l y ∧
        ServiceParent y.cpu.external ∧ RankedVisitInputs y ∧ QueueCut e sig b l y)

end Kernel.Proofs.Direct.RunGuardCold

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun.DenialVisit (VisitInvariant AtCut WaitSlotAt ServiceParent QueueCut)
open Kernel.Proofs.Direct.RunGuardCold (ParkHandler ParkReturn PhysicalParkTick RankedVisitInputs)
open Kernel.Proofs.Direct.SlotModel.Schedule (roundSlot)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

omit [Kernel.Proofs.NetworkConfig] in
theorem queueCounters {m n : Ram} (fr : Frame (Window 0x62a9e4 8) m n) :
    Frame RunService.CounterBytes m n :=
  fr.mono fun _ hp => by
    unfold RunService.CounterBytes Window at hp
    unfold Window
    omega

omit [Kernel.Proofs.NetworkConfig] in
theorem queueIndices {m n : Ram} (fr : Frame (Window 0x62a9e4 8) m n) :
    Frame EgressRun.TxIndices m n :=
  fr.mono fun _ hp => by
    unfold EgressRun.TxIndices Window at hp
    unfold Window
    omega

theorem retryQueueDispatcher : RunGuardCold.ParkQueueDispatcher := by
  intro w e sig b start u ret idle first n flag k x j a cut p prev slot service ready parent queue
  have pick : ∃ m, 0 < m ∧ Resume.PlanCost e sig (PhysicalParkTick VisitInvariant w e sig b)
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
      exact RetryAt.wait4Queue cut p h slot service
    · rw [h] at service ⊢
      exact RetryAt.pollQueue cut p h slot service
  obtain ⟨m,pos,path⟩ := pick
  refine ⟨m,pos,path.weaken ?_⟩
  rintro l y ⟨h,mem,fr⟩
  exact ⟨h,mem.parent parent,mem.ranked p h ready,
    queue.guarded p.facts.boot p.facts.common.device.scheduled
      (h.history.map fun _ _ _ _ _ hit => hit.2.2.2.2.1) (queueCounters fr) (queueIndices fr)⟩

end Kernel.Proofs.Direct.SlotModel.SysTransition
