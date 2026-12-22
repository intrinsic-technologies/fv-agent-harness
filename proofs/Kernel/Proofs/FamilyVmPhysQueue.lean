import Kernel.Proofs.FamilyVmPhysEnd
import Kernel.Proofs.FamilyVmUnmapQueue
import Kernel.Proofs.AssemblyQueueRow
import Kernel.Proofs.VisitPidQueue

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct.NetRun.DenialVisit
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
  {k : Nat} {i : Fin 16}

theorem endQueue {K : Fin 16 → Addr → Prop}
    (saved : ∀ {s : Fin 16} {p : Addr}, s ≠ 0 → SlotModel.SysTransition.SavedFrame 0 p → K s p)
    (fd : ∀ {s v : Fin 16} {p : Addr}, SlotModel.ProcessRun.fdBytes v p → K s p)
    (drv : ∀ {s : Fin 16} {p : Addr}, RunService.DriverWord p → K s p)
    (filt : ∀ {s : Fin 16} {p : Addr}, Window 0x62a9c0 22 p → K s p)
    (tx : ∀ {s : Fin 16} {p : Addr}, EgressRun.TxIndices p → K s p)
    (ctr : ∀ {s : Fin 16} {p : Addr}, RunService.CounterBytes p → K s p)
    (entry : PhysicalEntry ServiceVisits w e sig b k i)
    (src : QueueCut e sig b k (traceWith e sig b k))
    (plan : PhysicalPlan VisitInvariant w e sig b (MemEnd K w e sig b k i) (k+1) (traceWith e sig b (k+1))) :
    PhysicalPlan VisitInvariant w e sig b (fun l y => Assembly.Slice.AnswerStop w e sig b k i l y ∧
      Transfer (traceWith e sig b) k l ∧ RunGuardCold.ParkLocal (traceWith e sig b) l y ∧
      QueueCut e sig b l y)
      (k+1) (traceWith e sig b (k+1)) := by
  obtain ⟨m,pos,p⟩ := plan
  refine ⟨m,pos,p.history.weaken ?_⟩
  rintro l y ⟨path,_,ans,tr,priv,run,roles,keep,guarded,_⟩
  exact ⟨ans,tr,Memory.memoryLocal entry path priv run roles (fun ne => keep _ fun _ h => saved ne h)
    (fun v _ => keep _ fun _ h => fd h) (keep _ fun _ h => drv h) (keep _ fun _ h => filt h),
    Memory.memoryQueueCut entry src guarded (keep _ fun _ h => drv h) (keep _ fun _ h => ctr h)
      (keep _ fun _ h => tx h)⟩

theorem endQueueB (entry : PhysicalEntry ServiceVisits w e sig b k i)
    (src : QueueCut e sig b k (traceWith e sig b k))
    (plan : PhysicalPlan VisitInvariant w e sig b (MemEnd KB w e sig b k i) (k+1) (traceWith e sig b (k+1))) :
    PhysicalPlan VisitInvariant w e sig b (fun l y => Assembly.Slice.AnswerStop w e sig b k i l y ∧
      Transfer (traceWith e sig b) k l ∧ RunGuardCold.ParkLocal (traceWith e sig b) l y ∧
      QueueCut e sig b l y)
      (k+1) (traceWith e sig b (k+1)) :=
  endQueue (fun ne h => Memory.savedKeepB ne h) (fun h => Memory.fdKeepB h) (fun h => driverB h)
    (fun h => Memory.filterKeepB h) (fun h => Memory.txKeepB h) (fun h => Memory.counterKeepB h) entry src plan

theorem endQueueU (entry : PhysicalEntry ServiceVisits w e sig b k i)
    (src : QueueCut e sig b k (traceWith e sig b k))
    (plan : PhysicalPlan VisitInvariant w e sig b (MemEnd KU w e sig b k i) (k+1) (traceWith e sig b (k+1))) :
    PhysicalPlan VisitInvariant w e sig b (fun l y => Assembly.Slice.AnswerStop w e sig b k i l y ∧
      Transfer (traceWith e sig b) k l ∧ RunGuardCold.ParkLocal (traceWith e sig b) l y ∧
      QueueCut e sig b l y)
      (k+1) (traceWith e sig b (k+1)) :=
  endQueue (fun ne h => Memory.savedKeepU ne h) (fun h => Memory.fdKeepU h) (fun h => driverKept h)
    (fun h => Memory.filterKeepU h) (fun h => Memory.txKeepU h) (fun h => Memory.counterKeepU h) entry src plan

theorem memoryQueueRow : QueueRow (fun r _ _ _ => 18 ≤ r ∧ r ≤ 20) Assembly.Slice.AnswerStop := by
  intro w e sig b j i n ip entry call ok src
  have ent := entry.backedVisit.forgetBacking
  have three : (regRax (traceWith e sig b j).cpu).toNat = 18 ∨
      (regRax (traceWith e sig b j).cpu).toNat = 19 ∨ (regRax (traceWith e sig b j).cpu).toNat = 20 := by
    omega
  rcases three with ok | ok | ok
  · exact endQueueB entry src (brkEnd ent call ok)
  · rcases mmapCover i (traceWith e sig b) j with h | h | h | h | h | h | h | h | h | h | h | h | h
    · have nr : regRax (traceWith e sig b j).cpu = 19 := BitVec.eq_of_toNat_eq (by rw [ok]; rfl)
      obtain ⟨cost,sz,plan⟩ := SysTransition.History.framedPidAnswer call
        fun ent => SysTransition.History.framedAnswerPlan ent call.env
          (Phys.Framed.mmapRejectedAnswer ent.origin nr h)
      exact SysTransition.GetpidRow.framedAnswerQueue entry
        (SysTransition.GetpidRow.debugProtection entry.here.boot) call
        (fun raw => by rw [nr] at raw; exact absurd raw (by decide))
        (by unfold mmapRejectCost at sz; omega) src plan
    · exact endQueueU entry src (misalignedEnd ent call ⟨ok,h⟩)
    · exact endQueueU entry src (outsideEnd ent call ⟨ok,h⟩)
    · exact endQueueU entry src (tooLongEnd ent call ⟨ok,h⟩)
    · exact endQueueB entry src (smallEnd ent call ⟨ok,h⟩)
    · exact endQueueU entry src (hugeMisalignedEnd ent call ⟨ok,h⟩)
    · exact endQueueU entry src (hugeAboveEnd ent call ⟨ok,h⟩)
    · exact endQueueU entry src (hugeTooLongEnd ent call ⟨ok,h⟩)
    · exact endQueueB entry src (hugeAllocEnd ent call ⟨ok,h⟩)
    · exact endQueueU entry src (hugeShortEnd ent call ⟨ok,h⟩)
    · exact endQueueU entry src (hugeEmptyEnd ent call ⟨ok,h⟩)
    · exact endQueueB entry src (freeAllocEnd ent call ⟨ok,h⟩)
    · exact endQueueB entry src (pageAllocEnd ent call ⟨ok,h⟩)
  · exact endQueueU entry src (munmapEnd ent call ok)

end Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
