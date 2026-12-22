import Kernel.Proofs.ProcessFileBytesIO
import Kernel.Proofs.ProcessOutsideRead
import Kernel.Proofs.ProcessOutScheduleReadPlan
import Kernel.Proofs.ProcessFilePoolAnswer

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFileBytes
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.SysTransition (IssuedCall)
open RunGuardCold.Fresh
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open ProcessOutside (InodeTick widenWrite)
open ProcessOutside.ScheduleProof.Read (freshSpan)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c : PlatformState} {j n k l : Nat} {i : Fin 16} {ip : Addr}

theorem readBody (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (arrived : ProcessFiles.Arrived w e sig b j i ip 0 k c) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig InodeTick cost k c (RepliedW w e sig b j i ip) := by
  obtain ⟨_,_,pre,src,hist,rd,kc,kp,dk,hm,_,_,fresh,hd,mt⟩ := arrived
  obtain ⟨ready,seg,cr,stk,res,fs,arg,code,_⟩ := readEntry call ent.src pre src hist rd kc fresh hd mt
  obtain ⟨cost,pos,plan⟩ := ProcessOutside.ScheduleProof.Read.scalarPlan
    (C := i ≠ 0) (sig := sig) (j := k) call.env ready seg id cr stk res fs arg (by decide) code
  refine ⟨cost,pos,(plan.history.map (Q := InodeTick) (fun _ _ _ _ _ hit =>
    ⟨hit.2.1,hit.2.2.1.mono fun _ hp => .inl hp,hit.2.2.2⟩)).weaken ?_⟩
  rintro t d ⟨path,_,post,cc⟩
  obtain ⟨ticks,secure,mx⟩ := freshSpan b rd.world hm (kp.root.trans src.selected.root) path
  exact widenWrite ent call
    (readFinish ent.src call pre src hist rd kc kp dk fresh hd mt ticks secure mx post cc)

theorem readvBody (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (arrived : ProcessFiles.Arrived w e sig b j i ip 2 k c) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig InodeTick cost k c (RepliedW w e sig b j i ip) := by
  obtain ⟨_,_,pre,src,hist,rd,kc,kp,dk,hm,_,_,fresh,hd,mt⟩ := arrived
  obtain ⟨ready,seg,cr,env,fs,pool,_,code⟩ :=
    readvFreshEntry call ent.src pre src hist rd kc fresh hd mt
  obtain ⟨cost,pos,plan⟩ := ProcessOutside.ScheduleProof.Read.vectorPlan
    (C := i ≠ 0) (sig := sig) (j := k) call.env cr env id ready seg fs pool code
  refine ⟨cost,pos,(plan.history.map (Q := InodeTick) (fun _ _ _ _ _ hit =>
    ⟨hit.2.1,hit.2.2.1.mono fun _ hp => .inl hp,hit.2.2.2⟩)).weaken ?_⟩
  rintro t d ⟨path,_,post,cc⟩
  obtain ⟨ticks,secure,mx⟩ := freshSpan b rd.world hm (kp.root.trans src.selected.root) path
  exact widenWrite ent call (finishAt ent.src call pre src hist rd kp dk fresh hd mt
    (readvEndAt kc ticks secure mx post cc))

omit [Kernel.Proofs.NetworkConfig] in
theorem Backward.dropIssue {s : TraceStates} (h : Backward s j l) : Backward s (j+1) l :=
  fun u p live t lo hi => h u p live t (Nat.le_of_lt lo) hi

theorem readRows (history : UserScans) (schedule : ScanBound) :
    NonWriteRow (fun r => r = 0 ∨ r = 2) := by
  intro w e sig b j i n ip l ent call num cov adj
  apply Backward.dropIssue
  rcases num with zero | two
  · have ax : regRax (traceWith e sig b j).cpu = 0 := BitVec.eq_of_toNat_eq zero
    exact ioFrames ProcessFilePool.wideAnswer history schedule ent call zero (by decide)
      (by rw [ax]; unfold Assembly.Slice.RetryNumber; decide)
      (fun h => False.elim ((by decide : 0 ∉ ([1,3] : List Nat)) (zero ▸ h)))
      cov adj (fun arrived => readBody ent call arrived)
  have ax : regRax (traceWith e sig b j).cpu = 2 := BitVec.eq_of_toNat_eq two
  exact ioFrames ProcessFilePool.wideAnswer history schedule ent call two (by decide)
    (by rw [ax]; unfold Assembly.Slice.RetryNumber; decide)
    (fun h => False.elim ((by decide : 2 ∉ ([1,3] : List Nat)) (two ▸ h)))
    cov adj (fun arrived => readvBody ent call arrived)

end Kernel.Proofs.Direct.ProcessFileBytes
