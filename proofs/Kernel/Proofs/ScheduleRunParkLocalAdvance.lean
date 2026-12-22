import Kernel.Proofs.ScheduleRunParkLocal

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open NetRun.DenialVisit (ServiceCut ServiceParent ServiceWait VisitInvariant AtCut PhysicalTick PhysicalPlan)
open SlotModel.Schedule (roundSlot stateWord)
open SlotModel.SysTransition (procWord SavedFrame)
open ProcessRun (field field_load lm RoleBytes)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 490000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y a z : PlatformState} {u dest : Option (Fin 16)} {ret nr : Addr}
  {start k j l m first n : Nat} {idle flag : Bool} {v : Fin 16} {V : Resume.Post}

open SlotModel.Schedule (retryWrite wakeRam Rechecked retryTailCost retryCheckCost)
open SlotModel.Kill (fieldEq)

theorem parkAdvanceParent (hb : Booted pin w e b)
    (cv : CoveredPrefix e sig b k) (act : traceWith e sig b k = x)
    (path : Span e sig (ParkAdvanceTick v w e sig) k x l y)
    (parent : ServiceParent x.cpu.external) : ServiceParent y.cpu.external := by
  let I : Resume.Post := fun t c =>
    CoveredPrefix e sig b t ∧ traceWith e sig b t = c ∧ ServiceParent c.cpu.external
  suffices I l y from this.2.2
  refine path.fold I ⟨cv,act,parent⟩ ?_
  rintro q c d o ⟨cov,atC,old⟩ edge tick
  obtain ⟨next,atD,obs⟩ := edge.actual atC cov
  refine ⟨next,atD,?_⟩
  subst c d o
  rcases tick with ⟨_,s⟩ | wake
  · exact old.frame ((s.frame hb.1).mono fun _ hp => .inl (.inl hp))
  rcases wake.roleStore hb edge with frame | ⟨wait,store⟩
  · exact old.frame frame
  apply old.store store (by decide)
  intro _
  exact ⟨fun zero => (by decide : (2 : BitVec 32) ≠ 0) (wait.symm.trans zero),
    fieldEq (store.apart (by decide) (by decide) (by decide) (.inr (.inl (by decide)))) (by decide),
    .inr (fieldEq (store.apart (by decide) (by decide) (by decide)
      (.inr (.inl (by decide)))) (by decide))⟩

theorem ParkLocal.checkedWake (prior : ParkLocal (traceWith e sig b) k x)
    (cut : AtCut VisitInvariant w e sig b start k x)
    (path : Span e sig (PhysicalTick VisitInvariant w e sig b) k x l y)
    (priv : y.cpu.CPL = 0)
    (log : Span e sig (ParkAdvanceTick v w e sig) k x l y)
    (fr : Frame Inputs (if retryWrite x.cpu.external v x.cpu.GPR[0] then
      wakeRam x.cpu.external v x.cpu.GPR[0] else x.cpu.external) y.cpu.external) :
    ParkLocal (traceWith e sig b) l y := by
  obtain ⟨_,atY,_⟩ := path.traced cut.actual cut.covered
  have ep := (ParkEndpoint.advance cut.boot cut.actual cut.covered log).1
  refine ⟨⟨prior.1.wait.kernel cut.covered cut.actual path priv ?_,?_⟩,prior.2.after ep⟩
  · intro blocked
    by_cases write : retryWrite x.cpu.external v x.cpu.GPR[0]
    · rw [ite_eq_left write] at fr
      have wait : stateWord y.cpu.external 0 = 2 :=
        (field_load y 0 (off := 688) (by decide)).trans (congrArg UInt32.toBitVec blocked)
      exact (ParkSlot.afterWake (x := x) (y := y) fr wait).service blocked
    rw [ite_eq_right write] at fr
    have slot : ParkSlot 0 x y := .held (fr.mono fun _ hp => hp.input)
    exact slot.service blocked
  have before := prior.1.parent
  rw [cut.actual] at before
  rw [atY]
  exact parkAdvanceParent cut.boot cut.covered cut.actual log before

theorem ParkFacts.afterCheckScan (h : ParkFacts w e sig b u ret false k a)
    (keep : KeepsWaiting x a) (bound : alive z ≤ alive x) (lt : n < 16) (prev : NoRunBefore first n z.cpu.external)
    (wait : stateWord z.cpu.external (roundSlot first n) = 2)
    (fr : Frame Inputs
      (if retryWrite z.cpu.external (roundSlot first n) z.cpu.GPR[0] then
        wakeRam z.cpu.external (roundSlot first n) z.cpu.GPR[0] else z.cpu.external)
      a.cpu.external)
    (hit : Rechecked idle first n ret 0x2085f0 (view a)) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (ParkScanTick w e sig (some 0)) cost k a
      (WaitingCut w e sig b x n) := by
  have plan := h.rescanTrace lt prev wait fr hit
  suffices ∃ extra, Resume.PlanCost e sig (ParkScanTick w e sig (some 0))
      (retryTailCost first n a.cpu.external + extra) k a (WaitingCut w e sig b x n) by
    obtain ⟨extra,run⟩ := this
    exact ⟨retryTailCost first n a.cpu.external + extra,by unfold retryTailCost; split <;> omega,run⟩
  apply Cost.bindVariable plan
  rintro l y ⟨facts,carry,le,stop⟩
  have kept := keep.trans carry
  have liveBound := Nat.le_trans le bound
  rcases stop with ⟨d,later,retry⟩ | ⟨parked,pc,sp,stack⟩ | ⟨v,run,pop⟩
  · have next := facts.retryTrace retry rfl
    refine ⟨_,next.weaken ?_⟩
    rintro _ _ ⟨frame,small,entry,before⟩
    exact ⟨.inl (.inr ⟨u,ret,idle,first,d,_,entry,before,
      .inr ⟨Nat.le_trans small liveBound,later⟩⟩),kept.trans (KeepsWaiting.park frame),
      entry.facts.ready.core.priv⟩
  · have next := facts.pollTrace parked pc sp stack
    refine ⟨_,next.weaken ?_⟩
    rintro _ _ ⟨frame,again⟩
    exact ⟨.inl (.inl again.visit),kept.trans (KeepsWaiting.park frame),again.ready.core.priv⟩
  exact ⟨0,.here ⟨.inr ⟨u,ret,idle,first,v,facts,liveBound,run,pop⟩,kept,facts.ready.core.priv⟩⟩

end Kernel.Proofs.Direct.RunGuardCold
