import Kernel.Proofs.UserCopyRetryPlan
import Kernel.Proofs.UserCopyDispatchOrdinary
import Kernel.Proofs.UserCopyReplay
import Kernel.Proofs.ScheduleRunParkDispatchCut

namespace Kernel.Proofs.Direct.CopyGuard
open RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open SlotModel.SysTransition (Retry AtRetry AtRetryHandler RetryStep Waiting procWord slotWord)
open SlotModel.Schedule (roundSlot retrySp current switchRetry)
open SlotModel.FaultDispatch (RetryAway)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 440000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {x b a c : PlatformState} {k first n : Nat} {i : Fin 16} {sp ret : Addr}
  {u : Option (Fin 16)} {idle flag : Bool}

copy_replay Kernel.Proofs.CopyScan [
  Kernel.Proofs.Direct.RunGuardCold.ScanLog.Mark => Kernel.Proofs.Direct.CopyGuard.ScanMark,
  Kernel.Proofs.Direct.RunGuardCold.ScanLog.stamp => Kernel.Proofs.Direct.CopyGuard.scanStamp
] in Kernel.Proofs.Direct.RunGuardCold.parkGuardedCert

theorem retryProtected (p : Addr) (hp : SlotModel.SysTransition.RetryBytes p) :
    Dispatch.Protected p := by
  rcases hp with guard | outside
  · exact .inl guard
  unfold inBSS at outside
  exact .inr (.inl (by omega))

theorem parkProtected (p : Addr) (hp : ParkDispatchBytes p) : Dispatch.Protected p := by
  rcases hp with retry | kept | range
  · exact retryProtected p retry
  · exact retryProtected p (parkDispatchKept kept)
  exact .inr (.inl (by omega))

variable [Kernel.Proofs.NetworkConfig]

theorem parkDispatchCutTrace (actual : traceWith e sig b k = a) (cov : CoveredPrefix e sig b k)
    (he : EnvValid c6iMetalLayout e) (ready : SlotModel.Ready w e a)
    (backed : UserRun.TrapBacked a.cpu.external) (seg : SlotModel.Trap.Segments a) (h : Retry i sp (view a))
    (small : (procWord i a.cpu.external 14).toNat < 34) :
    ∃ m, Resume.PlanCost e sig (WithBoundary e sig b (ScanLog.TrapTick ParkDispatchBytes w e sig)) (2+m) k a
      (fun j c => Active (traceWith e sig b) i j ∧ ParkDispatchCut w e sig i sp k a j c ∧
        SlotModel.Ready w e c ∧ UserRun.TrapBacked c.cpu.external ∧ SlotModel.Trap.Segments c ∧
        SlotModel.Kept a c ∧ SlotModel.DataKept a c ∧ SlotModel.Trap.Caches a c ∧ c.cpu.MXCSR = a.cpu.MXCSR ∧
        AtRetryHandler i sp (view a) (view c) ∧
        Frame (RetryAway sp) a.cpu.external c.cpu.external) := by
  have stable : ∀ p, ParkDispatchBytes p → Resume.StableByte w p :=
    fun _ hp => Inputs.stable ready.world (ParkDispatchBytes.input hp)
  have first := CopyGuard.followTrap (k := k) (sig := sig) (SlotModel.Trap.handler he) ready backed seg stable
    (Kernel.Proofs.CopyScan.Kernel.Proofs.Direct.RunGuardCold.parkGuardedCert h) (.refl _)
  have guarded := offTrace first actual cov (fun s => s.2)
  apply RunGuardCold.Cost.bindVariable
    ((guarded.map (Q := WithBoundary e sig b (ScanLog.TrapTick ParkDispatchBytes w e sig))
      (fun _ _ _ _ _ s => ⟨s.1.1,s.2⟩)).history)
  rintro j c ⟨front,lo,rd,bc,sg,keep,data,cache,mx,y0,caller,mt0⟩
  have call := caller.actual mt0
  have nr : (SlotModel.SysTransition.number (view c)).toNat < 34 := by
    rw [call.nr]
    exact small
  obtain ⟨covJ,atJ,_⟩ := front.traced actual cov
  have proof := Dispatch.ordinary call.toCaller nr
  have pos : 0 < Dispatch.cost (SlotModel.SysTransition.number (view c)).toNat := by
    obtain ⟨m,eq,_⟩ := proof
    omega
  have next := Dispatch.followTrap (k := j) (sig := sig) (SlotModel.Trap.handler he) rd bc sg
    (fun _ hp => Inputs.stable rd.world (ParkDispatchBytes.input hp)) (proof.tracked call.toCaller parkProtected) (.refl _)
  have active := Dispatch.activate next pos atJ covJ call.pc
    (fun t => (SlotModel.Trap.MxControl.protect t.control).1.1.1.priv.1)
  refine ⟨_,active.history.weaken ?_⟩
  rintro last d ⟨tail,hi,live,rd',bc',sg',keep',data',cache',mx',y,hd,mt⟩
  have fr : Frame (fun p => ¬Window (sp-8).toNat 8 p) (view c).ram y.ram := by
    rw [hd.mem,SlotModel.SysTransition.pushed,call.spAt]
    refine Frame.afterWrite _ _ _ (Frame.refl _) ?_ (fun _ hp lo hi => hp ⟨lo,hi⟩)
    rcases call.stackAddr with rfl | rfl <;> decide
  have away : Frame (RetryAway sp) a.cpu.external d.cpu.external := by
    refine (call.frame.mono ?_).trans ((fr.mono ?_).trans (mt.mem.mono fun _ hp => hp.1))
    · intro q hp
      refine ⟨hp.1,?_⟩
      have out := hp.2
      rcases call.stackAddr with rfl | rfl <;> unfold Window at * <;>
        simp only [BitVec.reduceSub,BitVec.reduceToNat] at * <;> omega
    · intro q hp
      have out := hp.2
      unfold Window at *
      omega
  exact ⟨live,⟨j,c,lo,by omega,front.map (fun _ _ _ _ _ t => t.1),call,
    tail.map (fun _ _ _ _ _ t => t.1),rd.core.priv,keep.root⟩,
    rd',bc',sg',keep.trans keep',data.trans data',cache.trans cache',mx'.trans mx,
    call.handlerAt hd mt,away⟩

theorem handlerCutTrace (p : ParkEntry w e sig b u ret idle first n flag k x) :
    ∃ cost, 2 ≤ cost ∧ Resume.PlanCost e sig (WithBoundary e sig b (ScanLog.TrapTick ParkDispatchBytes w e sig)) cost k x (fun j a =>
      Active (traceWith e sig b) (roundSlot first n) j ∧ k + cost ≤ j ∧ ParkHandler w e sig b u ret idle first n flag k x j a ∧
        ParkDispatchCut w e sig (roundSlot first n) (retrySp idle) k x j a) := by
  have h := p.facts
  obtain ⟨_,words⟩ := p.saved
  obtain ⟨d,plan⟩ := parkDispatchCutTrace (sig := sig) (k := k)
    h.actual h.covered h.boot.2.1 h.ready h.back h.segments p.call (retryNumberBound words.number)
  refine ⟨2+d,by omega,plan.history.weaken ?_⟩
  rintro j a ⟨dispatch,elapsed,active,cut,ready,back,seg,kept,data,cache,mx,atHandler,away⟩
  exact ⟨active,elapsed,p.handlerAt (dispatch.map fun _ _ _ _ _ t => parkRetryControl t.1)
    (by omega) ready back seg kept data cache mx atHandler away,cut⟩

end Kernel.Proofs.Direct.CopyGuard
