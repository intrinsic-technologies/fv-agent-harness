import Kernel.Proofs.ScheduleRunParkDispatchTrace
import Kernel.Proofs.SysTransitionRetryTrace

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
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

def ParkDispatchCut (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (i : Fin 16) (sp : Addr) (k : Nat) (x : PlatformState) (j : Nat) (a : PlatformState) : Prop :=
  ∃ t c, k + 2 ≤ t ∧ t ≤ j ∧
    Span e sig (ScanLog.TrapTick ParkDispatchBytes w e sig) k x t c ∧
    AtRetry i sp (view x) (view c) ∧
    Span e sig (ScanLog.TrapTick ParkDispatchBytes w e sig) t c j a ∧
    c.cpu.CPL = 0 ∧ c.cpu.CR3 = x.cpu.CR3

theorem parkDispatchCutTrace (he : EnvValid c6iMetalLayout e) (ready : SlotModel.Ready w e a)
    (backed : UserRun.TrapBacked a.cpu.external) (seg : SlotModel.Trap.Segments a) (h : Retry i sp (view a))
    (small : (procWord i a.cpu.external 14).toNat < 34) :
    ∃ m, Resume.PlanCost e sig (ScanLog.TrapTick ParkDispatchBytes w e sig) (2+m) k a
      (fun j c => ParkDispatchCut w e sig i sp k a j c ∧
        SlotModel.Ready w e c ∧ UserRun.TrapBacked c.cpu.external ∧ SlotModel.Trap.Segments c ∧
        SlotModel.Kept a c ∧ SlotModel.DataKept a c ∧ SlotModel.Trap.Caches a c ∧ c.cpu.MXCSR = a.cpu.MXCSR ∧
        AtRetryHandler i sp (view a) (view c) ∧
        Frame (RetryAway sp) a.cpu.external c.cpu.external) := by
  have stable : ∀ p, ParkDispatchBytes p → Resume.StableByte w p :=
    fun _ hp => Inputs.stable ready.world (ParkDispatchBytes.input hp)
  have first := ScanLog.followTrap (k := k) (sig := sig) (SlotModel.Trap.handler he) ready backed seg stable
    (parkGuardedCert h) (.refl _)
  apply RunGuardCold.Cost.bindVariable first.history
  rintro j c ⟨front,lo,rd,bc,sg,keep,data,cache,mx,y0,caller,mt0⟩
  have call := caller.actual mt0
  have nr : (SlotModel.SysTransition.number (view c)).toNat < 34 := by
    rw [call.nr]
    exact small
  obtain ⟨n,proof⟩ := parkOrdinaryCert
    call.toCaller nr
  have next := ScanLog.followTrap (k := j) (sig := sig) (SlotModel.Trap.handler he) rd bc sg
    (fun _ hp => Inputs.stable rd.world (ParkDispatchBytes.input hp)) proof (.refl _)
  refine ⟨n,next.history.weaken ?_⟩
  rintro last d ⟨tail,hi,rd',bc',sg',keep',data',cache',mx',y,hd,mt⟩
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
  exact ⟨⟨j,c,lo,by omega,front,call,tail,rd.core.priv,keep.root⟩,
    rd',bc',sg',keep.trans keep',data.trans data',cache.trans cache',mx'.trans mx,
    call.handlerAt hd mt,away⟩

theorem ParkEntry.handlerCutTrace (p : ParkEntry w e sig b u ret idle first n flag k x) :
    ∃ cost, 2 ≤ cost ∧ Resume.PlanCost e sig (ScanLog.TrapTick ParkDispatchBytes w e sig) cost k x (fun j a =>
      k + cost ≤ j ∧ ParkHandler w e sig b u ret idle first n flag k x j a ∧
        ParkDispatchCut w e sig (roundSlot first n) (retrySp idle) k x j a) := by
  have h := p.facts
  obtain ⟨_,words⟩ := p.saved
  obtain ⟨d,plan⟩ := parkDispatchCutTrace (sig := sig) (k := k)
    h.boot.2.1 h.ready h.back h.segments p.call (retryNumberBound words.number)
  refine ⟨2+d,by omega,plan.history.weaken ?_⟩
  rintro j a ⟨dispatch,elapsed,cut,ready,back,seg,kept,data,cache,mx,atHandler,away⟩
  exact ⟨elapsed,p.handlerAt (dispatch.map fun _ _ _ _ _ t => parkRetryControl t)
    (by omega) ready back seg kept data cache mx atHandler away,cut⟩

theorem ParkEntry.activeZero (p : ParkEntry w e sig b u ret idle first n flag k x)
    (zero : roundSlot first n = 0) : Transport.active x 0 := by
  unfold Transport.active
  rw [p.facts.cr3,Schedule.active_root]
  by_cases onRoot : flag = true
  · rw [ite_eq_left onRoot]
  rw [ite_eq_right onRoot]
  have cur : current x.cpu.external = 0 := by
    apply Decidable.of_not_not
    intro nz
    exact onRoot (p.switched.symm.trans (switchRetry.eq.mpr ⟨zero,nz⟩))
  have eq := p.facts.root.cur.symm.trans cur
  cases u with
  | none => exact absurd eq (by decide)
  | some v =>
    exact congrArg some ((by decide +kernel : ∀ i : Fin 16, slotWord (some i) = 0 → i = 0) v eq)

theorem ParkHandler.blockedAtHandler {j j0 : Nat}
    (h : ParkHandler w e sig b u ret idle first n flag k x j a)
    (zero : roundSlot first n = 0)
    (wait : Waiting (traceWith e sig b) j0 k)
    (cut : ParkDispatchCut w e sig (roundSlot first n) (retrySp idle) k x j a) :
    Transport.blockedRetry FsRun.lm pin (traceWith e sig b) j := by
  obtain ⟨t,c,_,_,front,call,tail,priv,root⟩ := cut
  have src := h.entry.facts
  have start := front.map (Q := RetryStep w e sig) fun _ _ _ _ _ s => (parkRetryControl s).1.1
  have rest := tail.map (Q := RetryStep w e sig) fun _ _ _ _ _ s => (parkRetryControl s).1.1
  obtain ⟨cover,atC,_⟩ := start.traced src.actual src.covered
  obtain ⟨waiting,orig⟩ := RetryStep.waiting start src.covered src.actual wait src.common.roles
  rw [zero] at call
  refine RetryStep.blocked rest cover atC
    (waiting.blockedOriginal (sp := retrySp idle) (x := view x) ?_ orig ?_ ?_)
  · rw [atC]; exact call
  · rw [atC]; exact priv
  · unfold Transport.active
    rw [atC,root]
    exact h.entry.activeZero zero

end Kernel.Proofs.Direct.RunGuardCold
