import Kernel.Proofs.ScheduleRunParkRoot
import Kernel.Proofs.ScheduleRunParkStart
import Kernel.Proofs.UserFaultCheckedSwitchProtectMx

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Assembly.Slice (CheckedTick)
open SlotModel.Schedule (roundSlot retrySp)
open SlotModel.SysTransition (RetryControl RetryBytes AtRetryHandler)
open SlotModel.FaultDispatch (protectedRetryDispatchMx RetryRich RetryAway)
open SlotModel.FaultDispatch.PrepCleanup (RootRich)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 330000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {u : Option (Fin 16)} {ret : Addr}
  {k first n : Nat} {idle flag : Bool} {o : StepObs}

theorem parkDispatchKept {p : Addr} (h : Registry.PC.Journal.kept p) : RetryBytes p := by
  right
  unfold inBSS
  rcases h with ⟨v,hv⟩ | files
  · unfold Window at hv
    omega
  have bounds := Registry.file_bounds files
  omega

variable [Kernel.Proofs.NetworkConfig]

theorem parkDispatchRoot (h : Registry.PC.protect (RetryControl w e sig) k x y o) :
    RootRich w e sig none k x y o :=
  ⟨⟨⟨.inl h.1.1.1,h.1.2⟩,h.1.1.2.2.mono (fun _ hp => parkDispatchKept hp),h.1.1.2.1⟩,h.2⟩

theorem parkRetryRoot (h : RetryRich w e sig u k x y o) : RootRich w e sig u k x y o := by
  rcases h with step | step
  · exact ⟨⟨⟨.inl step.1.1.1,step.1.1.2⟩,step.1.2⟩,step.2⟩
  exact step

theorem ParkEntry.handlerAt (p : ParkEntry w e sig b u ret idle first n flag k x)
    {j : Nat} {a : PlatformState}
    (dispatch : Span e sig (Registry.PC.protect (RetryControl w e sig)) k x j a)
    (elapsed : k + 2 ≤ j)
    (ready : SlotModel.Ready w e a) (back : UserRun.TrapBacked a.cpu.external)
    (seg : SlotModel.Trap.Segments a) (kept : SlotModel.Kept x a) (data : SlotModel.DataKept x a)
    (cache : SlotModel.Trap.Caches x a) (mx : a.cpu.MXCSR = x.cpu.MXCSR)
    (atHandler : AtRetryHandler (roundSlot first n) (retrySp idle) (view x) (view a))
    (away : Frame (RetryAway (retrySp idle)) x.cpu.external a.cpu.external) :
    ParkHandler w e sig b u ret idle first n flag k x j a := by
  have h := p.facts
  have path := dispatch.map (Q := RootRich w e sig none) fun _ _ _ _ _ hit => parkDispatchRoot hit
  have fr : Frame ParkOutside x.cpu.external a.cpu.external :=
    away.mono fun _ hp => ParkOutside.dispatch idle hp
  refine ⟨p,dispatch,elapsed,atHandler,kept,data,cache,away,?_⟩
  exact h.rootSpan path ready back seg data cache (h.system.transfer kept.regs)
    (kept.root.trans h.cr3) fr (by rw [mx]; exact id)

theorem ParkEntry.handler (p : ParkEntry w e sig b u ret idle first n flag k x) :
    ∃ m, 2 ≤ m ∧ Resume.PlanCost e sig (CheckedTick w e sig b) m k x (fun j a =>
      k + m ≤ j ∧ ParkHandler w e sig b u ret idle first n flag k x j a) := by
  have h := p.facts
  obtain ⟨_,words⟩ := p.saved
  obtain ⟨m,bound,plan⟩ := protectedRetryDispatchMx (base := b) (sig := sig) (k := k)
    h.boot.2.1 h.ready h.back h.segments p.call (retryNumberBound words.number)
  refine ⟨m,bound,plan.weaken ?_⟩
  rintro j a ⟨dispatch,elapsed,ready,back,seg,kept,data,cache,mx,atHandler,away⟩
  exact ⟨elapsed,p.handlerAt dispatch (by omega) ready back seg kept data cache mx atHandler away⟩

end Kernel.Proofs.Direct.RunGuardCold
