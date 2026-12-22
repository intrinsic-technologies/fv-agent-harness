import Kernel.Proofs.ScheduleRunParkDispatch
import Kernel.Proofs.UserFaultCheckedSwitchRetry
import Kernel.Proofs.TrapMxcsrTransport
import Kernel.Proofs.FlowCertAssemblyRestCases

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Assembly.Slice (CheckedRest PeerReply)
open SlotModel.Schedule (roundSlot retrySp switchRetry RetryFrame RetryOutside stateWord)
open SlotModel.SysTransition (Retry)
open SlotModel.FaultDispatch (RetryApproach retryApproachCert retryStackInputs rootStepChecked)
open SlotModel.FaultDispatch.PrepCleanup (RootRich richSwitch)
open SlotModel.Trap (MxControl followMxControl)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 370000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {u dest : Option (Fin 16)} {ret : Addr}
  {k l first n : Nat} {idle flag : Bool} {o : StepObs}

theorem parkRootRest (step : RootRich w e sig dest k x y o) :
    CheckedRest w e sig b k x y o :=
  ⟨rootStepChecked step.1.1,
    .quiet step.1.2.2 (RunService.QuietCpu.trapSwitch step.1.1.1).empty⟩

theorem parkMxRoot (step : MxControl Registry.PC.Journal.kept w e sig k x y o) :
    RootRich w e sig dest k x y o := by
  have h := MxControl.protect step
  exact ⟨⟨⟨.inl h.1.1.1,h.1.2⟩,h.1.1.2.2,h.1.1.2.1⟩,h.2⟩

theorem ParkFacts.journal (h : ParkFacts w e sig b u ret false k x)
    {P : Addr → Prop} {Q : View → Prop} {m : Nat}
    (region : ∀ p, ParkOutside p → P p) (input : ∀ p, P p → Inputs p)
    (cert : Registry.PC.Journal.Cert m (view x) (fun z => Q z ∧ Frame P x.cpu.external z.ram))
    (matched : ∀ {v t}, Q v → Matches v t → Q t) :
    Resume.PlanCost e sig (RootRich w e sig (some 0)) m k x (fun l y =>
      ParkFacts w e sig b u ret false l y ∧ Frame P x.cpu.external y.cpu.external ∧ Q (view y)) := by
  have plan := followMxControl (k := k) (SlotModel.Trap.handler (sig := sig) h.boot.2.1)
    h.ready h.back h.segments
    (fun _ hp => Inputs.stable h.boot.1 (Registry.PC.Journal.kept_input hp)) cert (.refl _)
  apply (plan.map (Q := RootRich w e sig (some 0)) fun _ _ _ _ _ step =>
    parkMxRoot step).history.weaken
  rintro l y ⟨path,_,ready,back,seg,kept,data,cache,mx,_,⟨out,fr⟩,mt⟩
  have outside : Frame P x.cpu.external y.cpu.external := fr.trans (mt.mem.mono input)
  exact ⟨h.rootSpan path ready back seg data cache (h.system.transfer kept.regs)
    (kept.root.trans h.cr3) (outside.mono region) (by rw [mx]; exact id),outside,matched out mt⟩

theorem ParkFacts.arrived (h : ParkFacts w e sig b u ret flag l y)
    (hit : WaitingRetry idle first n ret (view x))
    (test : switchRetry x.cpu.external (roundSlot first n) = flag)
    (fr : Frame (RetryOutside idle) x.cpu.external y.cpu.external)
    (cursor : RetryFrame idle first n ret (view y))
    (call : Retry (roundSlot first n) (retrySp idle) (view y))
    (bit : y.cpu.GPR[15].setWidth 8 = setccSpec flag) :
    alive y ≤ alive x ∧ ParkEntry w e sig b u ret idle first n flag l y ∧
      NoRunBefore first n y.cpu.external := by
  have outside : Frame ParkOutside x.cpu.external y.cpu.external :=
    fr.mono fun _ hp => ParkOutside.retry idle hp
  refine ⟨ParkOutside.alive outside,h.entry hit.lt cursor call bit ?_
    ((ParkOutside.state outside _).trans hit.blocked),?_⟩
  · have cur : SlotModel.Schedule.current y.cpu.external = SlotModel.Schedule.current x.cpu.external :=
      fr.load (n := 32) (RetryOutside.current idle)
    unfold switchRetry at test ⊢
    rw [cur]
    exact test
  intro j hj
  rw [ParkOutside.state outside]
  exact hit.before j hj

end Kernel.Proofs.Direct.RunGuardCold
