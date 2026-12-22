import Kernel.Proofs.ScheduleRunParkPassive
import Kernel.Proofs.ScheduleRunParkScanJournal
import Kernel.Proofs.RunGuardPhysicalScanPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open SlotModel.Schedule (roundSlot retrySp switchRetry RetryOutside stateWord
  OutsideScan IdlePoll ScanWords scanTop)
open SlotModel.FaultDispatch (RetryApproach retryStackInputs idle_scan)
open SlotModel.FaultDispatch.PrepCleanup (RootRich)
open SlotModel.Trap (MxControl)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 440000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {u dest : Option (Fin 16)} {ret : Addr}
  {k first n : Nat} {idle flag : Bool} {o : StepObs}

def ParkScanTick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (dest : Option (Fin 16)) : Check := fun j a c obs =>
  ScanLog.TrapTick ScanLog.kept w e sig j a c obs ∨ ParkSwitchTick w e sig dest j a c obs

theorem ParkScanTick.root (s : ParkScanTick w e sig dest k x y o) :
    RootRich w e sig dest k x y o := by
  rcases s with t | t
  · have h := MxControl.protect t.control
    exact ⟨⟨⟨.inl h.1.1.1,h.1.2⟩,h.1.1.2.2.mono (fun _ hp => .inl hp),h.1.1.2.1⟩,h.2⟩
  exact t.root

theorem ParkScanTick.frame (s : ParkScanTick w e sig dest k x y o) (hw : valid w) :
    Frame ScanLog.kept x.cpu.external y.cpu.external := by
  rcases s with t | t
  · exact t.control.1.1.1.2.2
  exact t.frame hw

theorem ParkScanTick.rows (s : ParkScanTick w e sig dest k x y o) (hw : valid w) :
    SlotModel.SysTransition.NoRowChange x y := by
  have fr : Frame BootRows x.cpu.external y.cpu.external :=
    (s.frame hw).mono fun _ row => ScanLog.row row
  rcases s with t | t
  · exact .trap (MxControl.protect t.control).1.1.1 fr
      (t.stores.imp_right fun log q v mem row => log.2 q v mem (ScanLog.row row))
  rcases t.root.1.1.1 with step | sw
  · refine .trap step fr (.inr ?_)
    intro q v mem row
    have hit := t.stores q v mem
    rw [InterruptFrame.inside] at hit
    have := row.bounds
    omega
  exact ⟨fr,fun _ pc _ _ => by rw [sw.pc] at pc; exact absurd pc (by decide)⟩

theorem ParkScanTick.rx (s : ParkScanTick w e sig dest k x y o) :
    x.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc :=
  s.elim (fun t => t.rx) fun t => t.rx

theorem ParkFacts.scanJournal (h : ParkFacts w e sig b u ret false k x)
    {P : Addr → Prop} {Q : View → Prop} {m : Nat}
    (region : ∀ p, ParkOutside p → P p) (input : ∀ p, P p → Inputs p)
    (cert : ScanLog.Cert m (view x) (fun z => Q z ∧ Frame P x.cpu.external z.ram))
    (matched : ∀ {v t}, Q v → Matches v t → Q t) :
    Resume.PlanCost e sig (ParkScanTick w e sig (some 0)) m k x (fun l y =>
      ParkFacts w e sig b u ret false l y ∧ Frame P x.cpu.external y.cpu.external ∧ Q (view y)) := by
  have plan := ScanLog.followTrap (k := k) (SlotModel.Trap.handler (sig := sig) h.boot.2.1)
    h.ready h.back h.segments
    (fun _ hp => Inputs.stable h.boot.1 (ScanLog.input hp)) cert (.refl _)
  apply (plan.map (Q := ParkScanTick w e sig (some 0)) fun _ _ _ _ _ step =>
    Or.inl step).history.weaken
  rintro l y ⟨path,_,ready,back,seg,kept,data,cache,mx,_,⟨out,fr⟩,mt⟩
  have outside : Frame P x.cpu.external y.cpu.external := fr.trans (mt.mem.mono input)
  exact ⟨h.rootSpan (path.map fun _ _ _ _ _ s => ParkScanTick.root s)
    ready back seg data cache (h.system.transfer kept.regs)
    (kept.root.trans h.cr3) (outside.mono region) (by rw [mx]; exact id),outside,matched out mt⟩

theorem ParkFacts.approachTrace (h : ParkFacts w e sig b u ret false k x)
    (hit : WaitingRetry idle first n ret (view x))
    (test : switchRetry x.cpu.external (roundSlot first n) = flag) :
    Resume.PlanCost e sig (ParkScanTick w e sig (some 0)) (8 + if flag then 2 else 0) k x (fun l y =>
      ParkFacts w e sig b u ret false l y ∧ Frame (RetryOutside idle) x.cpu.external y.cpu.external ∧
      RetryApproach idle first n ret flag (view y)) := by
  have cert := ScanLog.DirectProof.SlotModel.FaultDispatch.retryApproachCert hit.cursor hit.sp hit.stack test (by
    intro switched
    have zero := (switchRetry.eq.mp (test.trans switched)).1
    have wait : stateWord x.cpu.external 0 = 2 := by
      rw [← zero]
      exact hit.blocked
    exact (h.blockedFacts wait).1.root)
  exact h.scanJournal (P := RetryOutside idle) (Q := RetryApproach idle first n ret flag)
    (fun _ hp => ParkOutside.retry idle hp) (fun _ hp => hp.1) cert (fun out mt => out.matched mt)

theorem ParkFacts.retryTrace (p : ParkFacts w e sig b u ret false k x)
    (hit : WaitingRetry idle first n ret (view x))
    (test : switchRetry x.cpu.external (roundSlot first n) = flag) :
    Resume.PlanCost e sig (ParkScanTick w e sig (some 0)) (8 + if flag then 4 else 0) k x (fun l y =>
      Frame ParkOutside x.cpu.external y.cpu.external ∧ alive y ≤ alive x ∧
      ParkEntry w e sig b u ret idle first n flag l y ∧ NoRunBefore first n y.cpu.external) := by
  have plan := p.approachTrace hit test
  cases flag with
  | false =>
    apply plan.weaken
    rintro l y ⟨facts,fr,out⟩
    have a := RetryApproach.decision out
    exact ⟨fr.mono fun _ hp => ParkOutside.retry idle hp,
      facts.arrived hit test fr a.toRetryFrame a.direct a.bit⟩
  | true =>
    show Resume.PlanCost e sig _ ((8 + 2) + 2) k x _
    refine plan.bind (m := 2) ?_
    rintro j a ⟨facts,fr,out⟩
    have site := RetryApproach.root out
    have sp : a.cpu.GPR[4] = retrySp idle := site.sp
    have area : Inside Inputs a.cpu.GPR[4] 8 := by rw [sp]; exact retryStackInputs idle
    have word : memLoad a.cpu.external a.cpu.GPR[4] 64 = 0x20857e := by rw [sp]; exact site.word
    have changeRoot := parkSwitchTrace (i := some 0) (sig := sig) (k := j)
      (SlotModel.Trap.handler p.boot.2.1) facts.ready facts.back facts.segments site.pc site.src
      (Schedule.installed_of_image facts.image _) area word (by decide)
    apply (changeRoot.history.map (Q := ParkScanTick w e sig (some 0))
      fun _ _ _ _ _ tick => Or.inr tick).weaken
    rintro l y ⟨path,_,back⟩
    obtain ⟨cursor,call,bit⟩ := SlotModel.FaultDispatch.RetryRoot.trapReturned site back
    have switched : ParkFacts w e sig b u ret true l y :=
      facts.rootSpan (path.map fun _ _ _ _ _ tick => tick.root)
        back.ready back.back back.segments back.data back.caches
        (back.system facts.system) back.selected (back.frame.mono fun _ hp => hp.1)
        (by rw [back.mxcsr]; exact id)
    have full : Frame (RetryOutside idle) x.cpu.external y.cpu.external :=
      fr.trans (back.frame.mono fun _ hp => hp.1)
    exact ⟨full.mono fun _ hp => ParkOutside.retry idle hp,
      switched.arrived hit test full cursor call bit⟩

theorem ParkFacts.pollTrace (p : ParkFacts w e sig b u ret false k x)
    (parked : ∀ v, stateWord x.cpu.external v ≠ 1)
    (pc : (view x).pc = 0x208606) (sp : (view x).regs[4] = scanTop idle)
    (stack : ScanWords idle first ret x.cpu.external) :
    Resume.PlanCost e sig (ParkScanTick w e sig (some 0)) (10 + if idle then 4 else 10)
      k x (fun l y => Frame ParkOutside x.cpu.external y.cpu.external ∧
        WaitingState w e sig b l y u ret) := by
  have plan := p.scanJournal (P := OutsideScan) (Q := IdlePoll ret)
    (fun _ hp => idle_scan (ParkOutside.idle hp)) (fun _ hp => hp.1)
    (ScanLog.DirectProof.RunGuardCold.parkNoneCert pc sp stack) (fun h mt => h.matched mt)
  apply plan.weaken
  rintro l y ⟨facts,fr,poll⟩
  have stopped : ∀ v, stateWord y.cpu.external v ≠ 1 := by
    intro v
    rw [stateWord.outside fr]
    exact parked v
  refine ⟨fr.mono fun _ hp => idle_scan (ParkOutside.idle hp),?_⟩
  rcases facts.owned with owned | ⟨_,i,_,run⟩
  · exact (facts.scan owned).atPoll poll stopped
  exact (stopped i run).elim

end Kernel.Proofs.Direct.RunGuardCold
