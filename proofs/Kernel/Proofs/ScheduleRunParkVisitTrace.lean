import Kernel.Proofs.ScheduleRunParkScanTrace
import Kernel.Proofs.ScheduleRunParkDenialLoop

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open SlotModel.Schedule (roundSlot scanTop RetryFrame stateWord Rechecked retryCheckCost retryWrite
  wakeRam retryIndex retryTailCost Tried AtPop IdleOutside scanFirst roundCost OutsideScan RoundEntry)
open SlotModel.SysTransition (slotNum)
open SlotModel.FaultDispatch (idle_scan)
open Assembly.Slice (ScanStop)
open NetRun.DenialVisit (Transfer)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 440000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x z a : PlatformState} {u : Option (Fin 16)} {ret : Addr}
  {k first n : Nat} {idle : Bool} {v : Fin 16}

theorem WaitingState.passTrace (h : WaitingState w e sig b k x u ret) :
    ∃ m, 0 < m ∧ Resume.PlanCost e sig (ParkScanTick w e sig (some 0)) m k x
      (ScanStop w e sig b) := by
  let first := scanFirst x.cpu.external
  have p := h.scan.parkFacts (fun i eq => (h.sleeper (h.active i eq)).2.2.1)
  have plan := p.scanJournal (P := IdleOutside) (Q := Tried true first 0 ret)
    (fun _ hp => ParkOutside.idle hp) (fun _ hp => hp.1)
    (ScanLog.Checked.SlotModel.Schedule.try_idle h.poll rfl)
    (fun out mt => out.matched mt)
  suffices ∃ tail, Resume.PlanCost e sig (ParkScanTick w e sig (some 0))
      (16 + roundCost first x.cpu.external 16 0 + tail) k x (ScanStop w e sig b) by
    obtain ⟨_,step⟩ := this
    exact ⟨_,by omega,step⟩
  apply Cost.bindVariable plan
  rintro l y ⟨facts,fr,tried⟩
  have parked (v : Fin 16) : stateWord y.cpu.external v ≠ 1 := by
    rw [stateWord.idle fr]
    exact h.parked v
  obtain ⟨d,_,_,halt⟩ := tried.stop
  rcases halt.stop with ⟨_,pc⟩ | ⟨lt,⟨blocked,retry⟩ | ⟨run,_⟩⟩
  · exact ⟨_,(facts.pollTrace parked pc halt.sp halt.stack).weaken fun again =>
      .inl again.2.visit⟩
  · have hit : WaitingRetry true first d ret (view y) :=
      ⟨lt,fun j _ => parked (roundSlot first j),blocked,retry,halt.sp,halt.stack⟩
    refine ⟨_,(facts.retryTrace hit rfl).weaken ?_⟩
    rintro _ _ ⟨_,_,entry,prev⟩
    exact .inr ⟨u,ret,true,first,d,_,entry,prev⟩
  exact (parked (roundSlot first d) run).elim

theorem WaitingState.passAnswerTrace (h : WaitingState w e sig b k x u ret) :
    ∃ m, 0 < m ∧ Resume.PlanCost e sig (ParkScanTick w e sig (some 0)) m k x (fun l y =>
      ScanStop w e sig b l y ∧ Transfer (traceWith e sig b) k l) := by
  obtain ⟨cost,pos,plan⟩ := h.passTrace
  refine ⟨cost,pos,plan.weaken ?_⟩
  intro l y stop
  refine ⟨stop,?_⟩
  intro q old _
  rcases old with call | ⟨wait,_⟩
  · have priv := call.1.1
    have kernel : x.cpu.CPL = 0 := h.ready.core.priv
    rw [h.actual,kernel] at priv
    contradiction
  rw [h.actual] at wait
  exact (h.parked q wait.1).elim

theorem ParkFacts.firstTrace (h : ParkFacts w e sig b u 0x2070b2 false k x)
    (start : SlotModel.SysTransition.AtSchedule (view x)) :
    ∃ m, 0 < m ∧ Resume.PlanCost e sig (ParkScanTick w e sig (some 0)) m k x
      (fun l y => FirstPick w e sig b x u l y ∧ KeepsWaiting x y ∧ y.cpu.CPL = 0) := by
  let first := scanFirst x.cpu.external
  have initial := h.scanJournal (P := OutsideScan) (Q := Tried false first 0 0x2070b2)
    (fun _ hp => idle_scan (ParkOutside.idle hp)) (fun _ hp => hp.1)
    (ScanLog.Checked.SlotModel.Schedule.try_round (RoundEntry.syscall start) rfl)
    (fun out mt => out.matched mt)
  have follow : ∀ {l y}, ParkFacts w e sig b u 0x2070b2 false l y ∧
        Frame OutsideScan x.cpu.external y.cpu.external ∧ Tried false first 0 0x2070b2 (view y) →
      ∃ cost, Resume.PlanCost e sig (ParkScanTick w e sig (some 0)) cost l y (fun t z =>
        FirstPick w e sig b x u t z ∧ KeepsWaiting x z ∧ z.cpu.CPL = 0) := by
    rintro l y ⟨facts,fr,tried⟩
    have outside : Frame ParkOutside x.cpu.external y.cpu.external :=
      fr.mono fun _ hp => idle_scan (ParkOutside.idle hp)
    rcases waitingEnd tried (fun _ lt => by omega) with
      ⟨d,_,retry⟩ | ⟨parked,pc,sp,stack⟩ | ⟨v,run,pop⟩
    · refine ⟨_,(facts.retryTrace retry rfl).weaken ?_⟩
      rintro _ _ ⟨f,_,entry,prev⟩
      exact ⟨.inl (.inr ⟨u,0x2070b2,false,first,d,_,entry,prev⟩),
        KeepsWaiting.park (outside.trans f),entry.facts.ready.core.priv⟩
    · refine ⟨_,(facts.pollTrace parked pc sp stack).weaken ?_⟩
      rintro _ _ ⟨f,again⟩
      exact ⟨.inl (.inl again.visit),KeepsWaiting.park (outside.trans f),again.ready.core.priv⟩
    exact ⟨0,.here ⟨.inr ⟨first,v,facts,ParkOutside.alive outside,run,pop⟩,
      KeepsWaiting.park outside,facts.ready.core.priv⟩⟩
  obtain ⟨m,path⟩ := Cost.bindVariable initial follow
  exact ⟨_,by omega,path⟩

theorem ParkFacts.recheckTrace (h : ParkFacts w e sig b u ret false k z)
    (cursor : RetryFrame idle first n ret (view z))
    (pc : z.cpu.RIP = 0x2085c2) (sp : z.cpu.GPR[4] = scanTop idle) :
    Resume.PlanCost e sig (ParkScanTick w e sig (some 0))
      (retryCheckCost z.cpu.external (roundSlot first n)) k z (fun l y =>
        ParkFacts w e sig b u ret false l y ∧ Frame Inputs z.cpu.external y.cpu.external ∧
        Rechecked idle first n ret
          (if retryWrite z.cpu.external (roundSlot first n) z.cpu.GPR[0] then
            0x2085e3 else 0x2085f0) (view y) ∧ y.cpu.GPR[0] = z.cpu.GPR[0]) := by
  let ip := if retryWrite z.cpu.external (roundSlot first n) z.cpu.GPR[0] then
    (0x2085e3 : Addr) else 0x2085f0
  apply h.scanJournal (P := Inputs)
    (Q := fun v => Rechecked idle first n ret ip v ∧ v.regs[0] = z.cpu.GPR[0])
    (fun _ hp => hp.1) (fun _ hp => hp)
  · apply ScanLog.Cert.weaken (ScanLog.DirectProof.SlotModel.Schedule.retry_checked cursor pc sp)
    rintro y ⟨hit,ax,mem⟩
    exact ⟨⟨hit,ax⟩,by rw [mem]; exact .refl _⟩
  · rintro v t ⟨hit,ax⟩ mt
    exact ⟨hit.matched mt,by rw [mt.regs]; exact ax⟩

theorem ParkFacts.rescanTrace (h : ParkFacts w e sig b u ret false k a)
    (lt : n < 16) (prev : NoRunBefore first n z.cpu.external)
    (wait : stateWord z.cpu.external (roundSlot first n) = 2)
    (fr : Frame Inputs
      (if retryWrite z.cpu.external (roundSlot first n) z.cpu.GPR[0] then
        wakeRam z.cpu.external (roundSlot first n) z.cpu.GPR[0] else z.cpu.external)
      a.cpu.external)
    (entry : Rechecked idle first n ret 0x2085f0 (view a)) :
    Resume.PlanCost e sig (ParkScanTick w e sig (some 0))
      (retryTailCost first n a.cpu.external) k a (fun l y =>
        ParkFacts w e sig b u ret false l y ∧ KeepsWaiting a y ∧ alive y ≤ alive z ∧
        ((∃ d, n < d ∧ WaitingRetry idle first d ret (view y)) ∨
          WaitingEnd idle first ret (view y))) := by
  have cert := ScanLog.Checked.SlotModel.Schedule.retry_resume lt entry
  have plan := h.scanJournal (P := Inputs) (Q := Tried idle first (retryIndex first n a.cpu.external) ret)
    (fun _ hp => hp.1) (fun _ hp => hp)
    (ScanLog.Cert.weaken cert fun _ out =>
      ⟨out.1,by rw [out.2]; exact .refl _⟩) (fun out mt => out.matched mt)
  apply plan.weaken
  rintro l y ⟨facts,last,out⟩
  refine ⟨facts,KeepsWaiting.inputs last,parkAfterWake lt prev wait (fr.trans last) ?_⟩
  unfold retryIndex
  rw [stateWord.frame last]
  exact out

theorem ParkFacts.popTrace (h : ParkFacts w e sig b u ret false k x)
    (run : stateWord x.cpu.external v = 1) (pop : AtPop idle first ret (slotNum v) (view x)) :
    Resume.PlanCost e sig (ParkScanTick w e sig (some 0)) (9 + if idle then 9 else 0) k x
      (fun l y => ParkFacts w e sig b u ret false l y ∧ alive y ≤ alive x ∧
        KeepsWaiting x y ∧ stateWord y.cpu.external v = 1 ∧ ParkChoice v ret (view y)) := by
  have plan := h.scanJournal (P := Inputs) (Q := ParkChoice v ret)
    (fun _ hp => hp.1) (fun _ hp => hp) (ScanLog.DirectProof.RunGuardCold.parkPopCert pop) (fun out mt => out.matched mt)
  apply plan.weaken
  rintro l y ⟨facts,fr,pick⟩
  exact ⟨facts,ParkOutside.alive (fr.mono fun _ hp => hp.1),KeepsWaiting.inputs fr,
    (stateWord.frame fr v).trans run,pick⟩

end Kernel.Proofs.Direct.RunGuardCold
