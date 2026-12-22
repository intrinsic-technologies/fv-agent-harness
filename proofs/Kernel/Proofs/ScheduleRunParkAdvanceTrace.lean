import Kernel.Proofs.ScheduleRunParkRestoreTrace
import Kernel.Proofs.ScheduleRunParkVisitTrace

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open SlotModel.Schedule (roundSlot retryWrite wakeRam Rechecked retryCheckCost stateWord RetryFrame scanTop)
open SlotModel.SysTransition (procWord)
open Assembly.Slice (StrongTick)
open NetRun.DenialVisit (PassiveSite)
open SlotModel.NanoTime.Sys (clockBytes)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 440000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y a z : PlatformState} {u : Option (Fin 16)} {ret : Addr}
  {k j l m first n : Nat} {idle flag : Bool} {v : Fin 16} {o : StepObs}

def ParkAdvanceTick (v : Fin 16) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun j a c obs => (∃ dest, ParkScanTick w e sig dest j a c obs) ∨ ParkWakeTick v w e sig j a c obs

theorem ParkAdvanceTick.checks (s : ParkAdvanceTick v w e sig k x y o) (hw : valid w) :
    StrongTick w e sig b k x y o ∧ RunService.GuardedCpu w e sig k x y o := by
  rcases s with ⟨_,t⟩ | t
  · exact parkScanChecks hw t.root
  exact t.checks hw

theorem ParkAdvanceTick.clock (s : ParkAdvanceTick v w e sig k x y o) (hw : valid w) :
    Frame clockBytes x.cpu.external y.cpu.external := by
  rcases s with ⟨_,t⟩ | t
  · exact (t.frame hw).mono fun _ h => ScanLog.clock h
  exact t.clock

theorem ParkAdvanceTick.site
    (s : ParkAdvanceTick v w e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (hb : Booted pin w e b)
    (edge : Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k)) :
    PassiveSite e sig b k := by
  rcases s with ⟨_,t⟩ | t
  · exact parkScanSite hb edge t.root (t.rows hb.1) t.rx (t.frame hb.1)
  exact t.site hb edge

theorem ParkAdvanceTick.pid
    (s : ParkAdvanceTick v w e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) o)
    (hw : valid w) (old : NetRun.PidRun (traceWith e sig b) k) :
    NetRun.PidRun (traceWith e sig b) (k+1) := by
  rcases s with ⟨_,t⟩ | t
  · exact old.frame (t.root.1.2.1.mono fun _ hp => .inl hp)
      ((t.frame hw).mono fun _ hp => ScanLog.counter hp)
  exact t.pid hw old

def ParkTraceCosted (v : Fin 16) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (V : Resume.Post) (k : Nat) (x : PlatformState) : Prop :=
  ∃ m, 0 < m ∧ Resume.PlanCost e sig (ParkAdvanceTick v w e sig) m k x V

theorem parkTraceAfter {V Z : Resume.Post}
    (plan : Resume.PlanCost e sig (ParkAdvanceTick v w e sig) m k x Z) (pos : 0 < m)
    (next : ∀ {l y}, Z l y → ∃ cost, Resume.PlanCost e sig (ParkAdvanceTick v w e sig) cost l y V) :
    ParkTraceCosted v w e sig V k x := by
  obtain ⟨d,p⟩ := Cost.bindVariable plan next
  exact ⟨m+d,by omega,p⟩

theorem ParkFacts.checkWakeTrace (h : ParkFacts w e sig b u ret false k z)
    (cursor : RetryFrame idle first n ret (view z))
    (pc : z.cpu.RIP = 0x2085c2) (sp : z.cpu.GPR[4] = scanTop idle) :
    Resume.PlanCost e sig (ParkAdvanceTick (roundSlot first n) w e sig)
      (retryCheckCost z.cpu.external (roundSlot first n) +
        if retryWrite z.cpu.external (roundSlot first n) z.cpu.GPR[0] then 2 else 0)
      k z (fun l y => ParkFacts w e sig b u ret false l y ∧
        Frame Inputs (if retryWrite z.cpu.external (roundSlot first n) z.cpu.GPR[0] then
          wakeRam z.cpu.external (roundSlot first n) z.cpu.GPR[0] else z.cpu.external)
          y.cpu.external ∧ Rechecked idle first n ret 0x2085f0 (view y)) := by
  have plan := (h.recheckTrace cursor pc sp).map (Q := ParkAdvanceTick (roundSlot first n) w e sig)
    fun _ _ _ _ _ hit => .inl ⟨some 0,hit⟩
  refine plan.bind (m := if retryWrite z.cpu.external (roundSlot first n) z.cpu.GPR[0]
    then 2 else 0) ?_
  rintro j a ⟨facts,fr,hit,ax⟩
  by_cases write : retryWrite z.cpu.external (roundSlot first n) z.cpu.GPR[0]
  · rw [ite_eq_left write] at hit
    rw [ite_eq_left write,ite_eq_left write]
    have prev := (stateWord.frame fr _).trans write.1
    apply ((facts.wakeTrace hit prev).map (Q := ParkAdvanceTick (roundSlot first n) w e sig)
      fun _ _ _ _ _ step => .inr step).weaken
    rintro l y ⟨after,mem,out⟩
    rw [ax] at mem
    exact ⟨after,((fr.storeBoth _ _).storeBoth _ _).trans mem,out⟩
  rw [ite_eq_right write] at hit
  rw [ite_eq_right write,ite_eq_right write]
  exact .here ⟨facts,fr,hit⟩

theorem ParkFacts.afterCheckTrace (h : ParkFacts w e sig b u ret false k a)
    (keep : KeepsWaiting x a) (bound : alive z ≤ alive x) (lt : n < 16) (prev : NoRunBefore first n z.cpu.external)
    (wait : stateWord z.cpu.external (roundSlot first n) = 2)
    (fr : Frame Inputs
      (if retryWrite z.cpu.external (roundSlot first n) z.cpu.GPR[0] then
        wakeRam z.cpu.external (roundSlot first n) z.cpu.GPR[0] else z.cpu.external)
      a.cpu.external)
    (hit : Rechecked idle first n ret 0x2085f0 (view a)) :
    ParkTraceCosted (roundSlot first n) w e sig (WaitingCut w e sig b x n) k a := by
  have plan := (h.rescanTrace lt prev wait fr hit).map (Q := ParkAdvanceTick (roundSlot first n) w e sig)
    fun _ _ _ _ _ step => .inl ⟨some 0,step⟩
  refine parkTraceAfter plan (by unfold SlotModel.Schedule.retryTailCost; split <;> omega) ?_
  rintro l y ⟨facts,carry,le,stop⟩
  have kept := keep.trans carry
  have liveBound := Nat.le_trans le bound
  rcases stop with ⟨d,later,retry⟩ | ⟨parked,pc,sp,stack⟩ | ⟨v,run,pop⟩
  · have next := facts.retryTrace retry rfl
    refine ⟨_,(next.map (Q := ParkAdvanceTick (roundSlot first n) w e sig) fun _ _ _ _ _ s => .inl ⟨some 0,s⟩).weaken ?_⟩
    rintro _ _ ⟨frame,small,entry,before⟩
    exact ⟨.inl (.inr ⟨u,ret,idle,first,d,_,entry,before,
      .inr ⟨Nat.le_trans small liveBound,later⟩⟩),kept.trans (KeepsWaiting.park frame),
      entry.facts.ready.core.priv⟩
  · have next := facts.pollTrace parked pc sp stack
    refine ⟨_,(next.map (Q := ParkAdvanceTick (roundSlot first n) w e sig) fun _ _ _ _ _ s => .inl ⟨some 0,s⟩).weaken ?_⟩
    rintro _ _ ⟨frame,again⟩
    exact ⟨.inl (.inl again.visit),kept.trans (KeepsWaiting.park frame),again.ready.core.priv⟩
  exact ⟨0,.here ⟨.inr ⟨u,ret,idle,first,v,facts,liveBound,run,pop⟩,kept,facts.ready.core.priv⟩⟩

theorem ParkHandler.advanceTrace (p : ParkHandler w e sig b u ret idle first n flag k x j a)
    (prev : ParkPrefix first n x.cpu.external)
    (out : ParkReturn w e sig b u ret idle flag (procWord (roundSlot first n) x.cpu.external 14)
      j a m l y) :
    ParkTraceCosted (roundSlot first n) w e sig (WaitingCut w e sig b x n) l y := by
  have plan := (p.restoreTrace prev out).map (Q := ParkAdvanceTick (roundSlot first n) w e sig)
    fun _ _ _ _ _ step => .inl ⟨u,step⟩
  refine parkTraceAfter plan (by split <;> decide) ?_
  rintro t z ⟨_,_,done,facts,bound,before,wait⟩
  have check := facts.checkWakeTrace done.cursor done.pc done.sp
  obtain ⟨_,_,tail⟩ : ParkTraceCosted (roundSlot first n) w e sig (WaitingCut w e sig b x n) t z := by
    refine parkTraceAfter check (by unfold retryCheckCost; split <;> omega) ?_
    rintro q c ⟨hc,fr,hit⟩
    obtain ⟨_,_,last⟩ := hc.afterCheckTrace (p.keepsWaiting out done fr) bound p.entry.lt before wait fr hit
    exact ⟨_,last⟩
  exact ⟨_,tail⟩

end Kernel.Proofs.Direct.RunGuardCold
