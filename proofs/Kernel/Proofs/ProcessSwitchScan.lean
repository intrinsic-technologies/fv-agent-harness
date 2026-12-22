import Kernel.Proofs.ProcessSwitchFresh
import Kernel.Proofs.ProcessSwitchRetry
import Kernel.Proofs.ProcessSwitchBoundary

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open RunGuardCold
open SlotModel.Schedule (stateWord scanFirst OutsideScan IdleOutside RoundEntry Tried
  Rechecked retryIndex retryTailCost)
open SlotModel.SysTransition (AtSchedule)
open SlotModel.FaultDispatch (idle_scan)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 520000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y a : PlatformState} {u : Option (Fin 16)} {ret ip result sp : Addr}
  {j k l m n first q : Nat} {idle : Bool} {i : Fin 16} {status : BitVec 32}

def ScanEnd (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (u : Option (Fin 16)) (ret : Addr) : Resume.Post := fun k x =>
  WaitingState w e sig b k x u ret ∨
  (∃ idle first n flag, ParkEntry w e sig b u ret idle first n flag k x ∧
    ParkPrefix first n x.cpu.external) ∨
  (∃ v, ParkFacts w e sig b u ret false k x ∧ stateWord x.cpu.external v = 1 ∧
    ParkChoice v ret (view x))

def ScanPlan (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (u : Option (Fin 16)) (ret : Addr) (k : Nat) (x : PlatformState) : Prop :=
  ∃ m, 0 < m ∧ Resume.PlanCost e sig (ParkScanTick w e sig (some 0)) m k x
    (fun l y => ScanEnd w e sig b u ret l y ∧ Frame ParkOutside x.cpu.external y.cpu.external)

private theorem finishScan {P : Addr → Prop}
    (region : ∀ p, ParkOutside p → P p) (pos : 0 < m)
    (prev : NoRunBefore first n x.cpu.external)
    (plan : Resume.PlanCost e sig (ParkScanTick w e sig (some 0)) m k x (fun l y =>
      ParkFacts w e sig b u ret false l y ∧ Frame P x.cpu.external y.cpu.external ∧
      Tried idle first n ret (view y))) : ScanPlan w e sig b u ret k x := by
  suffices ∃ d, Resume.PlanCost e sig (ParkScanTick w e sig (some 0)) (m+d) k x
      (fun l y => ScanEnd w e sig b u ret l y ∧ Frame ParkOutside x.cpu.external y.cpu.external) by
    obtain ⟨d,done⟩ := this
    exact ⟨m+d,by omega,done⟩
  apply Cost.bindVariable plan
  rintro l y ⟨facts,fr,tried⟩
  have outside := fr.mono (Q := ParkOutside) region
  have before : NoRunBefore first n y.cpu.external := by
    intro t lt
    rw [ParkOutside.state outside]
    exact prev t lt
  rcases waitingEnd tried before with ⟨d,_,retry⟩ | ⟨parked,pc,sp,stack⟩ | ⟨v,run,pop⟩
  · refine ⟨_,(facts.retryTrace retry rfl).weaken ?_⟩
    rintro _ _ ⟨keep,_,entry,prior⟩
    exact ⟨.inr (.inl ⟨idle,first,d,_,entry,prior⟩),outside.trans keep⟩
  · refine ⟨_,(facts.pollTrace parked pc sp stack).weaken ?_⟩
    rintro _ _ ⟨keep,again⟩
    exact ⟨.inl again,outside.trans keep⟩
  have tail := facts.scanJournal (P := Inputs) (Q := ParkChoice v ret)
    (fun _ hp => hp.1) (fun _ hp => hp) (ScanLog.DirectProof.RunGuardCold.parkPopCert pop)
    (fun out mt => out.matched mt)
  refine ⟨_,tail.weaken ?_⟩
  rintro _ _ ⟨after,keep,pick⟩
  exact ⟨.inr (.inr ⟨v,after,(stateWord.frame keep v).trans run,pick⟩),
    outside.trans (keep.mono fun _ hp => hp.1)⟩

theorem scanStart (h : ParkFacts w e sig b u 0x2070b2 false k x)
    (start : AtSchedule (view x)) : ScanPlan w e sig b u 0x2070b2 k x := by
  have plan := h.scanJournal (P := OutsideScan) (Q := Tried false (scanFirst x.cpu.external) 0 0x2070b2)
    (fun _ hp => idle_scan (ParkOutside.idle hp)) (fun _ hp => hp.1)
    (ScanLog.Checked.SlotModel.Schedule.try_round (RoundEntry.syscall start) rfl)
    (fun out mt => out.matched mt)
  exact finishScan (fun _ hp => idle_scan (ParkOutside.idle hp)) (by omega)
    (fun _ lt => by omega) plan

theorem scanRound (h : ParkFacts w e sig b u ret false k x)
    (start : RoundEntry ret (view x)) : ScanPlan w e sig b u ret k x := by
  have plan := h.scanJournal (P := OutsideScan) (Q := Tried false (scanFirst x.cpu.external) 0 ret)
    (fun _ hp => idle_scan (ParkOutside.idle hp)) (fun _ hp => hp.1)
    (ScanLog.Checked.SlotModel.Schedule.try_round start rfl)
    (fun out mt => out.matched mt)
  exact finishScan (fun _ hp => idle_scan (ParkOutside.idle hp)) (by omega)
    (fun _ lt => by omega) plan

theorem scanIdle (h : WaitingState w e sig b k x u ret) : ScanPlan w e sig b u ret k x := by
  have facts := h.scan.parkFacts (fun v eq => (h.sleeper (h.active v eq)).2.2.1)
  have plan := facts.scanJournal (P := IdleOutside) (Q := Tried true (scanFirst x.cpu.external) 0 ret)
    (fun _ hp => ParkOutside.idle hp) (fun _ hp => hp.1)
    (ScanLog.Checked.SlotModel.Schedule.try_idle h.poll rfl) (fun out mt => out.matched mt)
  exact finishScan (fun _ hp => ParkOutside.idle hp) (by omega) (fun _ lt => by omega) plan

theorem scanAgain (h : ParkFacts w e sig b u ret false k x) (lt : n < 16)
    (prev : NoRunBefore first n x.cpu.external)
    (entry : Rechecked idle first n ret 0x2085f0 (view x)) : ScanPlan w e sig b u ret k x := by
  have cert := ScanLog.Checked.SlotModel.Schedule.retry_resume lt entry
  have plan := h.scanJournal (P := Inputs) (Q := Tried idle first (retryIndex first n x.cpu.external) ret)
    (fun _ hp => hp.1) (fun _ hp => hp)
    (ScanLog.Cert.weaken cert fun _ out =>
      ⟨out.1,by rw [out.2]; exact .refl _⟩) (fun out mt => out.matched mt)
  exact finishScan (fun _ hp => hp.1) (by unfold retryTailCost; split <;> omega)
    prev.rechecked plan

theorem ScanPlan.byUser (h : ScanPlan w e sig b u ret k x)
    (actual : traceWith e sig b k = x) (cov : CoveredPrefix e sig b k)
    (le : k ≤ l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    ∃ t y, k < t ∧ t ≤ l ∧ Span e sig (ParkScanTick w e sig (some 0)) k x t y ∧
      ScanEnd w e sig b u ret t y ∧ Frame ParkOutside x.cpu.external y.cpu.external := by
  obtain ⟨_,pos,plan⟩ := h
  obtain ⟨t,y,lo,hi,path,_,out⟩ := ProcessSwitch.byUser plan
    (fun tick => tick.root.1.1.1.priv.1) actual cov le user
  exact ⟨t,y,by omega,hi,path,out⟩

theorem Waiting.scan (s : Waiting w e sig b j i ip result status q x) (hw : valid w)
    (path : Span e sig (ParkScanTick w e sig u) k x l y)
    (fr : Frame ParkOutside x.cpu.external y.cpu.external) :
    Waiting w e sig b j i ip result status q y :=
  ⟨s.saved.held (ParkOutside.peer fr i).held,s.reads.trans ((Frames.scan hw path fr i).reads i)⟩

theorem WaitingFresh.scan (s : WaitingFresh i ip sp a x) (hw : valid w)
    (path : Span e sig (ParkScanTick w e sig u) k x l y)
    (fr : Frame ParkOutside x.cpu.external y.cpu.external) :
    WaitingFresh i ip sp a y :=
  s.peer (ParkOutside.peer fr i) ((Frames.scan hw path fr i).reads i)

open SlotModel.Schedule (roundSlot HeldBytes ParkedBytes)

theorem beforeRescan {t : Nat} {nr : Addr} {flag : Bool} {z : PlatformState}
    (h : ParkHandler w e sig b u ret idle first n flag k x t a)
    (prev : ParkPrefix first n x.cpu.external)
    (out : ParkReturn w e sig b u ret idle flag nr t a m l y)
    (kept : Frames (roundSlot first n) y z) :
    NoRunBefore first n z.cpu.external := by
  have prior := (parkAfterBody prev h.entry.blocked h.outside out.state (z := y) (.refl _)).2.1
  intro d earlier
  have ne := roundSlot.distinct earlier h.entry.lt first
  have eq : stateWord z.cpu.external (roundSlot first d) =
      stateWord y.cpu.external (roundSlot first d) :=
    (kept.peer _ ne).load (n := 32)
      ((ParkedBytes.state _).mono fun _ hp => HeldBytes.ofParked hp)
  rw [eq]
  exact prior d earlier

end Kernel.Proofs.Direct.ProcessSwitch
