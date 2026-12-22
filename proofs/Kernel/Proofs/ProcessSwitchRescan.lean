import Kernel.Proofs.ProcessSwitchAdvance

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open RunGuardCold
open SlotModel.Schedule (roundSlot Rechecked stateWord retryIndex retryTailCost Tried RunAt)
open SlotModel.SysTransition (procWord)
open Kernel.Proofs.KernelObjects.Dispatch (kBlock)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 540000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x a y z : PlatformState} {u : Option (Fin 16)} {ret ip result sp : Addr}
  {j k l m n first q t r : Nat} {idle flag : Bool} {i : Fin 16} {status : BitVec 32}

theorem wakePick (h : ParkFacts w e sig b u ret false k x) (lt : n < 16)
    (entry : Rechecked idle first n ret 0x2085f0 (view x))
    (run : stateWord x.cpu.external (roundSlot first n) = 1) :
    Resume.PlanCost e sig (ParkScanTick w e sig (some 0))
      (3 + (9 + if idle then 9 else 0)) k x (fun t y =>
        ParkFacts w e sig b u ret false t y ∧ ParkChoice (roundSlot first n) ret (view y) ∧
        Frame ParkOutside x.cpu.external y.cpu.external) := by
  have cert := ScanLog.Checked.SlotModel.Schedule.retry_resume lt entry
  have start := h.scanJournal (P := Inputs)
    (Q := Tried idle first (retryIndex first n x.cpu.external) ret)
    (fun _ hp => hp.1) (fun _ hp => hp)
    (ScanLog.Cert.weaken cert fun _ out =>
      ⟨out.1,by rw [out.2]; exact .refl _⟩) (fun out mt => out.matched mt)
  have idx : retryIndex first n x.cpu.external = n := by
    unfold retryIndex
    rw [ite_eq_left run]
  have cost : retryTailCost first n (view x).ram = 3 := by
    change retryTailCost first n x.cpu.external = 3
    unfold retryTailCost
    rw [ite_eq_left run]
  rw [idx,cost] at start
  apply start.bind
  rintro t y ⟨p,fr,tried⟩
  have here : RunAt first n n (roundSlot first n) (view y).ram :=
    ⟨Nat.le_refl _,lt,rfl,fun _ lo hi => by omega,(stateWord.frame fr _).trans run⟩
  have pop := tried.picked here
  have tail := p.scanJournal (P := Inputs) (Q := ParkChoice (roundSlot first n) ret)
    (fun _ hp => hp.1) (fun _ hp => hp) (ScanLog.DirectProof.RunGuardCold.parkPopCert pop)
    (fun out mt => out.matched mt)
  apply tail.weaken
  rintro _ _ ⟨after,last,pick⟩
  exact ⟨after,pick,(fr.trans last).mono fun _ hp => hp.1⟩

theorem Waiting.retryScan (s : Waiting w e sig b j (roundSlot first n) ip result 2 q x)
    (h : ParkHandler w e sig b u ret idle first n flag k x t a)
    (prev : ParkPrefix first n x.cpu.external)
    (out : ParkReturn w e sig b u ret idle flag (procWord (roundSlot first n) x.cpu.external 14)
      t a m r y)
    (blocked : y.cpu.GPR[0] = kBlock →
      Frame (UserState.Reads (roundSlot first n)) a.cpu.external y.cpu.external)
    (le : r ≤ l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    ∃ d c, r < d ∧ d ≤ l ∧ Frames (roundSlot first n) y c ∧
      if y.cpu.GPR[0] = kBlock then
        ScanEnd w e sig b u ret d c ∧ Waiting w e sig b j (roundSlot first n) ip result 2 q c
      else ParkFacts w e sig b u ret false d c ∧ ParkChoice (roundSlot first n) ret (view c) ∧
        Waiting w e sig b j (roundSlot first n) ip y.cpu.GPR[0] 1 r c := by
  obtain ⟨_,pos,advance⟩ := s.retry h prev out blocked
  obtain ⟨d,c,lo,hi,_,_,facts,hit,keep,waiting⟩ := byUser advance
    (fun tick => (tick.checks (b := b) h.facts.boot.1).2.priv)
    out.facts.actual out.facts.covered le user
  have hw := h.facts.boot.1
  by_cases block : y.cpu.GPR[0] = kBlock
  · rw [ite_eq_left block] at waiting
    have plan := scanAgain facts h.entry.lt (beforeRescan h prev out keep) hit
    obtain ⟨p,z,lower,upper,path,last,fr⟩ := plan.byUser facts.actual facts.covered hi user
    refine ⟨p,z,by omega,upper,keep.trans (Frames.scan hw path fr _),?_⟩
    rw [ite_eq_left block]
    exact ⟨last,waiting.scan hw path fr⟩
  rw [ite_eq_right block] at waiting
  obtain ⟨p,z,lower,upper,path,_,endAt,pick,fr⟩ :=
    byUser (wakePick facts h.entry.lt hit waiting.saved.state)
      (fun tick => tick.root.1.1.1.priv.1) facts.actual facts.covered hi user
  refine ⟨p,z,by omega,upper,keep.trans (Frames.scan hw path fr _),?_⟩
  rw [ite_eq_right block]
  exact ⟨endAt,pick,waiting.scan hw path fr⟩

end Kernel.Proofs.Direct.ProcessSwitch
