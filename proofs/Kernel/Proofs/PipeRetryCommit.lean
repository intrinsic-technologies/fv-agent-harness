import Kernel.Proofs.PipeRetrySource
import Kernel.Proofs.PipeRetryTransfers
import Kernel.Proofs.ProcessSwitchWakeVisit

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PipeRetry
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.ProcessView hiding Frame
open RunGuardCold ProcessPipeCall ProcessSwitch
open SlotModel.Schedule (roundSlot)
open SlotModel.SysTransition (procWord)
open Kernel.Proofs.KernelObjects.Dispatch (kBlock)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x a y : PlatformState} {u : Option Slot} {ret : Addr}
  {idle flag wr : Bool} {first n d l j k t L m r : Nat}
  {p : Rings.Pipe} {xs : List UInt8}

private def Prior (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (i : Slot) (d : Nat) (x : PlatformState) (l : Nat) : Prop :=
  let s := traceWith e sig b
  ∃ j ip, j < d ∧ Away s i j l ∧ SavedIssue w e sig b j i ip (regRax (s j).cpu) 2 x ∧
    (nr s j < 2 → Frame (UserState.Reads i) (s j).cpu.external x.cpu.external)

private theorem answer (oldest : Prior w e sig b (roundSlot first n) d x l)
    (h : ParkHandler w e sig b u ret idle first n flag d x l a)
    (prev : ParkPrefix first n x.cpu.external)
    (cov : CoveredPrefix e sig b L)
    (hit : Commit (traceWith e sig b) k t p wr xs)
    (jd : j < d) (lt : l ≤ t) (tr : t < r) (rl : r ≤ L)
    (next : Next (traceWith e sig b) (roundSlot first n) j L)
    (post : RetryPost w e sig b u ret idle flag (procWord (roundSlot first n) x.cpu.external 14)
      k L j l (roundSlot first n) p wr a m r y) :
    PipeResult (who (traceWith e sig b) k) pin (traceWith e sig b) k (roundSlot first n) j L p wr := by
  obtain ⟨out,_,result⟩ := post
  have ok : y.cpu.GPR[0] ≠ kBlock := fun block => (result rl).1 block t lt tr xs hit
  obtain ⟨j',ip,jd',gap,saved,_⟩ := oldest
  have dl := h.elapsed
  have eq : j' = j := by
    obtain ⟨call,_⟩ := physicalArguments h jd' saved
    rcases Nat.lt_trichotomy j' j with before | same | later
    · exact (gap j before (by omega) next.start).elim
    · exact same
    exact (next.away j' later (by omega) ⟨call.1,call.2.1⟩).elim
  subst j'
  have wait : Waiting w e sig b j (roundSlot first n) ip
      (regRax (traceWith e sig b j).cpu) 2 d x :=
    ⟨saved,by rw [h.entry.facts.actual]; exact Frame.refl _⟩
  obtain ⟨z,_,land,frames,_⟩ := wait.wakeChosen h prev out ok (by omega) rl cov next
  have sim := ProcessBoundary.replay (sig := sig) h.facts.boot
  have cr := (sim.state (cov.mono rl)).trans out.facts.actual
  have cl := (sim.state cov).trans land.actual
  have returned : AttemptReturn (traceWith e sig b) (roundSlot first n) r L := by
    refine ⟨rl,?_,?_⟩
    · rw [cl,cr]
      exact frames.reads _
    rw [cr]
    exact (land.registers sim next.order).2.1
  rcases (result rl).2 ok next returned with success | ⟨_,_,none⟩
  · exact success
  exact (none t lt tr xs hit).elim

private theorem receiptAt {q : Rings.Pipe} {side : Bool}
    (h : ParkHandler w e sig b u ret idle first n flag d x l a)
    (prev : ParkPrefix first n x.cpu.external)
    (start : FirstUser (traceWith e sig b) k)
    (cov : CoveredPrefix e sig b L) (lt : l ≤ t) (tl : t < L)
    (hit : Commit (traceWith e sig b) k t p wr xs)
    (oldest : Prior w e sig b (roundSlot first n) d x l) :
    let i := roundSlot first n
    let s := traceWith e sig b
    (∃ j P m, j < d ∧ ScalarIssue s k i j q side ∧ Away s i j l ∧ AttemptEntry s i j l q ∧
      0 < m ∧ Resume.PlanCost e sig P m l a
        (RetryPost w e sig b u ret idle flag (procWord i x.cpu.external 14) k L j l i q side a m) ∧
      (∀ v z c o, P v z c o → ParkTick w e sig b v z c o) ∧
      (∀ r y, l ≤ r → r ≤ L → Span e sig P l a r y →
        AttemptPrefix s k i j l r q side ∧
        ∀ v, l ≤ v → v < r → ∀ row dir data, Commit s k v row dir data → row = q)) →
    (∃ j, j < d ∧ ScalarIssue s k i j p wr ∧ Away s i j l ∧ AttemptEntry s i j l p ∧
      Issuer pin s k t p wr xs i j ∧
      (∀ r, l ≤ r → r < t → ∀ ys, ¬ Commit s k r p wr ys) ∧
      (Next s i j L → PipeResult (who s k) pin s k i j L p wr)) ∨
    ∃ m r y, 0 < m ∧ l < r ∧ r ≤ t ∧
      ParkReturn w e sig b u ret idle flag (procWord i x.cpu.external 14) l a m r y ∧
      AttemptFrame i a y ∧
      (∀ {k' p' wr' v ys}, FirstUser s k' → l ≤ v → v < r → Commit s k' v p' wr' ys →
        owner p' wr' = i ∧ y.cpu.GPR[0] ≠ kBlock) := by
  dsimp only
  rintro ⟨j,P,m,jd,issue,away,entry,pos,path,tick,partialRun⟩
  have cut :
      (∃ r y, t < r ∧ r ≤ L ∧ Span e sig P l a r y ∧
        (Next (traceWith e sig b) (roundSlot first n) j L →
          RetryPost w e sig b u ret idle flag (procWord (roundSlot first n) x.cpu.external 14)
            k L j l (roundSlot first n) q side a m r y)) ∨
      ∃ r y, l < r ∧ r ≤ t ∧ Span e sig P l a r y ∧
        RetryPost w e sig b u ret idle flag (procWord (roundSlot first n) x.cpu.external 14)
          k L j l (roundSlot first n) q side a m r y := by
    by_cases next : Next (traceWith e sig b) (roundSlot first n) j L
    · have user := (ProcessBoundary.visit h.facts.boot cov next.stop).2.user.cpu.ready.slot.user.cpl
      obtain ⟨r,y,long,rl,span,_,post⟩ := byUser path (fun step => (tick _ _ _ _ step).1.1.kernel)
        h.facts.actual h.facts.covered (by omega) user
      rcases Nat.lt_or_ge t r with tr | rt
      · exact .inl ⟨r,y,tr,rl,span,fun _ => post⟩
      exact .inr ⟨r,y,by omega,rt,span,post⟩
    rcases path.until (show l ≤ t+1 by omega) with ⟨r,y,span,long,upper,post⟩ | ⟨y,span⟩
    · rcases Nat.lt_or_ge t r with tr | rt
      · exact .inl ⟨r,y,tr,by omega,span,fun _ => post⟩
      exact .inr ⟨r,y,by omega,rt,span,post⟩
    exact .inl ⟨t+1,y,by omega,tl,span,fun later => (next later).elim⟩
  rcases cut with ⟨r,y,tr,rl,span,post⟩ | ⟨r,y,lr,rt,span,out,fr,result⟩
  · obtain ⟨part,other⟩ := partialRun r y (by omega) rl span
    have same := other t lt tr p wr xs hit
    subst p
    obtain ⟨dir,issuer⟩ := part.origin t lt tr wr xs hit
    subst wr
    refine .inl ⟨j,jd,issue,away,entry,issuer,?_,fun next =>
      answer oldest h prev cov hit jd lt tr rl next (post next)⟩
    intro v lv vt ys earlier
    exact Nat.ne_of_lt vt (part.once v lv (by omega) t lt tr ys xs earlier hit)
  refine .inr ⟨m,r,y,pos,lr,rt,out,fr,?_⟩
  intro k' p' wr' v ys first' lv vr event
  have ek := first'.unique start
  subst k'
  obtain ⟨part,other⟩ := partialRun r y (Nat.le_of_lt lr) (by omega) span
  have same := other v lv vr p' wr' ys event
  subst p'
  obtain ⟨dir,_⟩ := part.origin v lv vr wr' ys event
  subst wr'
  exact ⟨issue.role.symm,fun block => (result (by omega)).1 block v lv vr ys event⟩

theorem sleepingTransfer (plan : SleepingPlan) : SleepingTransfer := by
  intro w e sig b u ret idle first n flag d x l a k t L p wr xs q side h sleep
  dsimp only
  intro prev firstUser cov lt tl number sel boot hit
  have small : scalar side < 4 := by cases side <;> decide
  exact receiptAt (q := q) (side := side) h prev firstUser cov lt tl hit (localOrigin h sleep (by omega))
    (plan h sleep firstUser cov (by omega) number sel boot)

end Kernel.Proofs.Direct.PipeRetry
