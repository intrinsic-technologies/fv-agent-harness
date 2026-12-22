import Kernel.Proofs.PipeRetryHandler
import Kernel.Proofs.PipeRetryLift
import Kernel.Proofs.ProcessBoundary

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PipeRetry
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.ProcessView hiding Frame
open RunGuardCold ProcessPipeCall
open SlotModel.Schedule (roundSlot)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
set_option pp.structureInstances false

open SlotModel.SysTransition (procWord)

theorem planAtEntry (lift : LiftPlan)
    (attempts : ∀ {w e sig b k n}, Booted pin w e b → FirstUser (traceWith e sig b) k →
      CoveredPrefix e sig b (k+n) → ScalarAttempts w e sig b k n) :
  ∀ {w e sig b k l u ret idle first n flag d x t a p wr},
    ParkHandler w e sig b u ret idle first n flag d x t a →
    let i := roundSlot first n
    let s := traceWith e sig b
    FirstUser s k → CoveredPrefix e sig b l → t ≤ l →
    (procWord i x.cpu.external 14).toNat = scalar wr →
    selected a.cpu.external i a.cpu.GPR[6] p wr → Transport.bootPipe link s t p.val →
    (∃ j, j < d ∧ ScalarIssue s k i j p wr ∧ Away s i j t ∧ AttemptEntry s i j t p) →
    ∃ j P m, j < d ∧ ScalarIssue s k i j p wr ∧ Away s i j t ∧ AttemptEntry s i j t p ∧
      0 < m ∧ Resume.PlanCost e sig P m t a
        (RetryPost w e sig b u ret idle flag (procWord i x.cpu.external 14) k l j t i p wr a m) ∧
      (∀ v z c o, P v z c o → ParkTick w e sig b v z c o) ∧
      (∀ r y, t ≤ r → r ≤ l → Span e sig P t a r y →
        AttemptPrefix s k i j t r p wr ∧
        ∀ v, t ≤ v → v < r → ∀ q side xs, Commit s k v q side xs → q = p) := by
  intro w e sig b k l u ret idle first n flag d x t a p wr h
  dsimp only
  rintro firstUser cov tl number choice _ ⟨j,jd,issue,away,entry⟩
  have sim := ProcessBoundary.replay (sig := sig) h.facts.boot
  have atStart := (sim.state (cov.mono tl)).trans h.facts.actual
  subst a
  have cut : k + (l-k) = l := by
    have := issue.start
    have := entry.before
    omega
  have input := handlerEntry h number choice
  have all := attempts (n := l-k) h.facts.boot firstUser (by rw [cut]; exact cov)
  obtain ⟨P,Q,m,pos,path,contract⟩ := all _ _ _ _ _ _ _ (by rw [cut]; exact tl) issue entry input
  have rich := lift (wr := wr) h number path contract.check contract.output
  refine ⟨j,fun v y z o => P v y z o ∧ ParkTick w e sig b v y z o,m,jd,issue,away,
    entry,pos,rich.history.weaken ?_,fun _ _ _ _ step => step.2,?_⟩
  · rintro r y ⟨span,elapsed,out,fr,done⟩
    refine ⟨out,fr,?_⟩
    intro rl
    have atEnd := (sim.state (cov.mono rl)).trans out.facts.actual
    subst y
    have body := span.map (Q := P) fun _ _ _ _ _ hit => hit.1
    exact ⟨contract.blocked r (by omega) (by omega) body done,
      contract.result r l (by omega) (by omega) body done⟩
  intro r y tr rl span
  obtain ⟨_,atY,checks⟩ := span.traced h.facts.actual h.facts.covered
  have atEnd := (sim.state (cov.mono rl)).trans atY
  rw [← atEnd] at span
  have body := span.map (Q := P) fun _ _ _ _ _ hit => hit.1
  have gap : Away (traceWith e sig b) (roundSlot first n) j r := by
    intro z jz zr user
    rcases Nat.lt_or_ge z t with zt | tz
    · exact away z jz zt user
    have cpl := (checks z tz zr).2.1.1.kernel
    have other := user.1
    rw [sim.state (cov.mono (show z ≤ l by omega))] at other
    exact absurd (cpl.symm.trans other) (by decide)
  exact ⟨contract.partialRun r tr (by omega) body gap,contract.other r tr (by omega) body⟩

end Kernel.Proofs.Direct.PipeRetry
