import Kernel.Proofs.NetworkConfig
import Kernel.Proofs.UserCopyBoundary

namespace Kernel.Proofs.Direct.CopyGuard
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Proofs.Checked.Execution
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000

def Agreement (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState) : Prop :=
  ∀ k, Kernel.Spec.Execution.CoveredPrefix e sig b k →
    Kernel.Spec.Execution.traceWith e sig b k = traceWith e sig b k

variable {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
  {k t d : Nat} {i : Fin 16} {P : Addr → Prop}

theorem Agreement.covered (eq : Agreement e sig b)
    (cov : Kernel.Spec.Execution.CoveredPrefix e sig b k) : CoveredPrefix e sig b k := by
  intro j lt gap
  apply cov j lt
  change Kernel.Spec.Execution.UserGap e
    (raiseSignal (sig j) (Kernel.Spec.Execution.traceWith e sig b j))
  rw [eq j (cov.mono (Nat.le_of_lt lt))]
  exact gap

theorem Agreement.dispatch (eq : Agreement e sig b)
    (cov : Kernel.Spec.Execution.CoveredPrefix e sig b k)
    (h : UserCopy.dispatched lm (traceWith e sig b) d k i) :
    UserCopy.dispatched lm (Kernel.Spec.Execution.traceWith e sig b) d k i := by
  unfold UserCopy.dispatched
  rw [eq d (cov.mono h.1)]
  refine ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,?_⟩
  intro j lo hi
  rw [eq j (cov.mono hi)]
  exact h.2.2.2.2 j lo hi

theorem Agreement.inside (eq : Agreement e sig b)
    (cov : Kernel.Spec.Execution.CoveredPrefix e sig b t)
    (h : UserCopy.insideCall (Kernel.Spec.Execution.traceWith e sig b) k t) :
    UserCopy.insideCall (traceWith e sig b) k t := by
  refine ⟨h.1,?_⟩
  intro j lo hi
  rw [← eq j (cov.mono hi),← eq k (cov.mono h.1)]
  exact h.2 j lo hi

theorem Run.atStep (plan : Run e sig k (traceWith e sig b k) P)
    (start : CoveredPrefix e sig b k) (inside : UserCopy.insideCall (traceWith e sig b) k t) :
    Logged e sig (traceWith e sig b k) P t (traceWith e sig b t) (traceWith e sig b (t+1))
      (obsWith e sig b t) := by
  have lo := inside.1
  have path : ∃ c, Span e sig (Logged e sig (traceWith e sig b k) P)
      k (traceWith e sig b k) (t+1) c := by
    rcases plan (t+1) (Nat.le.step lo) with ⟨j,c,span,hi,pop⟩ | path
    · rcases Nat.lt_or_eq_of_le hi with lt | rfl
      · have left := span.fold (fun r _ => k ≤ r) (Nat.le_refl _)
          (fun _ _ _ _ prev _ _ => Nat.le.step prev)
        rw [← (span.traced rfl start).2.1] at pop
        rcases Nat.lt_or_eq_of_le left with later | rfl
        · exact ((inside.2 j left (Nat.le_of_lt_succ lt)).2 later pop).elim
        · omega
      exact ⟨c,span⟩
    exact path
  obtain ⟨_,span⟩ := path
  exact (span.traced rfl start).2.2 t lo (Nat.lt_succ_self _)

theorem Agreement.store (eq : Agreement e sig b)
    (plan : Run e sig k (traceWith e sig b k) P)
    (inside : UserCopy.insideCall (Kernel.Spec.Execution.traceWith e sig b) k t)
    (cov : Kernel.Spec.Execution.CoveredPrefix e sig b (t+1)) {p : Addr} {v : UInt8}
    (hit : (p,v) ∈ storesAt e (Kernel.Spec.Execution.steppedWith e sig b t)) :
    UserCopy.scratch awsInterruptProfile (Kernel.Spec.Execution.traceWith e sig b) k p ∨ P p := by
  have atT := cov.mono (Nat.le_succ t)
  change (p,v) ∈ storesAt e (raiseSignal (sig t) (Kernel.Spec.Execution.traceWith e sig b t)) at hit
  rw [eq t atT] at hit
  have log := plan.atStep (eq.covered (atT.mono inside.1)) (eq.inside atT inside) p v hit
  unfold UserCopy.scratch
  rw [eq k (atT.mono inside.1)]
  exact log

variable [Kernel.Proofs.NetworkConfig]

theorem Coverage.release (sites : Coverage)
    (agree : ∀ {w e sig b}, Booted pin w e b → Agreement e sig b) :
    selectedUserCopyConfinement := by
  intro sig
  refine ⟨rfl,?_⟩
  intro w e b boot _ _ _ k cov seen
  have eq := agree (sig := sig) boot
  have here := eq k cov
  have visit (priv : (Kernel.Spec.Execution.traceWith e sig b k).cpu.CPL = 0) :
      ∃ i, Site e sig k (traceWith e sig b k) i ∧
        ((traceWith e sig b k).cpu.RIP = lm.rxCopyEntryPc → Active (traceWith e sig b) i k) := by
    rw [here] at priv
    have next : CoveredPrefix e sig b (k+1) := by
      refine covered_succ_iff.mpr ⟨eq.covered cov,?_⟩
      intro gap
      have ring := gap_at_user gap
      rw [priv] at ring
      contradiction
    obtain ⟨j,le,prior⟩ := seen
    change (Kernel.Spec.Execution.traceWith e sig b j).cpu.CPL = 3 at prior
    rw [eq j (cov.mono le)] at prior
    exact sites boot next ⟨j,le,prior⟩ priv priv
  constructor
  · intro priv pc
    obtain ⟨i,site,act⟩ := visit priv
    change (Kernel.Spec.Execution.traceWith e sig b k).cpu.RIP = lm.rxCopyEntryPc at pc
    rw [here] at pc
    obtain ⟨arg,plan⟩ := site.1 pc
    have ring : (traceWith e sig b k).cpu.CPL = 0 := by rw [← here]; exact priv
    obtain ⟨d,_,disp⟩ := (act pc).current ring (by rw [pc]; decide)
    refine ⟨i,?_,⟨d,eq.dispatch cov disp⟩,?_⟩
    · change regRdi (Kernel.Spec.Execution.traceWith e sig b k).cpu = _
      rw [here]
      exact arg
    intro t inside step p v mem
    refine (eq.store plan inside step mem).imp_right ?_
    change Out (traceWith e sig b k) i p → Out (Kernel.Spec.Execution.traceWith e sig b k) i p
    rw [here]
    exact id
  · intro priv pc
    obtain ⟨_,site,_⟩ := visit priv
    change (Kernel.Spec.Execution.traceWith e sig b k).cpu.RIP = lm.copyFromUserPc ∨
      (Kernel.Spec.Execution.traceWith e sig b k).cpu.RIP = lm.copyStrFromUserPc at pc
    rw [here] at pc
    intro t inside step p v mem
    refine (eq.store (site.2 pc) inside step mem).imp_right ?_
    change In (traceWith e sig b k) p → In (Kernel.Spec.Execution.traceWith e sig b k) p
    rw [here]
    exact id

end Kernel.Proofs.Direct.CopyGuard
