import Kernel.Proofs.HighCopyIngressAfterStep
import Kernel.Proofs.FlowCertAssemblyRestCoverage

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunIngress
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Assembly Assembly.Slice
open BootPair (VisitAt)
open RunGuardCold (adminPath)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {poll : Invariant} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {d t : Nat}

theorem visitPrefix (h : RestCostedCases poll)
    (hb : Booted pin w e b) (first : Kernel.Proofs.Checked.FirstUser (traceWith e sig b) d) :
    Resume.PrefixPlan e sig (RestEdge w e sig b) d (traceWith e sig b d)
      (fun k x => ¬ CoveredPrefix e sig b (k+1) ∧
        VisitAt w e sig b (poll w e sig b) k x) := by
  have start := adminStartup hb (adminPath hb sig)
  obtain ⟨here,chosen,_⟩ := fromStartup hb start.toPrefix first
  let inv : Resume.Post := fun k x =>
    traceWith e sig b k = x ∧ VisitAt w e sig b (poll w e sig b) k x
  refine Resume.PrefixPlan.loop inv ⟨rfl,.inl ⟨here,0,afterFirst chosen hb⟩⟩ ?_
  rintro k x ⟨eq,hit⟩
  subst x
  by_cases cov : CoveredPrefix e sig b (k+1)
  · obtain ⟨n,pos,plan⟩ := h.visit hb cov hit
    apply plan.history.toPrefix.weaken
    rintro j c ⟨path,bound,next⟩
    have actual := (path.traced (b₀ := b) rfl (cov.mono (Nat.le_succ k))).2.1
    exact .inr ⟨by omega,actual,next⟩
  exact .here (.inl ⟨cov,hit⟩)

theorem userChecked (h : RestCostedCases poll) (hb : Booted pin w e b)
    (first : Kernel.Proofs.Checked.FirstUser (traceWith e sig b) d) (lo : d ≤ t) (cov : CoveredPrefix e sig b t)
    (ring : (traceWith e sig b t).cpu.CPL = 3) :
    ∃ i, UserRun.Checked w e sig b t (traceWith e sig b t) i := by
  obtain ⟨j,lj,hj,out,covJ,_,steps⟩ := (visitPrefix h hb first).traceBound (b₀ := b) (k := t+1)
    rfl (cov.mono lo) (by omega)
  rcases Nat.lt_or_eq_of_le hj with lt | rfl
  · obtain ⟨gap,hit⟩ := out.resolve_left (Nat.ne_of_lt lt)
    have eq : j = t := by
      apply Nat.le_antisymm (Nat.le_of_lt_succ lt)
      apply Nat.not_lt.mp
      intro small
      exact gap (cov.mono small)
    subst j
    rcases hit with ⟨p,slot,src⟩ | ⟨priv,_,_⟩
    · exact ⟨slot,((src.user.cpu.stepCases p src.user.system.tables).elim id
        (h.decode p src)).checked⟩
    · rw [ring] at priv
      contradiction
  · rcases (steps t lo (Nat.lt_succ_self _)).2 with ⟨i,_,chk⟩ | step
    · exact ⟨i,chk⟩
    · have kernel := step.1.1.kernel
      rw [ring] at kernel
      contradiction

end Kernel.Proofs.Direct.RunIngress
