import Kernel.Proofs.NicAdminMacRest
import Kernel.Proofs.FlowCertAssemblyRestCases

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicAdmin.Mac
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Assembly.Slice (RestCoverage)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {d n : Nat}

theorem coverStep (cover : RestCoverage) (hb : Booted pin w e b)
    (first : Kernel.Proofs.Checked.FirstUser (traceWith e sig b) d) (lo : d ≤ n)
    (cov : CoveredPrefix e sig b (n+1)) (now : Carry w e sig b n) :
    Record w e sig b n ∧ Carry w e sig b (n+1) := by
  rcases cover hb first lo cov with ⟨_,_,checked⟩ | tick
  · rcases checked.attempt with ⟨gap,_⟩ | ⟨_,ret⟩
    · exact (cov n (Nat.lt_succ_self _) gap).elim
    · exact now.user hb.1 ret
  · obtain ⟨checks,carry⟩ := now.tick hb.1 tick
    exact ⟨.checked hb.1 now.hist checks,carry⟩

theorem coverCarry (cover : RestCoverage) (hb : Booted pin w e b)
    (first : Kernel.Proofs.Checked.FirstUser (traceWith e sig b) d) (start : Carry w e sig b d) :
    ∀ m, CoveredPrefix e sig b (d+m) → Carry w e sig b (d+m) := by
  intro m
  induction m with
  | zero => exact fun _ => start
  | succ m ih =>
    intro cov
    exact (coverStep cover hb first (Nat.le_add_right d m) cov
      (ih (cov.mono (Nat.le_succ _)))).2

theorem coverRecord (cover : RestCoverage) (hb : Booted pin w e b)
    (first : Kernel.Proofs.Checked.FirstUser (traceWith e sig b) d) (lo : d ≤ n)
    (cov : CoveredPrefix e sig b (n+1)) : Record w e sig b n := by
  have boot := bootEvidence hb sig
  have start : Carry w e sig b d :=
    ⟨boot.continuing first,boot.history hb first.2,boot.firstBar hb first⟩
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le lo
  exact (coverStep cover hb first lo cov
    (coverCarry cover hb first start m (cov.mono (Nat.le_succ _)))).1

theorem RestCoverage.remaining (cover : RestCoverage) : Remaining := by
  refine ⟨?_⟩
  intro w e sig b n hb cov _ hist
  rcases (bootEvidence hb sig).atTick hb n with log | ⟨i,le,first⟩
  · exact .checked hb.1 hist log
  exact coverRecord cover hb first le cov

theorem RestCoverage.macAdoption (cover : RestCoverage) : Kernel.Proofs.Checked.selectedMacAdoption :=
  (RestCoverage.remaining cover).macAdoption

end Kernel.Proofs.Direct.NicAdmin.Mac
