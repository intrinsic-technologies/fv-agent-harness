import Kernel.Proofs.UserCopyCallerTest
import Kernel.Proofs.RunGuardCost
import Kernel.Proofs.AssemblyTracePlan

namespace Kernel.Proofs.Direct.CopyGuard.Caller
open Kernel.Spec.Platform Kernel.Spec.Execution
set_option autoImplicit false
set_option maxRecDepth 4096

abbrev PlanCost (test : Test) (e : PlatformEnv) (sig : SignalSchedule) (P : Check) :=
  Resume.PlanCost e sig (fun k a c o => P k a c o ∧ test e sig k a)

variable {test : Test} {e : PlatformEnv} {sig : SignalSchedule}

theorem PlanCost.here {P : Check} {i : Nat} {b : PlatformState} {R : Resume.Post}
    (r : R i b) : PlanCost test e sig P 0 i b R :=
  Resume.PlanCost.here r

theorem PlanCost.bind {P : Check} {n m i : Nat} {b : PlatformState} {R S : Resume.Post}
    (h : PlanCost test e sig P n i b R)
    (next : ∀ {j c}, R j c → PlanCost test e sig P m j c S) :
    PlanCost test e sig P (n+m) i b S :=
  Resume.PlanCost.bind h next

theorem PlanCost.weaken {P : Check} {i n : Nat} {b : PlatformState} {R S : Resume.Post}
    (h : PlanCost test e sig P n i b R) (f : ∀ {j c}, R j c → S j c) :
    PlanCost test e sig P n i b S :=
  Resume.PlanCost.weaken h f

theorem PlanCost.recount {P : Check} {i n m : Nat} {b : PlatformState} {R : Resume.Post}
    (h : PlanCost test e sig P n i b R) (eq : n = m) :
    PlanCost test e sig P m i b R :=
  Resume.PlanCost.recount h eq

theorem PlanCost.map {P Q : Check} {i n : Nat} {b : PlatformState} {R : Resume.Post}
    (h : PlanCost test e sig P n i b R)
    (f : ∀ k x y o, Edge e sig k x y o → P k x y o → Q k x y o) :
    PlanCost test e sig Q n i b R :=
  Resume.PlanCost.map h fun k x y o edge p => ⟨f k x y o edge p.1,p.2⟩

theorem PlanCost.history {P : Check} {i n : Nat} {b : PlatformState} {R : Resume.Post}
    (h : PlanCost test e sig P n i b R) :
    PlanCost test e sig P n i b (fun j c => Span e sig P i b j c ∧ i+n ≤ j ∧ R j c) :=
  Resume.PlanCost.weaken (Resume.PlanCost.history h) fun r =>
    ⟨r.1.map (fun _ _ _ _ _ ok => ok.1),r.2⟩

theorem PlanCost.mapState {P Q : Check} {i n : Nat} {b : PlatformState} {H R : Resume.Post}
    (h : PlanCost test e sig P n i b R) (init : H i b)
    (step : ∀ {k a c o}, Edge e sig k a c o → P k a c o → H k a →
      Q k a c o ∧ H (k+1) c) :
    PlanCost test e sig Q n i b (fun j c => R j c ∧ H j c) := by
  refine Resume.PlanCost.mapState h init ?_
  intro k a c o edge check inv
  obtain ⟨next,kept⟩ := step edge check.1 inv
  exact ⟨⟨next,check.2⟩,kept⟩

theorem costCarry {i n : Nat} {b : PlatformState} {P X : Check} {H R : Resume.Post}
    (h : PlanCost test e sig P n i b R) (init : H i b)
    (step : ∀ {k a d o}, Edge e sig k a d o → P k a d o → H k a →
      X k a d o ∧ H (k+1) d) :
    PlanCost test e sig (fun k a d o => P k a d o ∧ X k a d o) n i b
      (fun j c => R j c ∧ H j c) := by
  refine PlanCost.mapState h init ?_
  intro k a d o edge p inv
  obtain ⟨extra,kept⟩ := step edge p inv
  exact ⟨⟨p,extra⟩,kept⟩

theorem bindVariable {P : Check} {R S : Resume.Post} {i n : Nat} {x : PlatformState}
    (p : PlanCost test e sig P n i x R)
    (next : ∀ {j y}, R j y → ∃ m, PlanCost test e sig P m j y S) :
    ∃ m, PlanCost test e sig P (n+m) i x S :=
  RunGuardCold.Cost.bindVariable p next

end Kernel.Proofs.Direct.CopyGuard.Caller
