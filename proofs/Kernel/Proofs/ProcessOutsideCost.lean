import Kernel.Proofs.ProcessOutsideRoute
import Kernel.Proofs.UserCopyReplay
import Kernel.Proofs.RunGuardCost
import Kernel.Proofs.AssemblyTracePlan

namespace Kernel.Proofs.Direct.ProcessOutside.Net
open Kernel.Spec Kernel.Spec.Platform Kernel.Proofs.Checked.Execution
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192

abbrev Cost (e : PlatformEnv) (sig : SignalSchedule) (P : Check) :=
  Resume.PlanCost e sig (WithMetadata P)

variable {e : PlatformEnv} {sig : SignalSchedule}

theorem Cost.here {P : Check} {i : Nat} {b : PlatformState} {R : Resume.Post}
    (r : R i b) : Cost e sig P 0 i b R :=
  Resume.PlanCost.here r

theorem Cost.bind {P : Check} {n m i : Nat} {b : PlatformState} {R S : Resume.Post}
    (h : Cost e sig P n i b R)
    (next : ∀ {j c}, R j c → Cost e sig P m j c S) :
    Cost e sig P (n+m) i b S :=
  Resume.PlanCost.bind h next

theorem Cost.weaken {P : Check} {i n : Nat} {b : PlatformState} {R S : Resume.Post}
    (h : Cost e sig P n i b R) (f : ∀ {j c}, R j c → S j c) :
    Cost e sig P n i b S :=
  Resume.PlanCost.weaken h f

theorem Cost.recount {P : Check} {i n m : Nat} {b : PlatformState} {R : Resume.Post}
    (h : Cost e sig P n i b R) (eq : n = m) :
    Cost e sig P m i b R :=
  Resume.PlanCost.recount h eq

theorem Cost.map {P Q : Check} {i n : Nat} {b : PlatformState} {R : Resume.Post}
    (h : Cost e sig P n i b R)
    (f : ∀ k a c o, Edge e sig k a c o → P k a c o → Q k a c o) :
    Cost e sig Q n i b R :=
  Resume.PlanCost.map h fun k a c o edge p => ⟨f k a c o edge p.1,p.2⟩

theorem Cost.history {P : Check} {i n : Nat} {b : PlatformState} {R : Resume.Post}
    (h : Cost e sig P n i b R) :
    Cost e sig P n i b (fun j c => Span e sig P i b j c ∧ i+n ≤ j ∧ R j c) :=
  Resume.PlanCost.weaken (Resume.PlanCost.history h)
    fun r => ⟨r.1.map (fun _ _ _ _ _ ok => ok.1),r.2⟩

theorem Cost.mapState {P Q : Check} {i n : Nat} {b : PlatformState} {H R : Resume.Post}
    (path : Cost e sig P n i b R) (init : H i b)
    (step : ∀ {k a d o}, Edge e sig k a d o → P k a d o → H k a →
      Q k a d o ∧ H (k+1) d) :
    Cost e sig Q n i b (fun j c => R j c ∧ H j c) := by
  refine Resume.PlanCost.mapState path init ?_
  intro k a d o edge hit old
  obtain ⟨out,next⟩ := step edge hit.1 old
  exact ⟨⟨out,hit.2⟩,next⟩

theorem Cost.onTrace {P Q : Check} {i n : Nat} {b b₀ : PlatformState} {H R : Resume.Post}
    (path : Cost e sig P n i b R)
    (atI : traceWith e sig b₀ i = b) (cov : CoveredPrefix e sig b₀ i) (init : H i b)
    (step : ∀ {k a d o}, Edge e sig k a d o → P k a d o →
      traceWith e sig b₀ k = a → CoveredPrefix e sig b₀ k → H k a →
      Q k a d o ∧ H (k+1) d) :
    Cost e sig Q n i b (fun j c => R j c ∧ traceWith e sig b₀ j = c ∧
      CoveredPrefix e sig b₀ j ∧ H j c) := by
  refine Resume.PlanCost.onTrace path atI cov init ?_
  intro k a d o edge hit eq cv old
  obtain ⟨out,next⟩ := step edge hit.1 eq cv old
  exact ⟨⟨out,hit.2⟩,next⟩

theorem bindVariable {P : Check} {R S : Resume.Post} {i n : Nat} {x : PlatformState}
    (path : Cost e sig P n i x R)
    (next : ∀ {j y}, R j y → ∃ m, Cost e sig P m j y S) :
    ∃ m, Cost e sig P (n+m) i x S :=
  RunGuardCold.Cost.bindVariable path next

end Kernel.Proofs.Direct.ProcessOutside.Net

namespace Kernel.Proofs.CopyReplay
open Lean Elab Command
open Kernel.Proofs.Direct Kernel.Proofs.Direct.ProcessOutside.Net
set_option autoImplicit false

elab "outside_cost " dst:ident " [" rules:copyReplayRule,* "] " "in " roots:ident+ : command => do
  let basic : List (Name × Name) :=
    [(``Resume.PlanCost, ``Cost),
     (``Resume.PlanCost.here, ``Cost.here),
     (``Resume.PlanCost.bind, ``Cost.bind),
     (``Resume.PlanCost.map, ``Cost.map),
     (``Resume.PlanCost.weaken, ``Cost.weaken),
     (``Resume.PlanCost.recount, ``Cost.recount),
     (``Resume.PlanCost.history, ``Cost.history),
     (``Resume.PlanCost.onTrace, ``Cost.onTrace),
     (``Resume.PlanCost.mapState, ``Cost.mapState),
     (``RunGuardCold.Cost.bindVariable, ``bindVariable)]
  let mut table : NameMap Name := basic.foldl (fun t p => t.insert p.1 p.2) {}
  for r in rules.getElems do
    table := table.insert r.raw[0].getId r.raw[2].getId
  liftCoreM (run ⟨dst.getId,table⟩ (roots.map (·.getId)))

end Kernel.Proofs.CopyReplay
