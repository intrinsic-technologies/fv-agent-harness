import Kernel.Proofs.HighCopySilentCore

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunIngress
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {rx : Rx}
  {b x y a z : PlatformState} {k i j : Nat} {o : StepObs}
namespace Silent
open Resume

def Both (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (P : Check) : Check :=
  fun k x z o => P k x z o ∧ Good w e sig k x z o

abbrev Plan (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (P : Check) :=
  Resume.Plan e sig (Both w e sig P)

abbrev PlanCost (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (P : Check) :=
  Resume.PlanCost e sig (Both w e sig P)

variable {P Q : Check} {n m : Nat} {R S H : Resume.Post}

theorem Plan.ofSafe [Safe w e sig P] (path : Resume.Plan e sig P i x R) :
    Plan w e sig P i x R :=
  path.map fun _ _ _ _ edge step => ⟨step,Safe.good (P := P) edge step⟩

theorem PlanCost.ofSafe [Safe w e sig P] (path : Resume.PlanCost e sig P n i x R) :
    PlanCost w e sig P n i x R :=
  path.map fun _ _ _ _ edge step => ⟨step,Safe.good (P := P) edge step⟩

theorem project (w : InitialWorld) {e : PlatformEnv} {sig : SignalSchedule}
    {P Q : Check} {i : Nat} {x : PlatformState} {R : Resume.Post}
    (path : Plan w e sig P i x R)
    (f : ∀ k x y o, Edge e sig k x y o → P k x y o → Q k x y o) :
    Plan w e sig Q i x R :=
  Resume.Plan.map path fun _ _ _ _ edge step => ⟨f _ _ _ _ edge step.1,step.2⟩

theorem projectCost (w : InitialWorld) {e : PlatformEnv} {sig : SignalSchedule}
    {P Q : Check} {i n : Nat} {x : PlatformState} {R : Resume.Post}
    (path : PlanCost w e sig P n i x R)
    (f : ∀ k x y o, Edge e sig k x y o → P k x y o → Q k x y o) :
    PlanCost w e sig Q n i x R :=
  Resume.PlanCost.map path fun _ _ _ _ edge step => ⟨f _ _ _ _ edge step.1,step.2⟩

theorem history (w : InitialWorld) {e : PlatformEnv} {sig : SignalSchedule}
    {P : Check} {i n : Nat} {x : PlatformState} {R : Resume.Post}
    (path : PlanCost w e sig P n i x R) :
    PlanCost w e sig P n i x (fun j c => Span e sig P i x j c ∧ i+n ≤ j ∧ R j c) :=
  (Resume.PlanCost.history path).weaken fun out =>
    ⟨out.1.map (fun _ _ _ _ _ step => step.1),out.2⟩

theorem paired (w : InitialWorld) {v : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {i : Nat} {x : PlatformState} {P : Check} {H R : Resume.Post}
    (path : Plan w e sig P i x R) (start : H i x)
    (step : ∀ {k a d obs}, Edge e sig k a d obs → P k a d obs → H k a →
      BootPair.ModelReplay v e sig k a ∧ H (k+1) d) :
    Plan w e sig (BootPair.Paired v e sig P) i x (fun j c => R j c ∧ H j c) :=
  (BootPair.planPairedWith path start (fun edge hit => step edge hit.1)).map
    fun _ _ _ _ _ q => ⟨⟨q.1.1,q.2⟩,q.1.2⟩

end Silent
end Kernel.Proofs.Direct.RunIngress
