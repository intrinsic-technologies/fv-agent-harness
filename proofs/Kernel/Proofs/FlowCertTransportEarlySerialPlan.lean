import Kernel.Proofs.FlowCertTransportEarlySample
import Kernel.Proofs.ConsoleRunReportPC

namespace Kernel.Proofs.Direct.NetRun.Early.Serial
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry
open Kernel.Proofs.Direct.Console
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 500000

def PlanCost (e : PlatformEnv) (sig : SignalSchedule) (P : Check)
    (n i : Nat) (b : PlatformState) (R : Resume.Post) :=
  Resume.PlanCost e sig (Kept P) n i b (Console.Framed.ends b R)

def Plan (e : PlatformEnv) (sig : SignalSchedule) (P : Check)
    (i : Nat) (b : PlatformState) (R : Resume.Post) :=
  Resume.Plan e sig (Kept P) i b (Console.Framed.ends b R)

variable {e : PlatformEnv} {sig : SignalSchedule} {P Q : Check}
  {i n : Nat} {b : PlatformState} {R S : Resume.Post}

theorem Plan.here (r : R i b) : Plan e sig P i b R :=
  Resume.Plan.here ⟨r,rfl⟩

theorem Plan.bind (h : Plan e sig P i b R) (f : ∀ {j c}, R j c → Plan e sig P j c S) :
    Plan e sig P i b S := by
  unfold Plan at *
  exact h.bind fun x => (f x.1).weaken fun y => ⟨y.1,y.2.trans x.2⟩

theorem Plan.weaken (h : Plan e sig P i b R) (f : ∀ {j c}, R j c → S j c) :
    Plan e sig P i b S :=
  h.bind fun r => .here (f r)

theorem Plan.map (h : Plan e sig P i b R)
    (f : ∀ k x y o, Edge e sig k x y o → P k x y o → Q k x y o) :
    Plan e sig Q i b R :=
  Resume.Plan.map h fun k x y o edge p => p.relabel (f k x y o edge p.logged.1)

theorem PlanCost.bind {e : PlatformEnv} {sig : SignalSchedule} {P : Check}
    {n m i : Nat} {b : PlatformState} {R S : Resume.Post}
    (h : PlanCost e sig P n i b R) (f : ∀ {j c}, R j c → PlanCost e sig P m j c S) :
    PlanCost e sig P (n+m) i b S := by
  unfold PlanCost at *
  exact h.bind fun x => (f x.1).weaken fun y => ⟨y.1,y.2.trans x.2⟩

theorem PlanCost.weaken (h : PlanCost e sig P n i b R) (f : ∀ {j c}, R j c → S j c) :
    PlanCost e sig P n i b S :=
  Resume.PlanCost.weaken h fun r => ⟨f r.1,r.2⟩

theorem PlanCost.plan (h : PlanCost e sig P n i b R) : Plan e sig P i b R :=
  Resume.PlanCost.plan h

theorem PlanCost.map (h : PlanCost e sig P n i b R)
    (f : ∀ k x y o, Edge e sig k x y o → P k x y o → Q k x y o) :
    PlanCost e sig Q n i b R :=
  Resume.PlanCost.map h fun k x y o edge p => p.relabel (f k x y o edge p.logged.1)

end Kernel.Proofs.Direct.NetRun.Early.Serial
