import Kernel.Proofs.UserCopyCallerCost
import Kernel.Proofs.UserCopyOtherSites
import Kernel.Proofs.UserCopyReplay

namespace Kernel.Proofs.Direct.CopyGuard.Net
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World Kernel.Proofs.Checked.Execution
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel
set_option autoImplicit false
set_option maxRecDepth 8192

def test : Caller.Test := fun e sig k a => a.cpu.RIP ≠ lm.blockedRetryPc ∧ CopyGuard.Site e sig k a 0

abbrev Cost := Caller.PlanCost test
abbrev Cost.here := @Caller.PlanCost.here test
abbrev Cost.bind := @Caller.PlanCost.bind test
abbrev Cost.map := @Caller.PlanCost.map test
abbrev Cost.weaken := @Caller.PlanCost.weaken test
abbrev Cost.recount := @Caller.PlanCost.recount test
abbrev Cost.history := @Caller.PlanCost.history test
abbrev Cost.mapState := @Caller.PlanCost.mapState test
abbrev bindVariable := @Caller.bindVariable test

section
variable {e : PlatformEnv} {sig : SignalSchedule} {P Q : Check}
  {i n : Nat} {b b₀ : PlatformState} {H R : Resume.Post}

theorem Cost.onTrace (path : Cost e sig P n i b R)
    (atI : traceWith e sig b₀ i = b) (cov : CoveredPrefix e sig b₀ i) (init : H i b)
    (step : ∀ {k a d o}, Edge e sig k a d o → P k a d o →
      traceWith e sig b₀ k = a → CoveredPrefix e sig b₀ k → H k a →
      Q k a d o ∧ H (k+1) d) :
    Cost e sig Q n i b (fun j c => R j c ∧ traceWith e sig b₀ j = c ∧
      CoveredPrefix e sig b₀ j ∧ H j c) := by
  refine Resume.PlanCost.onTrace path atI cov init ?_
  intro k a d o edge tick eq covered cur
  obtain ⟨out,last⟩ := step edge tick.1 eq covered cur
  exact ⟨⟨out,tick.2⟩,last⟩

theorem away (path : Resume.PlanCost e sig P n i b R)
    (skip : ∀ {k a c o}, P k a c o → Away a.cpu.RIP) : Cost e sig P n i b R :=
  path.map fun _ _ _ _ _ s => ⟨s,(skip s).2.1,(skip s).site⟩

end

variable [Kernel.Proofs.NetworkConfig]
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Nat}
variable {b : PlatformState} {n : Nat} {x : View} {S : View → Prop} {D : Addr → Prop}

theorem followOther (inp : ∀ p, D p → Inputs p) (handler : KernelHandler w e sig)
    (h : Ready w e b) (seg : KernelState b) (proof : OtherCert D n x S) (mt : Matches x (view b)) :
    Cost e sig (Registry.PC.Avoid.OtherStep D w e sig) n i b
      (fun _ c => Ready w e c ∧ KernelState c ∧ SlotModel.Kept b c ∧ DataKept b c ∧
        c.cpu.MXCSR = b.cpu.MXCSR ∧ ∃ y, S y ∧ Matches y (view c)) :=
  (CopyGuard.followOther inp handler h seg proof mt).map fun _ _ _ _ _ tick =>
    tick.withSite (i := 0)

end Kernel.Proofs.Direct.CopyGuard.Net
