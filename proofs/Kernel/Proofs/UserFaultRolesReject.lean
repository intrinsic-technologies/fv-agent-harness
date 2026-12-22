import Kernel.Proofs.UserFaultRolesCut

namespace Kernel.Proofs.Direct.SlotModel.FaultDispatch.RolesCut
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct.ProcessRun (Roles RoleStep RoleBytes)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 200000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {P Q₁ Q₂ : Check}
  {s : TraceStates} {j : Nat} {a c : PlatformState} {o : StepObs} {U : Addr → Prop}

theorem framed_cut {Q : Check} {k l : Nat} {b x y : PlatformState}
    (path : Span e sig Q k x l y)
    (state : traceWith e sig b k = x) (cov : CoveredPrefix e sig b k)
    (tick : ∀ {q a c o}, Q q a c o →
      Frame RoleBytes a.cpu.external c.cpu.external ∧ Registry.PC.skip a) :
    ∀ q, k ≤ q → q < l → RoleTick (traceWith e sig b) q ∧
      Shrinks (traceWith e sig b q) (traceWith e sig b (q+1)) :=
  fun q lo hi =>
    have h := tick ((path.traced state cov).2.2 q lo hi)
    ⟨fun _ => ⟨RoleStep.frame h.1,h.2⟩,Shrinks.frame h.1⟩

end Kernel.Proofs.Direct.SlotModel.FaultDispatch.RolesCut
