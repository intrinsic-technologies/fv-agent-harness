import Kernel.Proofs.ColdTrace
import Kernel.Spec.Guarantees.BootConsoleStep

namespace Kernel.Proofs.Direct
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
open Kernel.Spec.Guarantees.Definitions
variable {w v : InitialWorld} {e : PlatformEnv} {b₀ b c x y : PlatformState}
variable {sig : SignalSchedule} {k n : Nat} {o : StepObs}

theorem ColdPath.console (h : ColdPath w e sig b n) (hk : k < n) (d : Destination)
    (cover : Prop) :
    BootConsoleStep d w e (traceWith e sig b) (obsWith e sig b) k cover := by
  have none (j) (hj : j ≤ k) : (obsWith e sig b j).uartWrites = [] := by
    rw [(h.atStep (Nat.lt_of_le_of_lt hj hk)).quiet]
  have pre : prefixEvents (fun j => (obsWith e sig b j).uartWrites) k = [] := by
    unfold prefixEvents
    apply List.flatMap_eq_nil_iff.mpr
    exact fun j hj => none j (Nat.le_of_lt (List.mem_range.mp hj))
  refine ⟨fun _ f => (f (none _ (Nat.le_refl _))).elim,fun f => (f pre).elim,
    fun _ _ f => (f (none _ (Nat.le_refl _))).elim,?_⟩
  intro _ u hu
  rw [none _ (Nat.le_refl _)] at hu
  contradiction
end Kernel.Proofs.Direct
