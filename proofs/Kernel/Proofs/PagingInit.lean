import Kernel.Proofs.PagingPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Paging
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1100000

open Kernel.Spec.Guarantees.Definitions Kernel.Spec.PageTable
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {b c : PlatformState} {i j k n : Nat}

def Exit (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) :=
  2223037 ≤ j ∧ Rng.Checked w e sig b j ∧ ColdPhase.At w e sig b j (traceWith e sig b j) ∧
    Returned e sig b j (traceWith e sig b j)

theorem exitOfDone (h : ColdPhase.Exit w e sig b (72+cost) (Done e sig b) j) :
    Exit w e sig b j := ⟨h.1,h.2.1,h.2.2.1,Done.returned h.2.2.2⟩

end Kernel.Proofs.Direct.Paging
