import Kernel.Proofs.FamilyVectorIOFreshRead
import Kernel.Proofs.FamilyVectorIOFreshWrite
import Kernel.Proofs.ProcessPipeCall

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessPipeVector
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.ProcessView
open SlotModel.VectorIO
open ProcessPipeCall (selected)
open RunGuardCold.Fresh (EndAt)
set_option autoImplicit false
set_option maxRecDepth 8192

structure FreshIssue (s : TraceStates) (k j : Nat) (i : Slot) (dir : Bool)
    (a : PlatformState) : Prop where
  first : FirstUser s k
  topology : Transport.initialTopology link s k
  order : k ≤ j
  call : Call pin s i j
  number : nr s j = scalar dir + 2
  balanced : FsRun.Balanced (s j).cpu.external
  fd : (view a).regs[6] = (s j).cpu.GPR[7]
  descriptor : ∀ q, selected a.cpu.external i (s j).cpu.GPR[7] q dir →
    selected (s j).cpu.external i (s j).cpu.GPR[7] q dir
  same : ProcessRun.field a i 692 = pid s j i

def FreshStep (s : TraceStates) (k j : Nat) (i : Slot) (dir : Bool) : Check :=
  fun t y z _ => s t = y → s (t+1) = z → j < t → Away s i j (t+1) →
    ∀ p wr xs, Commit s k t p wr xs → wr = dir ∧ Issuer pin s k t p wr xs i j

end Kernel.Proofs.Direct.ProcessPipeVector
