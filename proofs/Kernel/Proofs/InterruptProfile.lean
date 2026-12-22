import Kernel.Proofs.World
import Kernel.Spec.Guarantees.AwsInterruptProfile

namespace Kernel.Proofs.Direct
open X86.Machine Kernel.Spec.Layout Kernel.Spec.Elf Kernel.Spec.PacketFilter
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Platform Kernel.Spec.Execution
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions Kernel.Spec.PinnedKernel
set_option autoImplicit false
set_option maxRecDepth 8192
variable {w : InitialWorld}

theorem profile_ok : awsInterruptProfile.WellFormed c6iMetalLayout := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro p h
  change 0x1208000 ≤ p.toNat ∧ p.toNat < 0x1208000 + 4096 at h
  change ¬ ((0x123ffd0 ≤ p.toNat ∧ p.toNat < 0x123ffd0+48) ∨
            (0x121ffd0 ≤ p.toNat ∧ p.toNat < 0x121ffd0+48))
  omega
end Kernel.Proofs.Direct
