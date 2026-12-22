import Kernel.Spec.PinnedKernel
import Kernel.Spec.Guarantees.ThreeGuarantees

namespace Kernel.Spec.Guarantees

open Kernel.Spec.Elf Kernel.Spec.PinnedKernel Kernel.Spec.Statement
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false

/-- File offset of the 24-byte filter in the second PT_LOAD segment. -/
def filterOffset : Nat := 0xd3c0

/-- Skips the six-byte MAC placeholder and the two bytes of structure padding. -/
def configurable (i : Nat) : Prop :=
  (filterOffset ≤ i ∧ i < filterOffset + 6) ∨
  (filterOffset + 12 ≤ i ∧ i < filterOffset + 22)

instance (i : Nat) : Decidable (configurable i) := by unfold configurable; infer_instance

def configuredBytes (d : Destination) : ByteArray :=
  ⟨Array.ofFn fun i : Fin pinnedKernelBytes.size =>
    if configurable i.val then baByte d.bytes (i.val - filterOffset)
    else pinnedKernelBytes[i.val]⟩

def configured (d : Destination) : KernelArtifact :=
  { pinnedKernel with kernelBytes := configuredBytes d, netCfg := d.filter }

def ConfiguredGuarantees (d : Destination) : Prop :=
  EgressGuarantee (configured d) d KernelLinkMap.pinned.adoptedMacAddr ∧
  ConfinementGuarantee (configured d) d ∧
  IngressGuarantee (configured d)

end Kernel.Spec.Guarantees
