import Kernel.Spec.Guarantees.Configured

/-! The universal theorem also covers configurations outside this policy. -/
namespace Kernel.Spec.Guarantees
open Kernel.Spec.Elf Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false

def Permitted (d : Destination) : Prop :=
  d.router.isValidUnicast = true ∧ d.peerPort ≠ 0

instance (d : Destination) : Decidable (Permitted d) := by unfold Permitted; infer_instance

def destinationAt (b : ByteArray) (off : Nat) : Destination :=
  ⟨⟨baByte b off, baByte b (off+1), baByte b (off+2), baByte b (off+3),
    baByte b (off+4), baByte b (off+5)⟩,
   (baU32LE b (off+12)).toUInt32, (baU32LE b (off+16)).toUInt32,
   (baU16LE b (off+20)).toUInt16⟩

def acceptsImage (b : ByteArray) : Bool :=
  let d := destinationAt b filterOffset
  decide (Permitted d) && b == configuredBytes d

end Kernel.Spec.Guarantees
