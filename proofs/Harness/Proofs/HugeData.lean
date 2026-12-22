import Harness.Proofs.HybridRows
import Harness.Proofs.HugeMath

set_option autoImplicit false
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.Low.VmClock
open X86 X86.Helpers X86.UserProcess X86Proofs X86Proofs.VM
open X86.Machine Kernel.Spec.Layout Kernel.Spec.PageTable Kernel.Spec.Platform
open X86.Machine.Bindings.PhysicalAccess

abbrev HugeData := Transfer.BulkRow

def hugeBit (m : Ram) (s : Fin 16) (v : BitVec 64) : BitVec 64 :=
  ((memLoad m (hugePde s (hugeIndex v)) 32) &&& 1).setWidth 64

def hugeAbsent (m : Ram) (s : Fin 16) (i : Nat) :=
  memLoad m (hugePde s i) 8 &&& 1 = 0

instance (m : Ram) (s : Fin 16) (i : Nat) : Decidable (hugeAbsent m s i) := by
  unfold hugeAbsent
  infer_instance

theorem hugeTableLow (s : Fin 16) :
    (c6iMetalLayout.slotPml4 s + 0x23000) >>> 32 = 0 := by
  revert s
  decide +kernel

theorem hugePdeIndex (s : Fin 16) (i : Nat) :
    c6iMetalLayout.slotPml4 s + 0x23000 + (BitVec.ofNat 64 i <<< 3) + 0 = hugePde s i := by
  change c6iMetalLayout.slotPml4 s + 0x23000#64 + (BitVec.ofNat 64 i <<< 3) + 0#64 = _
  rw [BitVec.add_zero, BitVec.shiftLeft_eq_mul_twoPow,
    show BitVec.twoPow 64 3 = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_mul, Nat.mul_comm i]
  rfl

end JobChannel.HTTPS.Agent.Low.VmClock
