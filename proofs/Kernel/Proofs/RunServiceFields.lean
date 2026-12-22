import Kernel.Proofs.ServiceOpen

namespace Kernel.Proofs.Direct.RunService
open X86.Machine Kernel.Spec Kernel.Proofs.Checked.Ena
open scoped Service
openEnaInternals
set_option autoImplicit false

variable {cfg : Ena.Config} {m : Ram}

theorem byte_nic (s : Kernel.Proofs.Checked.Ena.Step cfg m) (a : Nat) (v : UInt8) (c : DmaCause) :
    (putByte s a v c).nic = s.nic := by
  dsimp only [putByte]
  split <;> rfl

theorem field_nic (s : Kernel.Proofs.Checked.Ena.Step cfg m) (a len v : Nat) (c : DmaCause) :
    (putField s a len v c).nic = s.nic := by
  unfold putField
  apply List.foldlRecOn (motive := fun t : Kernel.Proofs.Checked.Ena.Step cfg m => t.nic = s.nic) _ _ rfl
  intro t ih j _
  exact (byte_nic t _ _ _).trans ih

theorem bytes_nic (s : Kernel.Proofs.Checked.Ena.Step cfg m) (a : Nat) (b : ByteArray) (c : DmaCause) :
    (putBytes s a b c).nic = s.nic := by
  unfold putBytes
  apply List.foldlRecOn (motive := fun t : Kernel.Proofs.Checked.Ena.Step cfg m => t.nic = s.nic) _ _ rfl
  intro t ih j _
  exact (byte_nic t _ _ _).trans ih

end Kernel.Proofs.Direct.RunService
