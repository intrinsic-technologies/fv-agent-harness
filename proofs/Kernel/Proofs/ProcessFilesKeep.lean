import Kernel.Proofs.ByteFrame

namespace Kernel.Proofs.Direct.ProcessFiles
set_option autoImplicit false

def FileKeep (p : Addr) : Prop :=
  Window 0x222ae0 0x206800 p ∨
  (∃ o : Fin 128, Window (0x211d60 + 24 * o.val) 12 p) ∨
  Window (0x20d210 + 912 + 776) 128 p

theorem FileKeep.bounds {p : Addr} (h : FileKeep p) :
    0x20d1f0 ≤ p.toNat ∧ p.toNat < 0x62a9f0 := by
  rcases h with ino | ⟨o,file⟩ | fd
  · unfold Window at ino
    omega
  · unfold Window at file
    omega
  · unfold Window at fd
    omega

end Kernel.Proofs.Direct.ProcessFiles
