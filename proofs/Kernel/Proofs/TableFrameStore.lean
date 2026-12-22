import X86Proofs.Core.Operand
import Kernel.Proofs.Write

namespace Kernel.Proofs.Direct.BootPT
open X86.Machine X86Proofs Kernel.Spec.Layout Kernel.Spec.Platform
set_option autoImplicit false

variable {m : Ram} {P : Addr → Prop} {a : Addr} {bits : Nat}

theorem store_frame_of_bytes (m : Ram) (a : Addr) (v : BitVec bits)
    (sep : ∀ i < bits / 8, ¬ P (a + BitVec.ofNat 64 i)) :
    Frame P m (memStore m a v) := by
  unfold memStore
  apply Frame.list
  intro i hi r
  exact Frame.write r _ _ (sep i (List.mem_range.mp hi))

theorem store_frame (m : Ram) (a : Addr) (v : BitVec bits) (sep : Apart P a (bits / 8)) :
    Frame P m (memStore m a v) :=
  store_frame_of_bytes m a v fun i hi => (sep.sub i 1 (by decide) hi).not_mem (by decide)

end Kernel.Proofs.Direct.BootPT
