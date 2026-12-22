import Kernel.Proofs.Direct
import Kernel.Proofs.Memory

namespace Kernel.Proofs.Direct.UcWalk

open X86 X86.Helpers X86.Machine Kernel.Spec Kernel.Spec.Platform
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

variable [inst : Bindings] {s : BusCpu} {a off : Addr} {n : Nat} {seg : Segment}

omit inst in
theorem byte_present {m : Ram} (h : (peek m a).isSome) :
    ∀ i, i < 8 / 8 → (peek m (a + BitVec.ofNat 64 i)).isSome := by
  intro i hi
  rw [show i = 0 by omega, show a + BitVec.ofNat 64 0 = a from BitVec.add_zero a]
  exact h

end Kernel.Proofs.Direct.UcWalk
