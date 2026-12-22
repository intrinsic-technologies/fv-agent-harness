import Kernel.Proofs.RandomRunCopy
import Kernel.Proofs.UserCopyRunSetup

namespace Kernel.Proofs.Direct.RandomRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {x y z : View} {i : Fin 16}

theorem AtCopy.bulk (h : AtCopy x y) : UserCopy.Bulk.Caller true 0x123fe50 0x206cf1 y :=
  ⟨h.pc,h.sp,by direct_bounds,h.target,by decide⟩

theorem AtCopy.buffer (h : AtCopy x y) :
    Inside Inputs y.regs[2] (capped x.regs[2]) ∧
    Separate 0x123fe40 96 y.regs[2] (capped x.regs[2]) := by
  have hn := capped_bound x.regs[2]
  rw [h.src]
  constructor
  · refine ⟨?_,by decide,?_⟩
    · change 0x629980 + capped x.regs[2] ≤ 2^30
      omega
    · intro p lo up
      change 0x629980 ≤ p.toNat at lo
      change p.toNat < 0x629980 + capped x.regs[2] at up
      exact .inl (.inl ⟨by omega,by omega⟩)
  · unfold Separate
    simp
    omega

end Kernel.Proofs.Direct.RandomRun
