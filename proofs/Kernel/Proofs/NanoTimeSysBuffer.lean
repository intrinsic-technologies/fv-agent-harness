import Kernel.Proofs.NanoTimeSysCopy
import Kernel.Proofs.HighCert

namespace Kernel.Proofs.Direct.NanoTime.Sys
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1100000

variable {s tick ret : Addr} {x y z : View} {i : Fin 16}

theorem AtCopy.readable (h : AtCopy s x tick y) (stack : Stack s) :
    HighCert.Read y.ram (s+16) (s+16) 16 := by
  have inside : Inside Workspace (s+16) 16 := stack.area.sub 16 16 (by decide)
  refine ⟨.inr ⟨rfl,inside.mono fun _ hp => .inl (.inl hp)⟩,?_⟩
  obtain ⟨a,b⟩ := h.source stack
  intro j hj
  by_cases lt : j < 8
  · unfold bump
    rw [a j lt]
    rfl
  · have off : s+16+bump j = s+24+bump (j-8) := by
      change s+bump 16+bump j = s+bump 24+bump (j-8)
      rw [BitVec.add_assoc,BitVec.add_assoc,bump_add,bump_add,
        show 16 + j = 24 + (j-8) by omega]
    rw [off]
    unfold bump
    rw [b (j-8) (by omega)]
    rfl

theorem Stack.separate (h : Stack s) : Separate (s-88) 96 (s+16) 16 := by
  have lo := h.lo
  have hi := h.hi
  have minus : (s-88).toNat = s.toNat - 88 :=
    BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 88 ≤ _; omega))
  have plus : (s+16).toNat = s.toNat + 16 := addr_sum s 16 (by omega)
  unfold Separate
  omega

theorem AtCopy.finish (h : AtCopy s x tick y) (stack : Stack s)
    (low : ret.toNat < 2^30) (fetch : memLoad x.ram (s+64) 64 = ret)
    (pc : z.pc = 0x206e46) (sp : z.regs[4] = s+8)
    (r12 : z.regs[12] = y.regs[12]) (r13 : z.regs[13] = y.regs[13])
    (frame : Frame (Window (s.toNat+32) 40) y.ram z.ram) :
    Cert 6 z (Returned s ret x z) :=
  restore stack low pc sp (r12.trans h.r12) (r13.trans h.r13)
    ((h.words stack fetch).frame stack frame)

end Kernel.Proofs.Direct.NanoTime.Sys
