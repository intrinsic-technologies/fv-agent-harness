import Kernel.Proofs.NanoTimeSysUser
import Kernel.Proofs.NanoTimeSysActual
import Kernel.Proofs.UserCopyRunBulk

namespace Kernel.Proofs.Direct.NanoTime.Sys
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {s ret tick : Addr} {x y z : View} {u : Fin 16}

theorem CopyInput.bulk (src : CopyInput s ret x tick z) (stack : Stack s) :
    UserCopy.Bulk.Caller true (s-72) 0x206e46 z := by
  refine ⟨src.pc,?_,stack.bulk,?_,by decide⟩
  · rw [BitVec.sub_add_cancel,src.sp]
  · rw [BitVec.sub_add_cancel,src.fetch]

theorem Stack.minus72 (h : Stack s) : (s-72).toNat = s.toNat - 72 :=
  BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 72 ≤ _; have := h.lo; omega))

theorem Stack.minus88 (h : Stack s) : (s-88).toNat = s.toNat - 88 :=
  BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 88 ≤ _; have := h.lo; omega))

end Kernel.Proofs.Direct.NanoTime.Sys
