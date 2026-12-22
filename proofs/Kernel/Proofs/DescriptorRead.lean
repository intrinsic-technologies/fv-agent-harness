import Kernel.Proofs.DescriptorReadGdt
import Kernel.Proofs.DescriptorReadTask
import Kernel.Proofs.InterruptFrameRead

namespace Kernel.Proofs.Direct.DescriptorRead
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement
open scoped X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {s : BusCpu}

theorem Tables.after_reads (h : Tables s) (n : Nat) :
    Tables (InterruptFrame.afterReads s n) := by
  induction n with
  | zero => exact h
  | succ _ ih => exact ih.after_load

variable [inst : Bindings]

end Kernel.Proofs.Direct.DescriptorRead
