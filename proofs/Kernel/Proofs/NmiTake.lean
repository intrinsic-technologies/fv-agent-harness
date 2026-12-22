import Kernel.Proofs.NmiVectorRun
import Kernel.Proofs.NmiDecode

namespace Kernel.Proofs.Direct.Nmi
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Kernel.Spec.Guarantees.Definitions DescriptorRead

variable {s : BusCpu}

theorem extZero (h : s.Default_Error_Code = 0) : (Default_Error_Code.setEXT 0).run s = (.ok (),s) := by
  change (Except.ok (ε := Runtime.Error X86.Exception) (),{s with
    Default_Error_Code := Runtime.setSlice s.Default_Error_Code 0 1 0}) = _
  have r : Runtime.setSlice s.Default_Error_Code 0 1 0 = s.Default_Error_Code := by rw [h]; rfl
  rw [r]

variable [inst : Bindings]

theorem bitmap (hc : EntryCore inst s) :
    (Handle_Virtual_8086_Mode_Interrupt_Redirection_Bitmap .Non_Maskable_Interrupt 2 s.RIP).run s =
      (.ok false,s) := by
  unfold Handle_Virtual_8086_Mode_Interrupt_Redirection_Bitmap
  spec_bind_rfl
  spec_bind_with (InterruptControl.mode hc)
  rfl

theorem take (hc : EntryCore inst s) (v : VectorInput s) (err : s.Default_Error_Code = 0) :
    (Take_Interrupt .Non_Maskable_Interrupt 2 s.RIP).run s = (.ok (),vectorEnd s) := by
  unfold Take_Interrupt
  spec_bind_rfl
  spec_bind_rfl
  spec_bind_with (noVMX v.extra.vmx)
  spec_bind_with (bitmap hc)
  spec_bind_with (liftM_run_of_ok (show Bit false = .ok 0 from rfl) s)
  spec_bind_with (extZero err)
  apply specM_tryCatch_run
  spec_bind_with (get_run s)
  unfold Handle_Vectored_Event.interpreted
  spec_bind_rfl
  exact vector_run hc v s.Default_Error_Code

end Kernel.Proofs.Direct.Nmi
