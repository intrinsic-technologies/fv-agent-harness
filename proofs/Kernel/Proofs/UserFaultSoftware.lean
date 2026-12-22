import Kernel.Proofs.UserFaultControl
import Kernel.Proofs.NmiVector

namespace Kernel.Proofs.Direct.UserFault
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open DescriptorRead
open scoped X86.Machine.Hardware X86.Runtime.Syntax

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
set_option pp.structureInstances false

def Software (e : Vectored_Event_Type) : Prop :=
  e = .Software_Interrupt_INTn ∨ e = .Software_Exception_INT3_Or_INTO

def idtCode (v : Int) : Selector_Error_Code :=
  let index := Selector_Error_Code.setIndex 0 (BitVec.ofInt 13 v)
  Selector_Error_Code.setIDT (Selector_Error_Code.setTI index 0) 1

def protection (v : Int) : Exception_Info :=
  {vector := GP_Exception,linear_address := 0,error_code := idtCode v}

def extZero (s : BusCpu) : BusCpu :=
  {s with Default_Error_Code := Runtime.setSlice s.Default_Error_Code 0 1 0}

variable {s t : BusCpu} {e : Vectored_Event_Type} {v : Int}

theorem check_range (hv : 0 ≤ v ∧ v ≤ 255) : Runtime.inRange v 0 255 = true := by
  simp only [Runtime.inRange,Bool.and_eq_true,decide_eq_true_eq]
  omega

theorem check_vector (s : BusCpu) (hv : 0 ≤ v ∧ v ≤ 255) :
    (Runtime.assert (Runtime.inRange v 0 255) : Walk.Action Unit).run s = (.ok (),s) := by
  rw [assert_of_true (check_range hv)]
  rfl

theorem selector (hv : 0 ≤ v ∧ v ≤ 255) :
    Std.Bits.Unsigned_Saturate v 16 = .ok (BitVec.ofInt 16 v) := by
  rw [stdUnsignedSaturate_eq_ok _ (by decide),
    ite_eq_right (show ¬ (2 : Int)^(16 : Int).toNat ≤ v by change ¬ 65536 ≤ v; omega),ite_eq_right (by omega)]
  rfl

theorem error_code (he : Software e) (hv : 0 ≤ v ∧ v ≤ 255) :
    Get_IDT_Error_Code e v = .ok (idtCode v) := by
  have sat : Std.Bits.Unsigned_Saturate v 13 = .ok (BitVec.ofInt 13 v) := by
    rw [stdUnsignedSaturate_eq_ok _ (by decide),
      ite_eq_right (show ¬ (2 : Int)^(13 : Int).toNat ≤ v by change ¬ 8192 ≤ v; omega),ite_eq_right (by omega)]
    rfl
  unfold Get_IDT_Error_Code
  simp only [assert_of_true (check_range hv),pure_bind,sat]
  rcases he with rfl | rfl <;> rfl

theorem software_flags (s : BusCpu) (he : Software e) (hv : 0 ≤ v ∧ v ≤ 255) :
    (Flags_To_Save_On_Exception e v).run s = (.ok s.RFLAGS,s) := by
  unfold Flags_To_Save_On_Exception
  spec_bind_with (check_vector s hv)
  rcases he with rfl | rfl <;> rfl

private theorem catch_error (a : Walk.Action Unit)
    (handler : Runtime.Error X86.Exception → Walk.Action Unit)
    {err : Runtime.Error X86.Exception} (h : a.run s = (.error err,t)) :
    (tryCatch a handler).run s = (handler err).run t := by
  simp only [tryCatch,tryCatchThe,MonadExceptOf.tryCatch,ExceptT.tryCatch,
    ExceptT.run,ExceptT.mk,Bind.bind,StateT.bind] at *
  rw [h]

theorem extZero_run (s : BusCpu) : (Default_Error_Code.setEXT 0).run s = (.ok (),extZero s) := rfl

variable [inst : Bindings]

theorem software_error (hc : Walk.Machine inst s) (he : Software e) (hv : 0 ≤ v ∧ v ≤ 255) :
    (Should_Push_Error_Code e v).run s = (.ok false,s) := by
  unfold Should_Push_Error_Code
  spec_bind_with (check_vector s hv)
  spec_bind_with (mode hc)
  rcases he with rfl | rfl <;> rfl

theorem above_limit (hc : Walk.Machine inst s) (h : Tables s) (he : Software e)
    (hv : 32 ≤ v ∧ v ≤ 255) :
    (Load_Interrupt_Or_Trap_Gate_Descriptor e v (BitVec.ofInt 16 v)).run s =
      (.error (.raised (.Exception_Info (protection v))),s) := by
  have valid : 0 ≤ v ∧ v ≤ 255 := by omega
  have index : Runtime.Unsigned (BitVec.ofInt 16 v) = v := by
    simp only [unsigned_eq,BitVec.toNat_ofInt]
    omega
  have limit : decide (Runtime.Unsigned (BitVec.ofInt 16 v) * 16 + 16 - 1 >
      Runtime.Unsigned s.IDTR.limit) = true := by
    rw [index,h.idtr]
    change decide (v * 16 + 16 - 1 > (511 : Int)) = true
    exact decide_eq_true (by omega)
  let off := Runtime.Unsigned (BitVec.ofInt 16 v) * 16
  unfold Load_Interrupt_Or_Trap_Gate_Descriptor
  spec_bind_with (check_vector s valid)
  spec_bind_with (mode hc)
  spec_bind_with (show (pure 16 : Walk.Action Int).run s = (.ok 16,s) from rfl)
  spec_bind_with (get_run s)
  spec_bind_with (liftM_run_of_ok (stdAddInt_eq_ok (n := 64) s.IDTR.base off (by decide)) s)
  spec_bind_with (zeroExtend_full_run s (s.IDTR.base + BitVec.ofInt (64 : Int).toNat off))
  spec_bind_with (get_run s)
  rw [limit]
  spec_bind_with (liftM_run_of_ok (error_code he valid) s)
  rfl

theorem no_bitmap (hc : Walk.Machine inst s) (hv : 0 ≤ v ∧ v ≤ 255)
    (e : Vectored_Event_Type) (ip : Addr) :
    (Handle_Virtual_8086_Mode_Interrupt_Redirection_Bitmap e v ip).run s = (.ok false,s) := by
  unfold Handle_Virtual_8086_Mode_Interrupt_Redirection_Bitmap
  spec_bind_with (check_vector s hv)
  spec_bind_with (mode hc)
  rfl

variable [Handle_Vectored_Event.Semantics Uart.Bus]

theorem take_software (hc : Walk.Machine inst s)
    (vm : s.VMX_Operation_Mode = .Outside_VMX_Operation)
    (he : Software e) (hv : 0 ≤ v ∧ v ≤ 255) (ip : Addr)
    (failed : (Handle_Vectored_Event.interpreted e v (extZero s).Default_Error_Code ip).run
      (extZero s) = (.error (.raised (.Exception_Info (protection v))),t)) :
    (Take_Interrupt e v ip).run s = (.error (.raised (.Exception_Info (protection v))),t) := by
  have valid : (Runtime.assert (e != Vectored_Event_Type.Hardware_Exception) :
      Walk.Action Unit).run s = (.ok (),s) := by rcases he with rfl | rfl <;> rfl
  have bit : Bit (e == Vectored_Event_Type.External_Interrupt) = .ok 0 := by
    rcases he with rfl | rfl <;> rfl
  unfold Take_Interrupt
  spec_bind_with (check_vector s hv)
  spec_bind_with valid
  spec_bind_with (Nmi.noVMX vm)
  spec_bind_with (no_bitmap hc hv e ip)
  spec_bind_with (liftM_run_of_ok bit s)
  spec_bind_with (extZero_run s)
  rw [catch_error _ _ (s := extZero s) (t := t)
    (err := .raised (.Exception_Info (protection v))) ?body]
  · rcases he with rfl | rfl <;> rfl
  case body =>
    spec_bind_with (get_run (extZero s))
    exact failed

theorem take_int1 (hc : Walk.Machine inst s) (vm : s.VMX_Operation_Mode = .Outside_VMX_Operation)
    (ip : Addr)
    (delivered : (Handle_Vectored_Event.interpreted .Privileged_Software_Exception_INT1 1
      (extZero s).Default_Error_Code ip).run (extZero s) = (.ok (),t)) :
    (Take_Interrupt .Privileged_Software_Exception_INT1 1 ip).run s = (.ok (),t) := by
  unfold Take_Interrupt
  spec_bind_rfl
  spec_bind_rfl
  spec_bind_with (Nmi.noVMX vm)
  spec_bind_with (no_bitmap hc (v := 1) (by decide) _ ip)
  spec_bind_with (liftM_run_of_ok (show Bit false = .ok 0 from rfl) s)
  spec_bind_with (extZero_run s)
  apply specM_tryCatch_run
  spec_bind_with (get_run (extZero s))
  exact delivered

end Kernel.Proofs.Direct.UserFault
