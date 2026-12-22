import Kernel.Proofs.UserFaultVector

namespace Kernel.Proofs.Direct.UserFault
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Machine.Hardware X86.Runtime.Syntax

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1100000
set_option pp.structureInstances false
set_option pp.maxSteps 280

variable {s : BusCpu} {lam : Bool} {i : Fin 16}

theorem index_debug {v : Int} (hv : Hardware v) : ((index v hv).val == 1) = (v == 1) := by
  have := index_val hv
  rw [Bool.eq_iff_iff,beq_iff_eq,beq_iff_eq]
  omega

theorem extZero_end (s : BusCpu) (v : Fin 32) (d : Payload) :
    vectorEnd (extZero s) v d = vectorEnd s v d := rfl

variable [inst : Bindings]

theorem Ready.ext (h : Ready inst i s) : Ready inst i (extZero s) :=
  h.transfer ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,fun _ a => a,fun a => a⟩ (Frame.refl _)
    h.access.flat h.user h.active h.stack h.descriptor h.cs h.code h.data

theorem Ready.prepare (h : Ready inst i s) (lam : Bool) (info : Exception_Info) :
    Ready inst i (prepared s lam info.vector info.linear_address) :=
  h.transfer ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,fun _ a => a,fun a => a⟩ (Frame.refl _)
    h.access.flat h.user h.active h.stack h.descriptor h.cs h.code h.data

theorem disarm_mode (hc : Walk.Machine inst s) (ev : Vectored_Event_Type) :
    Current_Mode.run (disarm s ev) = (.ok .IA32e_Mode,disarm s ev) :=
  currentMode_run _ (Walk.supported hc.cr0).toProtectedModePaging hc.lma

theorem int1 (h : Ready inst i s) (ip : Addr) :
    (Take_Interrupt .Privileged_Software_Exception_INT1 1 ip).run s =
      (.ok (),int1Exit s ip) := by
  apply take_int1 h.access.machine h.vm ip
  unfold Handle_Vectored_Event.interpreted
  spec_bind_with (check_vector (extZero s) (v := 1) (by decide))
  let ev := Vectored_Event_Type.Privileged_Software_Exception_INT1
  let d := disarm (extZero s) ev
  have hp : (Should_Push_Error_Code ev 1).run d = (.ok false,d) := by
    unfold Should_Push_Error_Code
    spec_bind_with (check_vector d (v := 1) (by decide))
    spec_bind_with (disarm_mode h.ext.access.machine ev)
    rfl
  have r := vector_user h.ext (ev := ev) (.inr rfl) 1 (by decide)
    (extZero s).Default_Error_Code ip s.RFLAGS false rfl hp
  rw [extZero_end] at r
  exact r

theorem deliver (h : Ready inst i s) (con : s.Concurrent_Exception.valid = false)
    (info : Exception_Info) (hv : Hardware info.vector)
    (cause : info.vector = 1 → s.Execution_Debug_Cause ≠ .Debug_No_Exception)
    (feat : Prelude.ReportsCPUFeature inst.processor s CPUID_LAM_Encoding lam) :
    (Handle_Exception info.vector info.linear_address info.error_code).run s =
      some (.ok (),faultExit s lam info hv) := by
  refine handle h.access.machine h.access.flat con h.access.debug feat hv.valid ?_
  let a := prepared s lam info.vector info.linear_address
  let d := disarm a .Hardware_Exception
  have ha : Ready inst i a := h.prepare lam info
  have range := hv.range
  have val := index_val hv
  have hf : (Flags_To_Save_On_Exception .Hardware_Exception (index info.vector hv).val).run d =
      (.ok (savedFlags s info.vector),d) := by
    rw [val]
    exact flag_save (s := d) hv cause
  have hp : (Should_Push_Error_Code .Hardware_Exception (index info.vector hv).val).run d =
      (.ok (withError info.vector),d) := by
    rw [val]
    exact push_error hv (disarm_mode ha.access.machine .Hardware_Exception)
  have r := vector_user ha (ev := .Hardware_Exception) (.inl rfl) (index info.vector hv)
    (by omega) info.error_code s.RIP (savedFlags s info.vector) (withError info.vector) hf hp
  rw [val,index_debug hv] at r
  unfold Handle_Vectored_Event.interpreted
  spec_bind_with (check_vector a (v := info.vector) (by omega))
  exact r

end Kernel.Proofs.Direct.UserFault
