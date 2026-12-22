import Kernel.Proofs.UserFaultSoftware

namespace Kernel.Proofs.Direct.UserFault
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open DescriptorRead
open scoped X86.Machine.Hardware X86.Runtime.Syntax

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option pp.structureInstances false
set_option pp.maxSteps 300

def breakpoints (s : BusCpu) : BusCpu :=
  {s with Debug_Breakpoints_Matched :=
    if s.Event_Blocked.MOVSS_BLOCKING then 0 else s.Debug_Breakpoints_Matched}

def probe (s : BusCpu) : BusCpu :=
  {breakpoints s with Committed_To_Task_Switch := false}

def refused (s : BusCpu) (v : Int) : BusCpu :=
  if v < 32 then afterLinear (probe s) else probe s

variable {s : BusCpu} {e : Vectored_Event_Type} {v : Int}

private theorem clear (s : BusCpu) (k : Walk.Action Unit) :
    (if s.Event_Blocked.MOVSS_BLOCKING then
      (modify ({· with Debug_Breakpoints_Matched := 0}) >>= fun _ => k)
     else k).run s = k.run (breakpoints s) := by
  unfold breakpoints
  split <;> rfl

theorem match_software (he : Software e) :
    ((e == .Software_Interrupt_INTn) || (e == .Software_Exception_INT3_Or_INTO)) = true := by
  rcases he with rfl | rfl <;> rfl

theorem probe_tables (h : Tables s) : Tables (probe s) :=
  ⟨h.gdtr,h.idtr,h.tr,h.ldtr,h.installed⟩

variable [inst : Bindings]

theorem breakpoints_machine (hc : Walk.Machine inst s) :
    Walk.Machine inst (breakpoints s) :=
  ⟨⟨hc.cr0,hc.pat,hc.deft,hc.fixed,hc.base,hc.mask⟩,
    hc.env,hc.cr4,hc.nxe,hc.lme,hc.lma,hc.cr3⟩

theorem probe_machine (hc : Walk.Machine inst s) :
    Walk.Machine inst (probe s) :=
  ⟨⟨hc.cr0,hc.pat,hc.deft,hc.fixed,hc.base,hc.mask⟩,
    hc.env,hc.cr4,hc.nxe,hc.lme,hc.lma,hc.cr3⟩

def Restricted (s : BusCpu) (e : Vectored_Event_Type) (v : Int) : Prop :=
  ∃ g, (Load_Interrupt_Or_Trap_Gate_Descriptor e v (BitVec.ofInt 16 v)).run s =
      (.ok g,afterLinear s) ∧
    Get_Segment_Type g = .ok .System_Interrupt_Gate ∧
    (Segment_Descriptor.DPL.partial g.descriptor : Walk.Action (BitVec 2)).run
      (afterLinear s) = (.ok 0,afterLinear s)

theorem reject_vector (hc : Walk.Machine inst s) (h : Tables s) (ring : s.CPL = 3)
    (vm : s.VMX_Operation_Mode = .Outside_VMX_Operation)
    (active : s.Thread_Status = .THREAD_ACTIVE) (he : Software e)
    (hv : 0 ≤ v ∧ v ≤ 255) (low : v < 32 → Restricted (probe s) e v)
    (code : BitVec 32) (ip : Addr) :
    (Handle_Vectored_Event e v code ip).run s =
      (.error (.raised (.Exception_Info (protection v))),refused s v) := by
  have hp := probe_machine hc
  have ha : Walk.Machine inst (afterLinear (probe s)) := hp.transfer rfl
  unfold Handle_Vectored_Event
  spec_bind_with (check_vector s hv)
  spec_bind_with (Nmi.noVMX vm)
  spec_bind_with (fred hc)
  spec_bind_with (Nmi.runActive active)
  rw [match_software he]
  spec_bind_with (get_run s)
  refine Eq.trans (clear s _) ?_
  spec_bind_with (software_flags (breakpoints s) he hv)
  spec_bind_with (software_error (breakpoints_machine hc) he hv)
  spec_bind_with (show (modify ({· with Committed_To_Task_Switch := false}) :
    Walk.Action Unit).run (breakpoints s) = (.ok (),probe s) from rfl)
  spec_bind_with (liftM_run_of_ok (selector hv) (probe s))
  unfold refused
  by_cases lt : v < 32
  · rw [ite_eq_left lt]
    obtain ⟨g,read,ty,dpl⟩ := low lt
    spec_bind_with read
    spec_bind_with (liftM_run_of_ok ty (afterLinear (probe s)))
    spec_bind_with (mode ha)
    spec_bind_with (user_control ha ring)
    spec_bind_rfl
    spec_bind_with dpl
    spec_bind_with (user_control ha ring)
    spec_bind_with (liftM_run_of_ok (error_code he hv) (afterLinear (probe s)))
    rfl
  · rw [ite_eq_right lt]
    exact specM_bind_run_error _ _ (above_limit hp (probe_tables h) he (v := v) (by omega))

theorem reject (hc : Walk.Machine inst s) (h : Tables s) (ring : s.CPL = 3)
    (vm : s.VMX_Operation_Mode = .Outside_VMX_Operation)
    (active : s.Thread_Status = .THREAD_ACTIVE) (he : Software e)
    (hv : 0 ≤ v ∧ v ≤ 255) (low : v < 32 → Restricted (probe (extZero s)) e v)
    (ip : Addr) :
    (Take_Interrupt e v ip).run s =
      (.error (.raised (.Exception_Info (protection v))),refused (extZero s) v) := by
  have hz : Walk.Machine inst (extZero s) :=
    ⟨⟨hc.cr0,hc.pat,hc.deft,hc.fixed,hc.base,hc.mask⟩,
      hc.env,hc.cr4,hc.nxe,hc.lme,hc.lma,hc.cr3⟩
  have ht : Tables (extZero s) := ⟨h.gdtr,h.idtr,h.tr,h.ldtr,h.installed⟩
  apply take_software hc vm he hv ip
  unfold Handle_Vectored_Event.interpreted
  spec_bind_with (check_vector (extZero s) hv)
  exact reject_vector hz ht ring vm active he hv low _ _

end Kernel.Proofs.Direct.UserFault
