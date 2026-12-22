import Kernel.Proofs.UserFaultSwitch
import Kernel.Proofs.UserFaultGate

namespace Kernel.Proofs.Direct.UserFault
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open DescriptorRead
open scoped X86.Machine.Hardware X86.Runtime.Syntax

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option pp.structureInstances false
set_option pp.maxSteps 280

def disarm (s : BusCpu) (ev : Vectored_Event_Type) : BusCpu :=
  {s with
    Debug_Breakpoint_Trap_Detected :=
      if ev == .Hardware_Exception then false else s.Debug_Breakpoint_Trap_Detected
    Debug_Breakpoints_Matched :=
      if ev == .Hardware_Exception then 0 else s.Debug_Breakpoints_Matched}

def gateStart (s : BusCpu) (ev : Vectored_Event_Type) : BusCpu :=
  {disarm s ev with Committed_To_Task_Switch := false}

variable {s t : BusCpu} {ev : Vectored_Event_Type}

theorem Synchronous.bypass (e : Synchronous ev) :
    ((ev == .Software_Interrupt_INTn) || (ev == .Software_Exception_INT3_Or_INTO)) = false := by
  rcases e with rfl | rfl <;> rfl

private theorem disarm_step (s : BusCpu) (ev : Vectored_Event_Type) (k : Walk.Action Unit) :
    (if ev == .Hardware_Exception then
      (modify ({· with Debug_Breakpoint_Trap_Detected := false}) >>= fun _ =>
       modify ({· with Debug_Breakpoints_Matched := 0}) >>= fun _ => k)
     else k).run s = k.run (disarm s ev) := by
  unfold disarm
  split <;> rfl

theorem gate_selector (v : Fin 32) :
    Std.Bits.Unsigned_Saturate v.val 16 = .ok (RunNmi.selector v) := by
  rw [selector (v := v.val) (by omega),BitVec.ofInt_natCast]
  rfl

theorem gate_ist (s : BusCpu) (v : Fin 32) (ne : v.val ≠ 2) :
    (Segment_Descriptor.IST.partial (RunNmi.gate v).descriptor : Walk.Action (BitVec 3)).run s =
      (.ok (if v.val == 1 then 1 else 0),s) := by
  rw [RunNmi.gateIst]
  unfold RunNmi.ist
  simp only [beq_iff_eq,ne,↓reduceIte]
  split <;> rfl

variable [inst : Bindings]

theorem gate_access (h : RunNmi.Access inst s) (ev : Vectored_Event_Type) :
    RunNmi.Access inst (gateStart s ev) := by
  have hc := h.machine
  exact ⟨⟨⟨hc.cr0,hc.pat,hc.deft,hc.fixed,hc.base,hc.mask⟩,
    hc.env,hc.cr4,hc.nxe,hc.lme,hc.lma,hc.cr3⟩,h.flat,h.cpl,h.debug,h.boot,h.root⟩

theorem vector (hc : RunNmi.Access inst s) (h : Tables s) (more : Installed s.external.ram)
    (active : s.Thread_Status = .THREAD_ACTIVE) (vm : s.VMX_Operation_Mode = .Outside_VMX_Operation)
    (cs : DescriptorRead.loaded s.CS 8 0x00af9b000000ffff = kcs)
    (e : Synchronous ev) (v : Fin 32) (code : BitVec 32) (ip flags : Addr) (push : Bool)
    (hf : (Flags_To_Save_On_Exception ev v.val).run (disarm s ev) = (.ok flags,disarm s ev))
    (hp : (Should_Push_Error_Code ev v.val).run (disarm s ev) = (.ok push,disarm s ev))
    (rest : (switchStack ev (RunNmi.gate v) flags ip push code (Kernel.Spec.PinnedKernel.pinnedKernel.idtEntries v)).run
      (afterGates (gateStart s ev)) = (.ok (),t)) :
    (Handle_Vectored_Event ev v.val code ip).run s = (.ok (),t) := by
  let a := gateStart s ev
  let b := afterLinear a
  let c := afterGates a
  have ha : RunNmi.Access inst a := gate_access hc ev
  have ta : Tables a := ⟨h.gdtr,h.idtr,h.tr,h.ldtr,h.installed⟩
  have hb := RunNmi.access_afterLinear ha
  have lo := RunNmi.gateLow ha ta v ev (more.gates v).1
  have target := RunNmi.gateTarget hb ta.afterLinear v ev (more.gates v).2 cs
  rw [← afterGates_eq] at target
  unfold Handle_Vectored_Event
  spec_bind_with (RunNmi.vectorCheck s v)
  spec_bind_with (Nmi.noVMX vm)
  spec_bind_with (fred hc.machine)
  spec_bind_with (Nmi.runActive active)
  rw [e.bypass]
  refine Eq.trans (disarm_step s ev _) ?_
  spec_bind_with hf
  spec_bind_with hp
  spec_bind_with (show (modify ({· with Committed_To_Task_Switch := false}) :
    Walk.Action Unit).run (disarm s ev) = (.ok (),a) from rfl)
  spec_bind_with (liftM_run_of_ok (gate_selector v) a)
  spec_bind_with lo
  spec_bind_with (liftM_run_of_ok (RunNmi.gateType v) b)
  spec_bind_with (RunNmi.mode hb)
  spec_bind_with (RunNmi.control hb)
  spec_bind_rfl
  spec_bind_with (RunNmi.gatePresent b v)
  spec_bind_with target
  spec_bind_with (show (Segment_Descriptor.P.partial kcs.descriptor : Walk.Action (BitVec 1)).run c =
      (.ok 1,c) from rfl)
  spec_bind_with (show (Segment_Descriptor.A.partial kcs.descriptor : Walk.Action (BitVec 1)).run c =
      (.ok 1,c) from rfl)
  unfold switchStack at rest
  rw [e.bypass] at rest
  exact rest

theorem vector_user {i : Fin 16} (h : Ready inst i s) (e : Synchronous ev) (v : Fin 32)
    (ne : v.val ≠ 2) (code : BitVec 32) (ip flags : Addr) (push : Bool)
    (hf : (Flags_To_Save_On_Exception ev v.val).run (disarm s ev) = (.ok flags,disarm s ev))
    (hp : (Should_Push_Error_Code ev v.val).run (disarm s ev) = (.ok push,disarm s ev)) :
    (Handle_Vectored_Event ev v.val code ip).run s =
      (.ok (),vectorEnd s v (image s (v.val == 1) flags ip push code)) := by
  have cs := load_kernel_code s.CS h.cs h.code h.data
  apply vector h.access h.tables h.more h.active h.vm cs e v code ip flags push hf hp
  have ht : Tables (gateStart s ev) :=
    ⟨h.tables.gdtr,h.tables.idtr,h.tables.tr,h.tables.ldtr,h.tables.installed⟩
  have r := switch_user (gate_access h.access ev) ht h.back h.more rfl h.user h.stack h.descriptor
    e (RunNmi.gate v) (v.val == 1) (gate_ist _ v ne)
    (fun h => RunNmi.gateSize h v) flags ip push code v
  rw [show image (gateStart s ev) (v.val == 1) flags ip push code =
    image s (v.val == 1) flags ip push code from rfl] at r
  exact r

end Kernel.Proofs.Direct.UserFault
