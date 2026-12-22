import Kernel.Proofs.PrepNmiVectorRun
import Kernel.Proofs.PrepNmiDecode

namespace Kernel.Proofs.Direct.PrepNmi
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware Kernel.Proofs.Direct.PrepRam
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Kernel.Spec.Guarantees.Definitions
open DescriptorRead (kss)

variable {s : Cpu} {early : Bool}

theorem extZero (h : s.Default_Error_Code = 0) : (Default_Error_Code.setEXT 0).run s = (.ok (),s) := by
  change (Except.ok (ε := Runtime.Error X86.Exception) (),{s with
    Default_Error_Code := Runtime.setSlice s.Default_Error_Code 0 1 0}) = _
  have r : Runtime.setSlice s.Default_Error_Code 0 1 0 = s.Default_Error_Code := by rw [h]; rfl
  rw [r]

section Take
variable [inst : Bindings]

theorem bitmap (hc : PrepRam.Core inst s) :
    (Handle_Virtual_8086_Mode_Interrupt_Redirection_Bitmap .Non_Maskable_Interrupt 2 s.RIP).run s =
      (.ok false,s) := by
  unfold Handle_Virtual_8086_Mode_Interrupt_Redirection_Bitmap
  spec_bind_rfl
  spec_bind_with (mode hc)
  rfl

theorem take (hc : PrepRam.Core inst s) (v : VectorInput early s) (err : s.Default_Error_Code = 0) :
    (Take_Interrupt .Non_Maskable_Interrupt 2 s.RIP).run s = (.ok (),vectorEnd early s) := by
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

end Take

structure Accept (early : Bool) (s : Cpu) : Prop where
  vec : VectorInput early s
  err : s.Default_Error_Code = 0
  event : s.Current_Event = .NMI_Event
  sti : s.Event_Blocked.STI_BLOCKING = false
  mov : s.Event_Blocked.MOVSS_BLOCKING = false
  free : s.Event_Blocked.NMI_BLOCKED = false
  enable : s.AET_EVENT_CTRL.ENABLE = 0
  breakpt : s.Debug_Breakpoint_Trap_Detected = false
  busLock : s.Debug_Bus_Lock_Trap_Detected = false

def consumed (s : Cpu) : Cpu := {s with Current_Event := .No_Event}
def monitorOff (s : Cpu) : Cpu :=
  {s with
    «Monitor::Is_Armed» := false
    «Monitor::Address» := 0
    «Monitor::Is_User_Monitor» := false}
def cleared (s : Cpu) : Cpu :=
  {monitorOff (consumed s) with Event_Blocked := {s.Event_Blocked with NMI_BLOCKED := true}}

theorem consume (s : Cpu) :
    (modify ({· with Current_Event := .No_Event}) : Action Unit).run s =
      (.ok (),consumed s) := rfl

theorem reset_sti (sti : s.Event_Blocked.STI_BLOCKING = false) :
    (Event_Blocked.setSTI_BLOCKING false).run s = (.ok (),s) := by
  change (Except.ok (ε := Runtime.Error X86.Exception) (),{s with
    Event_Blocked := {s.Event_Blocked with STI_BLOCKING := false}}) = _
  rw [← sti]

theorem block (s : Cpu) :
    (Event_Blocked.setNMI_BLOCKED true).run (monitorOff (consumed s)) =
      (.ok (),cleared s) := rfl

theorem thread (a : s.Thread_Status = .THREAD_ACTIVE) :
    (modify ({· with Thread_Status := .THREAD_ACTIVE}) : Action Unit).run s =
      (.ok (),s) := by
  change (Except.ok (ε := Runtime.Error X86.Exception) (),{s with Thread_Status := .THREAD_ACTIVE}) = _
  rw [← a]

theorem running (a : s.Thread_Status = .THREAD_ACTIVE) :
    (do let subject := (← get).Thread_Status
        pure ((subject == Thread_Status_Type.THREAD_ACTIVE) ||
          (subject == Thread_Status_Type.THREAD_HALTED)) : Action Bool).run s = (.ok true,s) := by
  spec_bind_with (runActive a)
  rfl

theorem clearMonitor (a : s.Thread_Status = .THREAD_ACTIVE) :
    Monitor.Clear_FSM.run s = (.ok (),monitorOff s) := by
  unfold Monitor.Clear_FSM
  spec_bind_rfl
  spec_bind_rfl
  spec_bind_rfl
  spec_bind_rfl
  spec_bind_with (runActive (s := monitorOff s) a)
  rfl

theorem see_mov (h : s.Event_Blocked.MOVSS_BLOCKING = false) :
    (get : Action Cpu).run s =
      (.ok {s with Event_Blocked := {s.Event_Blocked with MOVSS_BLOCKING := false}},s) := by
  rw [← h]; rfl

theorem see_blocked (h : s.Event_Blocked.NMI_BLOCKED = false) :
    (get : Action Cpu).run s =
      (.ok {s with Event_Blocked := {s.Event_Blocked with NMI_BLOCKED := false}},s) := by
  rw [← h]; rfl

theorem see_enable (h : s.AET_EVENT_CTRL.ENABLE = 0) :
    (get : Action Cpu).run s =
      (.ok {s with AET_EVENT_CTRL := {s.AET_EVENT_CTRL with ENABLE := 0}},s) := by
  rw [← h]; rfl

theorem see_single (h : s.Debug_Single_Step_Trap_Detected = false) :
    (get : Action Cpu).run s =
      (.ok {s with Debug_Single_Step_Trap_Detected := false},s) := by
  rw [← h]; rfl

theorem see_task (h : s.Debug_Task_Switch_Trap_Detected = false) :
    (get : Action Cpu).run s =
      (.ok {s with Debug_Task_Switch_Trap_Detected := false},s) := by
  rw [← h]; rfl

theorem see_breakpt (h : s.Debug_Breakpoint_Trap_Detected = false) :
    (get : Action Cpu).run s =
      (.ok {s with Debug_Breakpoint_Trap_Detected := false},s) := by
  rw [← h]; rfl

theorem see_busLock (h : s.Debug_Bus_Lock_Trap_Detected = false) :
    (get : Action Cpu).run s =
      (.ok {s with Debug_Bus_Lock_Trap_Detected := false},s) := by
  rw [← h]; rfl

theorem see_event (h : s.Current_Event = .NMI_Event) :
    (get : Action Cpu).run s =
      (.ok {s with Current_Event := .NMI_Event},s) := by
  rw [← h]; rfl

theorem Accept.input (a : Accept early s) : VectorInput early (cleared s) :=
  let v := a.vec
  let h := v.extra
  ⟨⟨⟨h.tables.gdtr,h.tables.idtr,h.tables.tr,h.tables.ldtr,h.tables.installed⟩,
    h.backed,h.ss,h.vmx,h.nt,h.vm,h.rsp⟩,v.fl.of_eq rfl,v.active,v.single,v.task,v.commit⟩

variable [inst : Bindings]

theorem core_clear (hc : PrepRam.Core inst s) : PrepRam.Core inst (cleared s) :=
  let m := hc.machine
  ⟨⟨⟨m.cr0,m.pat,m.deft,m.fixed,m.base,m.mask⟩,m.env,m.cr4,m.nxe,m.lme,m.lma,m.cr3⟩,
    hc.cs,hc.priv,hc.debug,hc.seg,hc.stack,hc.root,hc.tables⟩

theorem accept_nmi (hc : PrepRam.Core inst s) (a : Accept early s) :
    Handle_Asynchronous_Event.run s = (.ok true,vectorEnd early (cleared s)) := by
  let u := consumed s
  have active : u.Thread_Status = .THREAD_ACTIVE := a.vec.active
  have mov : u.Event_Blocked.MOVSS_BLOCKING = false := a.mov
  unfold Handle_Asynchronous_Event
  rw [accelerated_eq_self]
  unfold Handle_Asynchronous_Event.source
  spec_bind_with (see_event a.event)
  spec_bind_with (consume s)
  spec_bind_with (get_run u)
  spec_bind_with (reset_sti (s := u) a.sti)
  spec_bind_with (running active)
  spec_bind_with (see_mov mov)
  spec_bind_with (see_enable (s := u) a.enable)
  spec_bind_with (get_run u)
  spec_bind_with (see_single (s := u) a.vec.single)
  spec_bind_with (see_task (s := u) a.vec.task)
  spec_bind_with (see_breakpt (s := u) a.breakpt)
  spec_bind_with (see_busLock (s := u) a.busLock)
  spec_bind_rfl
  spec_bind_with (see_mov mov)
  spec_bind_with (runActive active)
  spec_bind_with (see_blocked (s := u) a.free)
  spec_bind_with (see_mov mov)
  spec_bind_with (noVMX (s := u) a.vec.extra.vmx)
  spec_bind_with (clearMonitor active)
  spec_bind_with (block s)
  spec_bind_with (get_run (cleared s))
  spec_bind_with (take (core_clear hc) a.input a.err)
  spec_bind_with (thread (s := vectorEnd early (cleared s)) active)
  rfl

omit inst in
theorem enter_eq (early : Bool) (s : Cpu) :
    enter early s = finishInterrupt (vectorEnd early (cleared (resetStepFields s))) := by
  rw [vectorEnd_eq]
  rfl

theorem enter_step (hc : PrepRam.Core inst s) (a : Accept early (resetStepFields s)) :
    X86.Machine.step s = some (.next (enter early s)) := by
  rw [enter_eq]
  have pre : PrepRam.Core inst (resetStepFields s) := hc.transfer_eq rfl rfl
  exact delivery s _ (accept_nmi pre a)

end Kernel.Proofs.Direct.PrepNmi
