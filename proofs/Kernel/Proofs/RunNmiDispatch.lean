import Kernel.Proofs.RunNmiVector

namespace Kernel.Proofs.Direct.RunNmi
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions DescriptorRead
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000

variable {s : BusCpu}

structure Accept (s : BusCpu) : Prop where
  vec : VectorInput s
  err : s.Default_Error_Code = 0
  event : s.Current_Event = .NMI_Event
  mov : s.Event_Blocked.MOVSS_BLOCKING = false
  free : s.Event_Blocked.NMI_BLOCKED = false
  enable : s.AET_EVENT_CTRL.ENABLE = 0
  breakpt : s.Debug_Breakpoint_Trap_Detected = false
  busLock : s.Debug_Bus_Lock_Trap_Detected = false

def clearSti (s : BusCpu) : BusCpu :=
  {s with Event_Blocked := {s.Event_Blocked with STI_BLOCKING := false}}

theorem reset_sti (s : BusCpu) :
    (Event_Blocked.setSTI_BLOCKING false).run (Nmi.consumed s) =
      (.ok (),Nmi.consumed (clearSti s)) := rfl

theorem Accept.input (a : Accept s) : VectorInput (Nmi.cleared (clearSti s)) :=
  let v := a.vec
  let h := v.tables
  ⟨⟨h.gdtr,h.idtr,h.tr,h.ldtr,h.installed⟩,v.backed,v.cs,v.stack,v.ss,v.vmx,
    v.active,v.single,v.task,v.commit⟩

theorem enter_eq (s : BusCpu) :
    enter s = Nmi.finishInterrupt (vectorEnd (Nmi.cleared (clearSti (resetStepFields s)))) := by
  unfold enter vectorEnd
  rw [Nmi.vectorEnd_eq]
  rfl

variable [inst : Bindings]

theorem bitmap (hc : Access inst s) :
    (Handle_Virtual_8086_Mode_Interrupt_Redirection_Bitmap .Non_Maskable_Interrupt 2 s.RIP).run s =
      (.ok false,s) := by
  unfold Handle_Virtual_8086_Mode_Interrupt_Redirection_Bitmap
  spec_bind_rfl
  spec_bind_with (mode hc)
  rfl

theorem take (hc : Access inst s) (v : VectorInput s) (err : s.Default_Error_Code = 0) :
    (Take_Interrupt .Non_Maskable_Interrupt 2 s.RIP).run s = (.ok (),vectorEnd s) := by
  unfold Take_Interrupt
  spec_bind_rfl
  spec_bind_rfl
  spec_bind_with (Nmi.noVMX v.vmx)
  spec_bind_with (bitmap hc)
  spec_bind_with (liftM_run_of_ok (show Bit false = .ok 0 from rfl) s)
  spec_bind_with (Nmi.extZero err)
  apply specM_tryCatch_run
  spec_bind_with (get_run s)
  unfold Handle_Vectored_Event.interpreted
  spec_bind_rfl
  exact vector_run hc v s.Default_Error_Code

theorem access_clear (hc : Access inst s) : Access inst (Nmi.cleared (clearSti s)) :=
  let m := hc.machine
  ⟨⟨⟨m.cr0,m.pat,m.deft,m.fixed,m.base,m.mask⟩,m.env,m.cr4,m.nxe,m.lme,m.lma,m.cr3⟩,
    hc.flat,hc.cpl,hc.debug,hc.boot,hc.root⟩

theorem accept_nmi (hc : Access inst s) (a : Accept s) :
    Handle_Asynchronous_Event.run s = (.ok true,vectorEnd (Nmi.cleared (clearSti s))) := by
  let u := Nmi.consumed (clearSti s)
  have active : u.Thread_Status = .THREAD_ACTIVE := a.vec.active
  have mov : u.Event_Blocked.MOVSS_BLOCKING = false := a.mov
  unfold Handle_Asynchronous_Event
  rw [accelerated_eq_self]
  unfold Handle_Asynchronous_Event.source
  spec_bind_with (Nmi.see_event a.event)
  spec_bind_with (Nmi.consume s)
  spec_bind_with (get_run (Nmi.consumed s))
  spec_bind_with (reset_sti s)
  spec_bind_with (Nmi.running active)
  spec_bind_with (Nmi.see_mov mov)
  spec_bind_with (Nmi.see_enable (s := u) a.enable)
  spec_bind_with (get_run u)
  spec_bind_with (Nmi.see_single (s := u) a.vec.single)
  spec_bind_with (Nmi.see_task (s := u) a.vec.task)
  spec_bind_with (Nmi.see_breakpt (s := u) a.breakpt)
  spec_bind_with (Nmi.see_busLock (s := u) a.busLock)
  spec_bind_rfl
  spec_bind_with (Nmi.see_mov mov)
  spec_bind_with (Nmi.runActive active)
  spec_bind_with (Nmi.see_blocked (s := u) a.free)
  spec_bind_with (Nmi.see_mov mov)
  spec_bind_with (Nmi.noVMX (s := u) a.vec.vmx)
  spec_bind_with (Nmi.clearMonitor active)
  spec_bind_with (Nmi.block (clearSti s))
  spec_bind_with (get_run (Nmi.cleared (clearSti s)))
  spec_bind_with (take (access_clear hc) a.input a.err)
  spec_bind_with (Nmi.thread (s := vectorEnd (Nmi.cleared (clearSti s))) active)
  rfl

theorem enter_step (hc : Access inst s) (a : Accept (resetStepFields s)) :
    X86.Machine.step s = some (.next (enter s)) := by
  rw [enter_eq]
  have pre : Access inst (resetStepFields s) := hc.same rfl rfl
  exact Nmi.delivery s _ (accept_nmi pre a)

end Kernel.Proofs.Direct.RunNmi
