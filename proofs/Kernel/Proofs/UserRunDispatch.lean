import Kernel.Proofs.UserRunWrapper
import Kernel.Proofs.NmiDispatch
import Kernel.Proofs.ResumeEvents

namespace Kernel.Proofs.Direct.UserRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

structure Dispatch (s : BusCpu) : Prop where
  event : s.Current_Event = .No_Event ∨ s.Current_Event = .Interrupt_Event ∨
    s.Current_Event = .NMI_Event
  sti : s.Event_Blocked.STI_BLOCKING = false
  masked : s.RFLAGS.extractLsb' 9 1 = 0
  active : s.Thread_Status = .THREAD_ACTIVE
  aet : s.AET_EVENT_CTRL.ENABLE = 0
  cr4 : Prelude.CR4.VirtualInterruptsDisabled s.CR4

structure TakeNmi (s : BusCpu) : Prop where
  event : s.Current_Event = .NMI_Event
  free : s.Event_Blocked.NMI_BLOCKED = false
  mov : s.Event_Blocked.MOVSS_BLOCKING = false
  single : s.Debug_Single_Step_Trap_Detected = false
  task : s.Debug_Task_Switch_Trap_Detected = false
  breakpt : s.Debug_Breakpoint_Trap_Detected = false
  busLock : s.Debug_Bus_Lock_Trap_Detected = false

variable {s : BusCpu}

theorem Dispatch.reset (d : Dispatch s) : Dispatch (resetStepFields s) :=
  ⟨d.event,d.sti,d.masked,d.active,d.aet,d.cr4⟩

theorem TakeNmi.arrival {sig : SignalSchedule} {k : Nat} {b : PlatformState}
    {e : PlatformEnv} (take : TakeNmi (input e (raiseSignal (sig k) b)))
    (prior : Resume.Pending b → ∃ j < k, sig j = some .nmi) :
    ∃ j ≤ k, sig j = some .nmi := by
  rcases (Resume.pending_raised (sig k) b).mp take.event with now | ⟨_,old⟩
  · exact ⟨k,Nat.le_refl _,now⟩
  · obtain ⟨j,lt,arr⟩ := prior old
    exact ⟨j,Nat.le_of_lt lt,arr⟩

variable [Bindings]

private theorem handle_deferred (d : Dispatch s) (delay : ¬ TakeNmi s) :
    Handle_Asynchronous_Event.run s = (.ok false,s) := by
  rcases d.event with none | pending
  · exact handleAsynchronousEvent_run s none d.sti
  let u := Nmi.consumed s
  have active : u.Thread_Status = .THREAD_ACTIVE := d.active
  have mask : X86.RFLAGS.IF.run u = (.ok 0,u) := by
    have m : u.RFLAGS.extractLsb' 9 1 = 0 := d.masked
    rw [← m]
    rfl
  unfold Handle_Asynchronous_Event
  rw [accelerated_eq_self]
  unfold Handle_Asynchronous_Event.source
  spec_bind_with (get_run s)
  spec_bind_with (Nmi.consume s)
  spec_bind_with (get_run u)
  spec_bind_with (Nmi.reset_sti (s := u) d.sti)
  spec_bind_with (Nmi.running active)
  spec_bind_with (get_run u)
  spec_bind_with (Nmi.see_enable (s := u) d.aet)
  spec_bind_with (get_run u)
  spec_bind_with (get_run u)
  spec_bind_with (get_run u)
  spec_bind_with (get_run u)
  spec_bind_with (get_run u)
  split
  · rfl
  rename_i priority
  spec_bind_with mask
  spec_bind_with (get_run u)
  spec_bind_with (get_run u)
  spec_bind_with (get_run u)
  spec_bind_with (get_run u)
  split
  · rfl
  rename_i unblocked
  exfalso
  rcases pending with irq | nmi
  · simp [irq,HOr.hOr,OrOp.or,strictOr,HAnd.hAnd,AndOp.and,strictAnd] at unblocked
  · simp [nmi,HOr.hOr,OrOp.or,strictOr,HAnd.hAnd,AndOp.and,strictAnd] at unblocked
    have mov : u.Event_Blocked.MOVSS_BLOCKING = false := unblocked.2
    simp [nmi,mov,HOr.hOr,OrOp.or,strictOr,HAnd.hAnd,AndOp.and,strictAnd] at priority
    exact delay ⟨nmi,unblocked.1,mov,priority.1.1.1,priority.1.1.2,priority.1.2,priority.2⟩

theorem Dispatch.deferred (d : Dispatch s) (delay : ¬ TakeNmi s) : Deferred s := by
  refine ⟨handle_deferred d.reset ?_,d.active,d.cr4⟩
  exact fun h => delay ⟨h.event,h.free,h.mov,h.single,h.task,h.breakpt,h.busLock⟩

theorem Dispatch.replay (d : Dispatch s) (delay : ¬ TakeNmi s)
    (bus : Uart.Bus) (es : List (String × String)) :
    Deferred {s with external := bus, traceEventsRev := es} := by
  apply Dispatch.deferred (s := {s with external := bus, traceEventsRev := es}) ⟨d.event,d.sti,d.masked,d.active,d.aet,d.cr4⟩
  exact fun h => delay ⟨h.event,h.free,h.mov,h.single,h.task,h.breakpt,h.busLock⟩

end Kernel.Proofs.Direct.UserRun
