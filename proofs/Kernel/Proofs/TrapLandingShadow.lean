import Kernel.Proofs.NmiDispatch
import Kernel.Proofs.UserRunWrapper

namespace Kernel.Proofs.Direct.SlotModel.TrapLanding
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option pp.structureInstances false

def clearSti {σ : Type} (s : X86.State σ) : X86.State σ :=
  {s with Event_Blocked := {s.Event_Blocked with STI_BLOCKING := false}}

def normalized (b : PlatformState) : PlatformState := {b with cpu := clearSti b.cpu}

private theorem consume_sti (s : BusCpu) :
    (Event_Blocked.setSTI_BLOCKING false).run s = (.ok (),clearSti s) := rfl

private theorem bind_eq {σ α β : Type} (a : Runtime.PartialSpecM X86.Exception σ α)
    (b : α → Runtime.PartialSpecM X86.Exception σ β) {s t : σ} (h : a.run s = a.run t) :
    (a >>= b).run s = (a >>= b).run t := by
  simp only [Bind.bind,ExceptT.bind,ExceptT.run,ExceptT.mk,StateT.bind,ExceptT.bindCont] at *
  rw [h]

private theorem catch_eq {σ α : Type} (a : Runtime.PartialSpecM X86.Exception σ α)
    (b : Runtime.Error X86.Exception → Runtime.PartialSpecM X86.Exception σ α)
    {s t : σ} (h : a.run s = a.run t) :
    (tryCatch a b).run s = (tryCatch a b).run t := by
  simp only [tryCatch,tryCatchThe,MonadExceptOf.tryCatch,ExceptT.tryCatch,ExceptT.run,
    ExceptT.mk,Bind.bind,StateT.bind] at *
  rw [h]

variable [Bindings]

private theorem masked_irq (s : BusCpu) (mask : s.RFLAGS.extractLsb' 9 1 = 0)
    (active : s.Thread_Status = .THREAD_ACTIVE)
    (ev : s.Current_Event = .Interrupt_Event) :
    Handle_Asynchronous_Event.run s = (.ok false, clearSti s) := by
  let u := clearSti (Nmi.consumed s)
  have f : X86.RFLAGS.IF.run u = (.ok 0,u) := by
    have m : u.RFLAGS.extractLsb' 9 1 = 0 := mask
    rw [← m]
    rfl
  unfold Handle_Asynchronous_Event
  rw [accelerated_eq_self]
  unfold Handle_Asynchronous_Event.source
  spec_bind_with (get_run s)
  spec_bind_with (Nmi.consume s)
  spec_bind_with (get_run (Nmi.consumed s))
  spec_bind_with (consume_sti (Nmi.consumed s))
  spec_bind_with (Nmi.running (s := u) active)
  spec_bind_with (get_run u)
  spec_bind_with (get_run u)
  spec_bind_with (get_run u)
  spec_bind_with (get_run u)
  spec_bind_with (get_run u)
  spec_bind_with (get_run u)
  spec_bind_with (get_run u)
  split
  · rfl
  spec_bind_with f
  spec_bind_with (get_run u)
  spec_bind_with (get_run u)
  spec_bind_with (get_run u)
  spec_bind_with (get_run u)
  split
  · rfl
  rename_i bad
  simp [ev,HOr.hOr,OrOp.or,strictOr,HAnd.hAnd,AndOp.and,strictAnd] at bad

theorem handle_sti (s : BusCpu) (mask : s.RFLAGS.extractLsb' 9 1 = 0)
    (active : s.Thread_Status = .THREAD_ACTIVE)
    (event : s.Current_Event = .No_Event ∨ s.Current_Event = .Interrupt_Event ∨
      s.Current_Event = .NMI_Event) :
    Handle_Asynchronous_Event.run s = Handle_Asynchronous_Event.run (clearSti s) := by
  by_cases irq : s.Current_Event = .Interrupt_Event
  · exact (masked_irq s mask active irq).trans (masked_irq (clearSti s) mask active irq).symm
  unfold Handle_Asynchronous_Event
  rw [accelerated_eq_self]
  unfold Handle_Asynchronous_Event.source
  spec_bind_with (get_run s)
  spec_bind_with (Nmi.consume s)
  spec_bind_with (get_run (Nmi.consumed s))
  spec_bind_with (consume_sti (Nmi.consumed s))
  symm
  spec_bind_with (get_run (clearSti s))
  spec_bind_with (Nmi.consume (clearSti s))
  spec_bind_with (get_run (Nmi.consumed (clearSti s)))
  spec_bind_with (consume_sti (Nmi.consumed (clearSti s)))
  rw [show (clearSti s).Current_Event = s.Current_Event from rfl]
  rcases event with ev | ev | ev
  · rw [ev]; rfl
  · exact (irq ev).elim
  · rw [ev]; rfl

theorem step_sti (s : BusCpu) (mask : s.RFLAGS.extractLsb' 9 1 = 0)
    (active : s.Thread_Status = .THREAD_ACTIVE)
    (event : s.Current_Event = .No_Event ∨ s.Current_Event = .Interrupt_Event ∨
      s.Current_Event = .NMI_Event) :
    X86.Machine.step s = X86.Machine.step (clearSti s) := by
  have h : X86.Helpers.Step.run s = X86.Helpers.Step.run (clearSti s) := by
    unfold X86.Helpers.Step
    simp only [partialSpecM_get_bind_run,partialSpecM_modify_bind_run,
      partialSpecM_liftTotal_modify_bind_run,X86.Concurrent_Exception.setvalid,
      X86.Default_Error_Code.assign,x86_runtime,pure_bind]
    apply bind_eq
    apply catch_eq
    apply bind_eq
    exact congrArg some (handle_sti (resetStepFields s) mask active event)
  unfold X86.Machine.step
  rw [h]

end Kernel.Proofs.Direct.SlotModel.TrapLanding
