import Kernel.Proofs.BusMemory
import X86Proofs.Step.Wrapper
import X86Proofs.Step.StackModel

namespace Kernel.Proofs.Direct
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

instance [inst : Bindings] : StackModel Uart.Bus where
  modelReady_stack h := h.stack
  dataReady_cet h := by
    change Core inst _ at h
    rw [h.machine.cr4]
    exact ⟨rfl⟩
  translateStack h l n count pos le shadow implicitMode cpl low acc := by
    change Core inst _ at h
    apply DataModel.translate h l .Memory_Write n count pos le shadow implicitMode _ low acc
    rw [cpl,h.rpl,h.priv]; rfl

namespace IRQ
variable {σ : Type}

def Allowed (s : X86.State σ) : Prop :=
  s.Debug_Single_Step_Trap_Detected = false ∧ s.Debug_Task_Switch_Trap_Detected = false ∧
  s.Debug_Breakpoint_Trap_Detected = false ∧ s.Debug_Bus_Lock_Trap_Detected = false ∧
  (s.Current_Event = .No_Event ∨
  (s.Current_Event = .Interrupt_Event ∧ s.RFLAGS.extractLsb' 9 1 = 0) ∨
  (s.Current_Event = .NMI_Event ∧ s.Event_Blocked.NMI_BLOCKED = true))

structure Quiet (s : X86.State σ) : Prop where
  event : Allowed s
  active : s.Thread_Status = .THREAD_ACTIVE
  sti : s.Event_Blocked.STI_BLOCKING = false
  movss : s.Event_Blocked.MOVSS_BLOCKING = false
  singleStep : s.Debug_Single_Step_Trap_Detected = false
  taskSwitch : s.Debug_Task_Switch_Trap_Detected = false
  breakpoint : s.Debug_Breakpoint_Trap_Detected = false
  busLock : s.Debug_Bus_Lock_Trap_Detected = false
  tf : Prelude.RFLAGS.TrapFlagClear s.RFLAGS
  rf : Prelude.RFLAGS.ResumeFlagClear s.RFLAGS
  repeatClear : s.Repeat_String_Operation = false
  msr : s.«MSRLIST::In_Process» = false

structure ArmedCore (s : X86.State σ) : Prop where
  cs : FlatCode64 s.CS
  lma : s.IA32_EFER.LMA = 1
  cr4 : Prelude.CR4.VirtualInterruptsDisabled s.CR4
  debug : Prelude.DR7.BreakpointsDisabled s.DR7
  aet : s.AET_EVENT_CTRL.ENABLE = 0
  event : Allowed s
  active : s.Thread_Status = .THREAD_ACTIVE
  sti : s.Event_Blocked.STI_BLOCKING = false
  movss : s.Event_Blocked.MOVSS_BLOCKING = false
  singleStep : s.Debug_Single_Step_Trap_Detected = false
  taskSwitch : s.Debug_Task_Switch_Trap_Detected = false
  breakpoint : s.Debug_Breakpoint_Trap_Detected = false
  busLock : s.Debug_Bus_Lock_Trap_Detected = false
  tf : Prelude.RFLAGS.TrapFlagClear s.RFLAGS
  rf : Prelude.RFLAGS.ResumeFlagClear s.RFLAGS

structure Armed [PhysicalMemory σ] [Bindings] [Translate_Linear_To_Physical.Semantics σ]
    [Handle_Vectored_Event.Semantics σ] [MemoryModel σ] (s : X86.State σ) : Prop where
  cpu : CpuReady s
  ready : Quiet s
  features : DecoderFeatures s
  model : MemoryModel.ModelReady s

theorem ArmedCore.resetStepFields {s : X86.State σ} (h : ArmedCore s) :
    ArmedCore (resetStepFields s) :=
  ⟨h.cs,h.lma,h.cr4,h.debug,h.aet,h.event,h.active,h.sti,h.movss,h.singleStep,
    h.taskSwitch,h.breakpoint,h.busLock,h.tf,h.rf⟩

theorem handle [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    (s : X86.State σ) (he : Allowed s) (hb : s.Event_Blocked.STI_BLOCKING = false) :
    Handle_Asynchronous_Event.run s = (.ok false,s) := by
  obtain ⟨h₁,h₂,h₃,h₄,he⟩ := he
  rcases he with he | ⟨he,hi⟩ | ⟨he,hi⟩
  · exact handleAsynchronousEvent_run s he hb
  all_goals
    unfold Handle_Asynchronous_Event
    rw [accelerated_eq_self]
    simp only [Handle_Asynchronous_Event.source, X86.RFLAGS.IF, X86.Event_Blocked.setSTI_BLOCKING]
    simp [get, getThe, liftM, bind, ExceptT.bind, ExceptT.run, ExceptT.mk, StateT.bind,
      ExceptT.bindCont, MonadStateOf.get, monadLift, MonadLift.monadLift, pure, ExceptT.pure,
      StateT.pure, StateT.get, ExceptT.lift, Functor.map, StateT.map, Bind.bind, modify, modifyGet,
      MonadStateOf.modifyGet, StateT.modifyGet, he, hi, h₁, h₂, h₃, h₄, x86_runtime, HOr.hOr, OrOp.or, strictOr,
      HAnd.hAnd, AndOp.and, strictAnd]
    rw [← he, ← hb]
    apply Prod.ext
    · rfl
    try rw [← hi]
    change {s with
      Debug_Single_Step_Trap_Detected := s.Event_Blocked.STI_BLOCKING
      Debug_Task_Switch_Trap_Detected := s.Event_Blocked.STI_BLOCKING
      Debug_Breakpoint_Trap_Detected := s.Event_Blocked.STI_BLOCKING
      Debug_Bus_Lock_Trap_Detected := s.Event_Blocked.STI_BLOCKING} = s
    have f : ∀ (a b c d : Bool), a = s.Debug_Single_Step_Trap_Detected →
        b = s.Debug_Task_Switch_Trap_Detected → c = s.Debug_Breakpoint_Trap_Detected →
        d = s.Debug_Bus_Lock_Trap_Detected →
        {s with
          Debug_Single_Step_Trap_Detected := a
          Debug_Task_Switch_Trap_Detected := b
          Debug_Breakpoint_Trap_Detected := c
          Debug_Bus_Lock_Trap_Detected := d} = s := by
      intro a b c d ha hb' hc hd
      rw [ha,hb',hc,hd]
    exact f _ _ _ _ (hb.trans h₁.symm) (hb.trans h₂.symm) (hb.trans h₃.symm) (hb.trans h₄.symm)

end IRQ
end Kernel.Proofs.Direct
