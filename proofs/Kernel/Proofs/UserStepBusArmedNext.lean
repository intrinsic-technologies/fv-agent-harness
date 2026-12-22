import Kernel.Proofs.UserStepBusArmed

namespace Kernel.Proofs.Direct.UserStepBus
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open X86.UserProcess (CodeMap codeRange)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

theorem quiet_of_fixedPart {σ : Type} {s t : X86.State σ} (h : IRQ.Quiet s)
    (f : fixedPart t = fixedPart s) : IRQ.Quiet t := by
  have ev : t.Current_Event = s.Current_Event := congrArg (·.Current_Event) f
  have nb : t.Event_Blocked.NMI_BLOCKED = s.Event_Blocked.NMI_BLOCKED :=
    congrArg (·.Event_Blocked.NMI_BLOCKED) f
  have ifl : t.RFLAGS.extractLsb' 9 1 = s.RFLAGS.extractLsb' 9 1 :=
    extractLsb'_rflags_of_fixedPart f 9 (by decide) (by decide) (by decide)
  have d1 : t.Debug_Single_Step_Trap_Detected = s.Debug_Single_Step_Trap_Detected :=
    congrArg (·.Debug_Single_Step_Trap_Detected) f
  have d2 : t.Debug_Task_Switch_Trap_Detected = s.Debug_Task_Switch_Trap_Detected :=
    congrArg (·.Debug_Task_Switch_Trap_Detected) f
  have d3 : t.Debug_Breakpoint_Trap_Detected = s.Debug_Breakpoint_Trap_Detected :=
    congrArg (·.Debug_Breakpoint_Trap_Detected) f
  have d4 : t.Debug_Bus_Lock_Trap_Detected = s.Debug_Bus_Lock_Trap_Detected :=
    congrArg (·.Debug_Bus_Lock_Trap_Detected) f
  obtain ⟨a1,a2,a3,a4,a5⟩ := h.event
  refine ⟨⟨d1.trans a1,d2.trans a2,d3.trans a3,d4.trans a4,?_⟩,
    (congrArg (·.Thread_Status) f).trans h.active,
    (congrArg (·.Event_Blocked.STI_BLOCKING) f).trans h.sti,
    (congrArg (·.Event_Blocked.MOVSS_BLOCKING) f).trans h.movss,
    d1.trans h.singleStep,d2.trans h.taskSwitch,d3.trans h.breakpoint,d4.trans h.busLock,
    ⟨(extractLsb'_rflags_of_fixedPart f 8 (by decide) (by decide) (by decide)).trans h.tf.tf⟩,
    ⟨(extractLsb'_rflags_of_fixedPart f 16 (by decide) (by decide) (by decide)).trans h.rf.rf⟩,
    (congrArg (·.Repeat_String_Operation) f).trans h.repeatClear,
    (congrArg (·.«MSRLIST::In_Process») f).trans h.msr⟩
  rw [ev,ifl,nb]
  exact a5

theorem armed_of_fixedPart {σ : Type} [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] {s t : X86.State σ} (h : IRQ.Armed s) (f : fixedPart t = fixedPart s)
    (mem : t.external = s.external) : IRQ.Armed t := by
  have hst := SameControls.of_fixedPart f
  have hcs : t.CS = s.CS := congrArg (·.CS) f
  have hefer : t.IA32_EFER = s.IA32_EFER := congrArg (·.IA32_EFER) f
  have hdr7 : t.DR7 = s.DR7 := congrArg (·.DR7) f
  have haet : t.AET_EVENT_CTRL = s.AET_EVENT_CTRL := congrArg (·.AET_EVENT_CTRL) f
  exact ⟨⟨hcs ▸ h.cpu.cs,hefer ▸ h.cpu.efer,hst.cr4 ▸ h.cpu.cr4,hdr7 ▸ h.cpu.debug,
      haet ▸ h.cpu.aet⟩,
    quiet_of_fixedPart h.ready f,h.features.of_sameControls hst,
    MemoryModel.modelReady_of_fixedPart h.model f mem⟩

variable {live : JobChannel.Startup.Window.Present} {i : Fin 16}
  {e : PlatformEnv} {b : PlatformState}

end Kernel.Proofs.Direct.UserStepBus
