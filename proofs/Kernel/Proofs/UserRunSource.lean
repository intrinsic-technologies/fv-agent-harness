import Kernel.Proofs.UserRunSysDebug
import Kernel.Proofs.RunNmiCanonical
import Kernel.Proofs.SysTransitionHandoff

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.UserRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.World Kernel.Spec.Execution
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option pp.structureInstances false

structure Source (i : Fin 16) (c : PlatformState) : Prop where
  slot : UserState.OnSlot i c
  memory : UserMemory c.cpu.external
  roles : SysTransition.UserRoles c.cpu
  segments : UserInstr.Segments c.cpu
  ssCode : c.cpu.SS.is_code.isSome
  ssData : c.cpu.SS.is_64bit_mode_data_segment.isSome
  event : DispatchEvent c.cpu
  sti : c.cpu.Event_Blocked.STI_BLOCKING = false
  free : c.cpu.Event_Blocked.NMI_BLOCKED = false
  masked : c.cpu.RFLAGS.extractLsb' 9 1 = 0
  vm : c.cpu.RFLAGS.extractLsb' 17 1 = 0
  aet : c.cpu.AET_EVENT_CTRL.ENABLE = 0
  task : c.cpu.Debug_Task_Switch_Trap_Detected = false
  breakpt : c.cpu.Debug_Breakpoint_Trap_Detected = false
  busLock : c.cpu.Debug_Bus_Lock_Trap_Detected = false
  msr : c.cpu.«MSRLIST::In_Process» = false
  busOff : c.cpu.IA32_DEBUGCTL.extractLsb' 2 1 = 0
  canonical : Is_Canonical_Wrt_Position c.cpu.RIP 48 = .ok true

variable {i : Fin 16} {a c : PlatformState} {e : PlatformEnv} {s : BusCpu}

omit [Kernel.Proofs.NetworkConfig] in
theorem Source.raise (h : Source i c) (signal : Option AsyncSignal) : Source i (raiseSignal signal c) := by
  have ev : DispatchEvent (raiseSignal signal c).cpu := by
    rcases signal with _ | (_ | _)
    · exact h.event
    · exact .inr (.inr rfl)
    · exact .inr (.inl rfl)
  have slot := h.slot.raise signal
  rcases signal with _ | (_ | _)
  · exact h
  all_goals
    exact ⟨slot,h.memory,⟨h.roles.cs,h.roles.ss,h.roles.code,h.roles.data,h.roles.nonstack,
      h.roles.stack,h.roles.valid,h.roles.high,h.roles.flat⟩,
      h.segments.transfer rfl rfl rfl rfl,h.ssCode,h.ssData,ev,h.sti,h.free,h.masked,
      h.vm,h.aet,h.task,h.breakpt,h.busLock,h.msr,h.busOff,h.canonical⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Source.dispatch (h : Source i a) (e : PlatformEnv) : Dispatch (input e a) := by
  refine ⟨h.event,h.sti,h.masked,h.slot.user.active,h.aet,?_⟩
  change Prelude.CR4.VirtualInterruptsDisabled a.cpu.CR4
  rw [h.slot.system.cr4]
  exact ⟨rfl,rfl⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Source.loaded (h : Source i c) :
    DescriptorRead.loaded c.cpu.CS 8 0x00af9b000000ffff = kcs := by
  unfold DescriptorRead.loaded
  rw [h.roles.code,h.roles.data,h.roles.nonstack]
  rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem Source.ready (h : Source i a) (he : EnvValid c6iMetalLayout e) :
    UserFault.Ready (bindAt e a) i (input e a) :=
  UserFault.Ready.ofHardware (inst := bindAt e a) (h.slot.hardware he) h.memory.installed h.memory.trap
    h.slot.user.active h.slot.user.vmx h.roles.stack h.roles.valid h.roles.nonstack
    h.roles.code h.roles.data

omit [Kernel.Proofs.NetworkConfig] in
theorem fetchInput_ready [inst : Bindings] (h : UserFault.Ready inst i s) :
    UserFault.Ready inst i (fetchInput s) :=
  h.transfer ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,fun _ => id,id⟩ (Frame.refl _)
    h.access.flat h.user h.active h.stack h.descriptor h.cs h.code h.data

omit [Kernel.Proofs.NetworkConfig] in
theorem debugException_ready [inst : Bindings] (h : UserFault.Ready inst i s) :
    UserFault.Ready inst i (debugException s) :=
  h.transfer ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,fun _ => id,id⟩ (Frame.refl _)
    h.access.flat h.user h.active h.stack h.descriptor h.cs h.code h.data

omit [Kernel.Proofs.NetworkConfig] in
theorem fetchInput_iopl (s : BusCpu) :
    (fetchInput s).RFLAGS.extractLsb' 12 2 = s.RFLAGS.extractLsb' 12 2 := by
  rw [fetchInput_flags]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have ne : 12 + j ≠ 16 := by omega
  simp only [BitVec.getLsbD_extractLsb',getLsbD_setSlice_one _ _ _ _ ne]

omit [Kernel.Proofs.NetworkConfig] in
theorem Source.full (h : Source i a) (e : PlatformEnv) :
    UserInstr.FullReady (fetchInput (input e a)) := by
  let s := input e a
  have r := h.roles
  exact ⟨⟨h.slot.user.cpl,r.flat,⟨r.code,r.data⟩,r.nonstack,h.slot.user.active,
      r.stack,r.valid,rfl,rfl,rfl⟩,
    ⟨r.ss,r.stack,r.valid,r.high,(fetchInput_iopl s).trans h.slot.user.iopl,
      (fetchInput_bit s 17 (by decide)).trans h.vm,h.sti,rfl⟩,
    h.segments.transfer rfl rfl rfl rfl,(fetchInput_bit s 9 (by decide)).trans h.masked⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Source.target (h : Source i a) : RunNmi.Canonical a.cpu.CR4 a.cpu.RIP :=
  RunNmi.canonical_of_48 _ h.canonical

omit [Kernel.Proofs.NetworkConfig] in
theorem Source.debugSource (h : Source i a) (e : PlatformEnv) :
    TrapSource (debugException (input e a)) :=
  ⟨h.segments.transfer rfl rfl rfl rfl,h.event,h.free,h.aet,h.slot.user.active,
    h.slot.user.vmx,h.roles.stack,h.ssCode,h.ssData,rfl⟩

end Kernel.Proofs.Direct.UserRun
