import Kernel.Proofs.UserRunMemory
import Kernel.Proofs.UserRunFinish
import Kernel.Proofs.UserInstrFull
import Kernel.Proofs.UserFaultExit
import Kernel.Proofs.ScheduleRunModel

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.UserRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.World Kernel.Spec.Execution
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1100000
set_option pp.structureInstances false

def trapRsp (v : Int) : Addr :=
  if v = 1 then 0x121ffd8 else if UserFault.withError v then 0x123ffd0 else 0x123ffd8

def DispatchEvent {σ : Type} (s : X86.State σ) : Prop :=
  s.Current_Event = .No_Event ∨ s.Current_Event = .Interrupt_Event ∨ s.Current_Event = .NMI_Event

structure TrapCpu {σ : Type} (s : X86.State σ) : Prop where
  segments : UserInstr.Segments s
  cpl : s.CPL = 0
  cs : s.CS = kcs
  ss : s.SS = DescriptorRead.kss ∨ ∃ old, s.SS = nullDataSegment old
  stack : s.SS.is_stack = some true
  ssCode : s.SS.is_code.isSome
  ssData : s.SS.is_64bit_mode_data_segment.isSome
  run : Prelude.ExecutionReady {s with
    Current_Event := .No_Event
    Event_Blocked := {s.Event_Blocked with STI_BLOCKING := false}}
  event : DispatchEvent s
  free : s.Event_Blocked.NMI_BLOCKED = false
  aet : s.AET_EVENT_CTRL.ENABLE = 0
  masked : s.RFLAGS.extractLsb' 9 1 = 0
  vm : s.RFLAGS.extractLsb' 17 1 = 0
  nt : s.RFLAGS.extractLsb' 14 1 = 0
  vmx : s.VMX_Operation_Mode = .Outside_VMX_Operation
  target : ∃ (v : Int) (hv : UserFault.Hardware v),
    s.RIP = Kernel.Spec.PinnedKernel.pinnedKernel.idtEntries (UserFault.index v hv) ∧ regRsp s = trapRsp v

structure Trap (i : Fin 16) (c : PlatformState) : Prop extends TrapCpu c.cpu where
  root : c.cpu.CR3 = c6iMetalLayout.slotPml4 i
  image : UserState.Image c.cpu.external
  system : UserState.System c.cpu
  memory : UserMemory c.cpu.external

variable {I : Invariant} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k : Nat} {a b c : PlatformState} {i : Fin 16} {s t : BusCpu}

omit [Kernel.Proofs.NetworkConfig] in
theorem TrapCpu.with_ram (h : TrapCpu t) (m : Ram) : TrapCpu {t with external := m} :=
  ⟨h.segments.transfer rfl rfl rfl rfl,h.cpl,h.cs,h.ss,h.stack,h.ssCode,h.ssData,
    ⟨rfl,h.run.active,rfl,h.run.movss,h.run.singleStep,h.run.taskSwitch,h.run.breakpoint,
      h.run.busLock,h.run.tf,h.run.rf,h.run.repeatClear,h.run.msr⟩,
    h.event,h.free,h.aet,h.masked,h.vm,h.nt,h.vmx,h.target⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Trap.tables (h : Trap i c) (e : PlatformEnv) : DescriptorRead.Tables (input e c) := by
  refine ⟨h.system.gdtr,h.system.idtr,h.system.tr,?_,h.image.installed⟩
  change c.cpu.LDTR.descriptor_valid.isSome
  rw [h.system.ldtr]
  rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem Trap.atTime (h : Trap i c) (he : EnvValid c6iMetalLayout e) (tick : Nat) :
    Schedule.SlotCore (mkStepBindings e.staticBindings tick) (input e c) := by
  have f := h.system
  have bound := (BootPT.slot_bounds i).2
  have machine : Walk.Machine (mkStepBindings e.staticBindings tick) (input e c) := by
    refine ⟨⟨f.cr0,f.pat,f.deft,f.fixed,f.base,f.mask⟩,⟨e,he,rfl,rfl⟩,f.cr4,?_,?_,?_,?_⟩
    · change c.cpu.IA32_EFER.NXE = 1
      rw [f.efer]
    · change c.cpu.IA32_EFER.LME = 1
      rw [f.efer]
    · change c.cpu.IA32_EFER.LMA = 1
      rw [f.efer]
    · change c.cpu.CR3.toNat < 2^38
      rw [h.root]
      omega
  have cs : (input e c).CS = kcs := h.cs
  refine ⟨machine,cs ▸ kcs_flat,by rw [cs]; rfl,by rw [cs]; rfl,by rw [cs]; rfl,
    h.cpl,f.dr7,?_,⟨h.image.boot,.inr ⟨i,h.root,(h.image.slots i).supervisor⟩⟩,h.stack⟩
  intro stack
  cases stack
  · exact ⟨h.segments.dsCode,h.segments.dsData⟩
  · exact ⟨h.ssCode,h.ssData⟩

theorem Retired.trap (r : Retired w e sig k c i t)
    (h : RunSecurity.At I w e sig b k c) (slot : UserState.OnSlot i c)
    (mem : UserMemory c.cpu.external)
    (ctrl : UserInstr.Controls (input e (raiseSignal (sig k) c)) t)
    (mx : t.FXSAVE_MXCSR_Mask = (raiseSignal (sig k) c).cpu.FXSAVE_MXCSR_Mask)
    (trap : TrapCpu t) : Trap i (complete e (raiseSignal (sig k) c) t).1 := by
  have regs := r.registers ctrl mx
  exact ⟨trap.with_ram _,regs.registers.2.1.trans slot.root,
    slot.image.frame (protected_frame (r.full_frame h)),slot.system.transfer regs,
    r.memory h mem ctrl.backed⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem payload_sp (d : UserFault.Payload) (v : Int)
    (debug : d.debug = (v == 1)) (err : d.error.isSome = UserFault.withError v) :
    d.sp = trapRsp v := by
  simp only [UserFault.Payload.sp,UserFault.Payload.pos,debug,err,trapRsp]
  by_cases db : v = 1
  · subst v
    decide
  · rw [ite_eq_right db,beq_eq_false_iff_ne.mpr db]
    cases UserFault.withError v <;> decide

omit [Kernel.Proofs.NetworkConfig] in
theorem fault_sp (s : BusCpu) (info : Exception_Info) :
    (UserFault.exceptionFrame s info).sp = trapRsp info.vector := by
  apply payload_sp _ _ rfl
  unfold UserFault.exceptionFrame UserFault.Payload.ofState
  cases UserFault.withError info.vector <;> rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem fault_rsp (s : BusCpu) (lam : Bool) (info : Exception_Info)
    (hv : UserFault.Hardware info.vector) :
    regRsp (UserFault.faultExit s lam info hv) = trapRsp info.vector := by
  change (Vector.set s.GPR (gprIndex 4) (UserFault.exceptionFrame s info).sp)[4] = _
  rw [Vector.getElem_set,ite_eq_left (by rfl),fault_sp]

structure TrapSource (s : BusCpu) : Prop where
  segments : UserInstr.Segments s
  event : DispatchEvent s
  free : s.Event_Blocked.NMI_BLOCKED = false
  aet : s.AET_EVENT_CTRL.ENABLE = 0
  active : s.Thread_Status = .THREAD_ACTIVE
  vmx : s.VMX_Operation_Mode = .Outside_VMX_Operation
  stack : s.SS.is_stack = some true
  ssCode : s.SS.is_code.isSome
  ssData : s.SS.is_64bit_mode_data_segment.isSome
  busLock : s.Debug_Bus_Lock_Trap_Detected = false

omit [Kernel.Proofs.NetworkConfig] in
theorem TrapSource.trap (h : TrapSource s) (before : BusCpu) (lam : Bool)
    (info : Exception_Info) (hv : UserFault.Hardware info.vector) :
    TrapCpu (faultExit before (UserFault.faultExit s lam info hv)) := by
  have flags := RunNmi.flags_clear s.RFLAGS
  have rsp := fault_rsp s lam info hv
  unfold faultExit
  split
  all_goals
    refine ⟨h.segments.transfer rfl rfl rfl rfl,rfl,rfl,.inr ⟨s.SS,rfl⟩,
      h.stack,h.ssCode,h.ssData,
      ⟨rfl,h.active,rfl,rfl,rfl,rfl,rfl,?_,⟨flags.1⟩,⟨flags.2.2.2.1⟩,rfl,rfl⟩,
      h.event,h.free,h.aet,flags.2.1,flags.2.2.1,flags.2.2.2.2,h.vmx,
      ⟨info.vector,hv,rfl,rsp⟩⟩
  · rfl
  · exact h.busLock

omit [Kernel.Proofs.NetworkConfig] in
theorem fault_sti (before s : BusCpu) (lam : Bool) (info : Exception_Info)
    (hv : UserFault.Hardware info.vector) :
    (faultExit before (UserFault.faultExit s lam info hv)).Event_Blocked.STI_BLOCKING =
      s.Event_Blocked.STI_BLOCKING := by
  unfold faultExit
  split <;> rfl

end Kernel.Proofs.Direct.UserRun
