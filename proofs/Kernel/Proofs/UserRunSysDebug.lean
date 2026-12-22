import Kernel.Proofs.UserRunTrap

variable [Kernel.Proofs.NetworkConfig]

noncomputable section

namespace Kernel.Proofs.Direct.UserRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.World Kernel.Spec.Execution
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

structure SysDebug (i : Fin 16) (c : PlatformState) : Prop where
  root : c.cpu.CR3 = c6iMetalLayout.slotPml4 i
  image : UserState.Image c.cpu.external
  system : UserState.System c.cpu
  memory : UserMemory c.cpu.external
  segments : UserInstr.Segments c.cpu
  cs : c.cpu.CS = SysTransition.entryCS
  ss : c.cpu.SS = DescriptorRead.kss
  cpl : c.cpu.CPL = 0
  rip : c.cpu.RIP = Kernel.Spec.PinnedKernel.pinnedKernel.lstarRip
  single : c.cpu.Debug_Single_Step_Trap_Detected = true
  task : c.cpu.Debug_Task_Switch_Trap_Detected = false
  breakpt : c.cpu.Debug_Breakpoint_Trap_Detected = false
  busLock : c.cpu.Debug_Bus_Lock_Trap_Detected = false
  movss : c.cpu.Event_Blocked.MOVSS_BLOCKING = false
  free : c.cpu.Event_Blocked.NMI_BLOCKED = false
  vmx : c.cpu.VMX_Operation_Mode = .Outside_VMX_Operation
  dispatch : ∀ e, Dispatch (input e c)

variable {I : Invariant} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k : Nat} {a b c : PlatformState} {i : Fin 16} {s t : BusCpu}

omit [Kernel.Proofs.NetworkConfig] in
theorem Dispatch.raise (h : Dispatch (input e c)) (signal : Option AsyncSignal) :
    Dispatch (input e (raiseSignal signal c)) := by
  rcases signal with _ | (_ | _)
  · exact h
  · exact ⟨.inr (.inr rfl),h.sti,h.masked,h.active,h.aet,h.cr4⟩
  · exact ⟨.inr (.inl rfl),h.sti,h.masked,h.active,h.aet,h.cr4⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem SysDebug.raise (h : SysDebug i c) (signal : Option AsyncSignal) :
    SysDebug i (raiseSignal signal c) := by
  have dispatch := fun e => (h.dispatch e).raise signal
  rcases signal with _ | (_ | _)
  · exact h
  all_goals
    exact ⟨h.root,h.image,h.system.transfer
      ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩,
      h.memory,h.segments.transfer rfl rfl rfl rfl,h.cs,h.ss,h.cpl,h.rip,h.single,h.task,
      h.breakpt,h.busLock,h.movss,h.free,h.vmx,dispatch⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem SysDebug.tables (h : SysDebug i c) (e : PlatformEnv) : DescriptorRead.Tables (input e c) := by
  refine ⟨h.system.gdtr,h.system.idtr,h.system.tr,?_,h.image.installed⟩
  change c.cpu.LDTR.descriptor_valid.isSome
  rw [h.system.ldtr]
  rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem SysDebug.machine (h : SysDebug i c) (he : EnvValid c6iMetalLayout e) :
    Walk.Machine (bindAt e c) (input e c) := by
  have f := h.system
  have bound := (BootPT.slot_bounds i).2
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

def callResult (s : BusCpu) (n : Nat) (ip : Addr) : BusCpu :=
  normalExit s (SysTransition.enter (finishDecoded false (afterFetches (fetchInput s) n)) ip)

omit [Kernel.Proofs.NetworkConfig] in
theorem callResult_regs (s : BusCpu) (n : Nat) (ip : Addr) :
    let u := callResult s n ip
    u.GPR = Vector.set (Vector.set s.GPR (gprIndex 1) ip) (gprIndex 11)
      (Runtime.setSlice s.RFLAGS 16 1 0) ∧
    u.external = s.external ∧ u.RIP = Kernel.Spec.PinnedKernel.pinnedKernel.lstarRip ∧
    u.Debug_Single_Step_Trap_Detected = (fetchInput s).Debug_Single_Step_Trap_Detected := by
  unfold callResult normalExit
  split <;> exact ⟨rfl,rfl,rfl,rfl⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem callResult_movss (s : BusCpu) (n : Nat) (ip : Addr) :
    (callResult s n ip).Event_Blocked.MOVSS_BLOCKING = false := by
  unfold callResult normalExit
  split
  · rfl
  · rename_i clear
    exact Bool.eq_false_iff.mpr clear

end Kernel.Proofs.Direct.UserRun
