import Kernel.Proofs.UserRunSource
import Kernel.Proofs.SysTransitionRegisters

namespace Kernel.Proofs.Direct.UserRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.World Kernel.Spec.Execution
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option pp.structureInstances false

variable {I : Invariant} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k n : Nat} {a b c : PlatformState} {i : Fin 16} {s t : BusCpu} {ip : Addr}

theorem call_controls (s : BusCpu) (n : Nat) (ip : Addr) :
    UserInstr.Controls s (callResult s n ip) :=
  normal_controls _ ⟨rfl,rfl,rfl,rfl,rfl,rfl,fun _ => id,id⟩

theorem call_registers (s : BusCpu) (n : Nat) (ip : Addr) :
    (callResult s n ip).FXSAVE_MXCSR_Mask = s.FXSAVE_MXCSR_Mask ∧
      (callResult s n ip).IA32_DEBUGCTL = s.IA32_DEBUGCTL := by
  unfold callResult normalExit
  split <;> exact ⟨rfl,rfl⟩

variable [Kernel.Proofs.NetworkConfig]

omit [Kernel.Proofs.NetworkConfig] in
theorem call_dispatch (h : Source i a) (e : PlatformEnv) (n : Nat) (ip : Addr) :
    Dispatch (callResult (input e a) n ip) := by
  have d := h.dispatch e
  have mask := SysTransition.enter_masked
    (finishDecoded false (afterFetches (fetchInput (input e a)) n)) ip
  unfold callResult normalExit
  split <;> exact ⟨d.event,d.sti,mask,d.active,d.aet,d.cr4⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem call_segments (h : Source i a) (e : PlatformEnv) (n : Nat) (ip : Addr) :
    let t := callResult (input e a) n ip
    UserInstr.Segments t ∧ t.CS = SysTransition.entryCS ∧ t.SS = DescriptorRead.kss ∧ t.CPL = 0 := by
  dsimp only
  have ss := SysTransition.entrySS_of_high h.roles.high
  unfold callResult normalExit
  split <;> exact ⟨h.segments.transfer rfl rfl rfl rfl,rfl,ss,rfl⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem call_debug (h : Source i a) (e : PlatformEnv) (n : Nat) (ip : Addr) :
    let t := callResult (input e a) n ip
    t.Debug_Task_Switch_Trap_Detected = false ∧ t.Debug_Breakpoint_Trap_Detected = false ∧
    t.Debug_Bus_Lock_Trap_Detected = false := by
  dsimp only
  unfold callResult normalExit
  split <;> exact ⟨h.task,h.breakpt,h.busLock⟩

theorem Retired.sysDebug (r : Retired w e sig k c i
      (callResult (input e (raiseSignal (sig k) c)) n ip))
    (h : RunSecurity.At I w e sig b k c) (src : Source i c)
    (single : (fetchInput (input e (raiseSignal (sig k) c))).Debug_Single_Step_Trap_Detected = true) :
    let a := raiseSignal (sig k) c
    let d := (complete e a (callResult (input e a) n ip)).1
    SysDebug i d ∧ d.cpu.GPR = SysTransition.savedRegs a.cpu ip ∧
      d.cpu.IA32_DEBUGCTL.extractLsb' 2 1 = 0 := by
  let a := raiseSignal (sig k) c
  let s := input e a
  let t := callResult s n ip
  have raised := src.raise (sig k)
  have ctr := call_controls s n ip
  have vals := call_registers s n ip
  have regs := r.registers ctr vals.1
  have d := call_dispatch raised e n ip
  obtain ⟨seg,cs,ss,kernel⟩ := call_segments raised e n ip
  obtain ⟨task,bp,lock⟩ := call_debug raised e n ip
  obtain ⟨gpr,_,rip,pending⟩ := callResult_regs s n ip
  refine ⟨⟨regs.registers.2.1.trans src.slot.root,
    src.slot.image.frame (protected_frame (r.full_frame h)),src.slot.system.transfer regs,
    r.memory h src.memory ctr.backed,seg.transfer rfl rfl rfl rfl,cs,ss,kernel,rip,
    pending.trans single,task,bp,lock,callResult_movss s n ip,ctr.nmi raised.free,
    ctr.vmx.trans raised.slot.user.vmx,fun _ =>
      ⟨d.event,d.sti,d.masked,d.active,d.aet,d.cr4⟩⟩,gpr,?_⟩
  change t.IA32_DEBUGCTL.extractLsb' 2 1 = 0
  rw [show t.IA32_DEBUGCTL = s.IA32_DEBUGCTL from vals.2]
  exact raised.busOff

end Kernel.Proofs.Direct.UserRun
