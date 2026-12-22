import Kernel.Proofs.UserRunCall
import Kernel.Proofs.SysTransitionIssued
import Kernel.Proofs.SlotModelDebug

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.UserRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.World Kernel.Proofs.Checked.Execution
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

structure Support (w : InitialWorld) (c : PlatformState) : Prop where
  present : Present c.cpu.external
  precise : Service.Precise w c

variable {I : Invariant} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k n : Nat} {b c : PlatformState} {i : Fin 16} {t : BusCpu} {ip : Addr}

omit [Kernel.Proofs.NetworkConfig] in
theorem Retired.support (r : Retired w e sig k c i t) (hw : valid w)
    (old : Support w c) (mem : UserMemory (complete e (raiseSignal (sig k) c) t).1.cpu.external) :
    Support w (complete e (raiseSignal (sig k) c) t).1 := by
  have frame := r.writes.nic
  have eq := (raised_fields (sig k) c).2.2.2.2.1
  have nic : Frame (NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w) (raiseSignal (sig k) c).cpu.external t.external.ram :=
    eq.symm ▸ frame
  obtain ⟨service,_,precise⟩ := Service.precise (e := e) (t := t) hw (old.precise.raise (sig k)) nic
  refine ⟨?_,precise⟩
  intro p hp
  by_cases slot : (c6iMetalLayout.slotRange i).contains p
  · exact mem.slots i p slot
  by_cases trap : TrapFrameBytes c6iMetalLayout p
  · exact mem.trap p trap
  obtain ⟨other,dma⟩ := Inputs.stable hw hp
  rw [service p dma,cpu_frame r.writes p ⟨slot,trap,other⟩]
  exact old.present p hp

theorem Source.caller (h : Source i c) (atK : RunSecurity.At I w e sig b k c)
    (old : Support w c) : SlotModel.Entry.Caller w e i (raiseSignal (sig k) c) := by
  have raised := h.raise (sig k)
  have cfg := (congrArg NicState.cfg (raised_fields (sig k) c).1).trans atK.cfg
  have ext := (raised_fields (sig k) c).2.2.2.2.1
  have code := (boot_immutable atK.boot).frame (atK.intact.frame.mono fun _ hp => .inl hp)
  exact ⟨atK.boot.1,atK.boot.2.1,raised.slot,raised.dispatch e,raised.full e,raised.free,raised.msr,
    ext.symm ▸ code,ext.symm ▸ old.present,raised.memory,old.precise.raise (sig k),
    (congrArg (·.dma) cfg).trans (entry atK.boot).dma,
    (congrArg (·.mmioBase) cfg).trans (entry atK.boot).bar⟩

theorem Retired.issue (r : Retired w e sig k c i
      (callResult (input e (raiseSignal (sig k) c)) n ip))
    (atK : RunSecurity.At I w e sig b k c) (h : Source i c) (old : Support w c) :
    let a := raiseSignal (sig k) c
    let s := input e a
    let d := (complete e a (callResult s n ip)).1
    Transport.entered pin (traceWith e sig b) k i ∧
      SlotModel.Entry.Landed w e i d ∧ d.cpu.GPR = SysTransition.savedRegs c.cpu ip ∧
      d.cpu.IA32_DEBUGCTL = c.cpu.IA32_DEBUGCTL ∧ Frame Inputs c.cpu.external d.cpu.external ∧
      (((fetchInput s).Debug_Single_Step_Trap_Detected = false ∧ SlotModel.Ready w e d) ∨
       ((fetchInput s).Debug_Single_Step_Trap_Detected = true ∧ SysDebug i d)) := by
  have caller := h.caller atK old
  have raised := h.raise (sig k)
  have entered : Transport.entered pin (traceWith e sig b) k i := by
    have eq := atK.state
    subst c
    exact (SysTransition.issued (n := n) (ip := ip) h.slot r.step).1
  obtain ⟨landed,regs,_,frame⟩ := caller.retired (n := n) (ip := ip) rfl r
  rw [(raised_fields (sig k) c).2.2.2.2.1] at frame
  have gpr : SysTransition.savedRegs (raiseSignal (sig k) c).cpu ip =
      SysTransition.savedRegs c.cpu ip := by
    rcases sig k with _ | (_ | _) <;> rfl
  have debug : (raiseSignal (sig k) c).cpu.IA32_DEBUGCTL = c.cpu.IA32_DEBUGCTL := by
    rcases sig k with _ | (_ | _) <;> rfl
  refine ⟨entered,landed,regs.trans gpr,(SysTransition.syscall_debugctl e _ n ip).trans debug,frame,?_⟩
  by_cases single : (fetchInput (input e (raiseSignal (sig k) c))).Debug_Single_Step_Trap_Detected = true
  · exact .inr ⟨single,(r.sysDebug atK h single).1⟩
  · have clear := Bool.eq_false_iff.mpr single
    exact .inl ⟨clear,(caller.clean (n := n) (ip := ip) r clear raised.task raised.breakpt
      raised.busLock).1⟩

end Kernel.Proofs.Direct.UserRun
