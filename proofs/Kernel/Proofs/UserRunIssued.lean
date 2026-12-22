import Kernel.Proofs.UserRunPath

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.UserRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.World Kernel.Proofs.Checked.Execution
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

structure Issued (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (k : Nat) (c : PlatformState) (i : Fin 16)
    (n : Nat) (ip : Addr) (d : PlatformState) : Prop where
  result : let a := raiseSignal (sig k) c
           d = (complete e a (callResult (input e a) n ip)).1
  entered : Transport.entered pin (traceWith e sig b) k i
  landed : SlotModel.Entry.Landed w e i d
  regs : d.cpu.GPR = SysTransition.savedRegs c.cpu ip
  debugctl : d.cpu.IA32_DEBUGCTL = c.cpu.IA32_DEBUGCTL
  frame : Frame Inputs c.cpu.external d.cpu.external
  fields : DataFields d.cpu
  conditions : Conditions w sig (k+1) d
  dispatch : let s := fetchInput (input e (raiseSignal (sig k) c))
             (s.Debug_Single_Step_Trap_Detected = false ∧ SlotModel.Ready w e d) ∨
             (s.Debug_Single_Step_Trap_Detected = true ∧ SysDebug i d ∧
              DebugEntry w e sig (k+1) i d)

variable {I : Invariant} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k n : Nat} {b c d : PlatformState} {i : Fin 16} {ip : Addr}

theorem Retired.issued (r : Retired w e sig k c i
      (callResult (input e (raiseSignal (sig k) c)) n ip))
    (p : Resume.Boundary (RunPrefix I) w e sig b k c) (h : AtUser w sig k i c) :
    let a := raiseSignal (sig k) c
    Issued w e sig b k c i n ip (complete e a (callResult (input e a) n ip)).1 := by
  have atK := at_prefix p
  have raised := h.ready.raise (sig k)
  obtain ⟨entered,landed,regs,ctl,frame,next⟩ := r.issue (n := n) (ip := ip) atK
    h.ready.toSource h.conditions.toSupport
  have stack := (h.conditions.toSwitchFields.raise (sig k)).syscall e n ip
  have ev : (callResult (input e (raiseSignal (sig k) c)) n ip).Current_Event =
      (raiseSignal (sig k) c).cpu.Current_Event := by
    unfold callResult normalExit
    split <;> rfl
  refine ⟨rfl,entered,landed,regs,ctl,frame,
    (raised.fields.syscall e n ip).complete e (raiseSignal (sig k) c),
    r.conditions atK h.conditions landed.memory stack ev,?_⟩
  rcases next with direct | ⟨single,db⟩
  · exact .inl direct
  · have pending := r.pending (n := n) (ip := ip) p h.ready.toSource h.conditions.toSupport single
    exact .inr ⟨single,db,pending.2.2.2.2⟩

end Kernel.Proofs.Direct.UserRun
