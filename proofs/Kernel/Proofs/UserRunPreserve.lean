import Kernel.Proofs.UserRunIssued
import Kernel.Proofs.UserInstrOperandState

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.UserRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.World Kernel.Spec.Execution
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

variable {I : Invariant} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k : Nat} {a b c d : PlatformState} {i : Fin 16} {s t : BusCpu}
  {info : Exception_Info}

omit [Kernel.Proofs.NetworkConfig] in
theorem Ready.operands (h : Ready i a) (e : PlatformEnv) :
    UserInstr.OperandState (fetchInput (input e a)) :=
  ⟨h.fetchData e,h.fetchStack e,h.flatStack,h.nonCode,h.busOff,h.roles.cs⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem AtUser.inputs (h : AtUser w sig k i c) (he : EnvValid c6iMetalLayout e) :
    let a := raiseSignal (sig k) c
    let s := fetchInput (input e a)
    UserInstr.DecoderState (bindAt e a) i s ∧ UserInstr.OperandState s ∧
      WordAt s.external.ram 0x1200018 0x00cf13000000ffff ∧ FxState.ValidMXCSR s.MXCSR := by
  have raised := h.ready.raise (sig k)
  exact ⟨UserInstr.DecoderState.ofSlot raised.slot he raised.memory (raised.toSource.full e),
    raised.operands e,(TableFrame.raise c (sig k)).gdt h.conditions.gdt,
    (h.conditions.toSwitchFields.raise (sig k)).mxcsr⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem AtUser.afterDecode (h : AtUser w sig k i c) (e : PlatformEnv)
    (post : UserInstr.RetainDebug (fetchInput (input e (raiseSignal (sig k) c))) t) :
    SwitchFields t ∧ DataFields t := by
  have ready := (h.ready.raise (sig k)).operands e
  have old := h.conditions.toSwitchFields.raise (sig k)
  exact ⟨⟨post.stackCode ready.stackCode,post.flatStack ready.flatStack,post.mxcsr old.mxcsr⟩,
    post.data ready.data,post.off ready.off⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem normal_stack (s t : BusCpu) : (normalExit s t).SS = t.SS := by
  unfold normalExit
  split <;> rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem normal_event (s t : BusCpu) : (normalExit s t).Current_Event = t.Current_Event := by
  unfold normalExit
  split <;> rfl

theorem Retired.user (r : Retired w e sig k c i (normalExit (input e (raiseSignal (sig k) c)) t))
    (atK : RunSecurity.At I w e sig b k c) (h : AtUser w sig k i c)
    (post : UserInstr.StepContinued (fetchInput (input e (raiseSignal (sig k) c))) t)
    (ctrl : UserInstr.Controls (fetchInput (input e (raiseSignal (sig k) c))) t)
    (user : t.CPL = 3) (cs : UserInstr.CodeOK (fetchInput (input e (raiseSignal (sig k) c))) t)
    (roles : UserInstr.StrongerCode t) :
    let a := raiseSignal (sig k) c
    AtUser w sig (k+1) i (complete e a (normalExit (input e a) t)).1 := by
  let a := raiseSignal (sig k) c
  let s := input e a
  have src := r.continued atK h.ready.toSource post ctrl user cs roles
  obtain ⟨fields,data⟩ := h.afterDecode e post.debug
  have next := r.conditions atK h.conditions src.memory (fields.normal s)
    ((normal_event s t).trans post.event)
  have stack := post.debug.stack user (h.ready.raise (sig k)).stack
  have ordinary : UserAccess.Ordinary (normalExit s t).SS := by
    rw [normal_stack]
    exact stack
  exact ⟨⟨src,((data.normal s).complete e a).data,ordinary,next.flatStack,next.nonCode⟩,next⟩

theorem Raised.arrived (h : Raised i e (raiseSignal (sig k) c) info t)
    (atK : RunSecurity.At I w e sig b k c) (src : AtUser w sig k i c)
    (post : UserInstr.Retained (fetchInput (input e (raiseSignal (sig k) c))) t)
    (ctrl : UserInstr.Controls (fetchInput (input e (raiseSignal (sig k) c))) t)
    (stack : t.SS.is_stack = some true) :
    let a := raiseSignal (sig k) c
    ∃ u, Retired w e sig k c i u ∧ AtTrap w sig (k+1) i (complete e a u).1 ∧
      u.Event_Blocked.STI_BLOCKING = t.Event_Blocked.STI_BLOCKING := by
  have before := (src.ready.raise (sig k)).toSource.faultSource e post ctrl stack
  obtain ⟨fields,data⟩ := src.afterDecode e post.debug
  obtain ⟨lam,hv,r,_,landing,sti⟩ := h.landing src.ready.toSource atK src.conditions before
    fields post.mxcsrMask post.event
  let a := raiseSignal (sig k) c
  exact ⟨_,r,⟨landing,(data.hardware (input e a) lam info hv).complete e a⟩,sti⟩

end Kernel.Proofs.Direct.UserRun
