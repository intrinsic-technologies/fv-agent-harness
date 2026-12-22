import Kernel.Proofs.UserRunReady
import Kernel.Proofs.UserRunLanding

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.UserRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.World Kernel.Spec.Execution
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

structure AtUser (w : InitialWorld) (sig : SignalSchedule) (k : Nat)
    (i : Fin 16) (c : PlatformState) : Prop where
  ready : Ready i c
  conditions : Conditions w sig k c

structure DataFields {σ : Type} (s : X86.State σ) : Prop where
  data : UserAccess.OrdinaryData s
  off : UserInstr.BusLockOff s

structure AtTrap (w : InitialWorld) (sig : SignalSchedule) (k : Nat)
    (i : Fin 16) (d : PlatformState) : Prop extends Landing w sig k i d, DataFields d.cpu

variable {I : Invariant} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k n : Nat} {a b c d : PlatformState} {i : Fin 16} {s t : BusCpu} {ip : Addr}
  {info : Exception_Info}

omit [Kernel.Proofs.NetworkConfig] in
theorem Ready.fields (h : Ready i c) : DataFields c.cpu := ⟨h.data,h.busOff⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem DataFields.raise (h : DataFields c.cpu) (x : Option AsyncSignal) :
    DataFields (raiseSignal x c).cpu := by
  rcases x with _ | (_ | _) <;> exact ⟨h.data.transfer rfl rfl rfl rfl,h.off⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem DataFields.complete (h : DataFields t) (e : PlatformEnv) (a : PlatformState) :
    DataFields (Kernel.Proofs.Direct.complete e a t).1.cpu :=
  ⟨h.data.transfer rfl rfl rfl rfl,h.off⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem DataFields.normal (h : DataFields t) (s : BusCpu) : DataFields (normalExit s t) := by
  unfold normalExit
  split <;> exact ⟨h.data.transfer rfl rfl rfl rfl,h.off⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem DataFields.hardware (h : DataFields t) (s : BusCpu) (lam : Bool)
    (info : Exception_Info) (hv : UserFault.Hardware info.vector) :
    DataFields (faultExit s (UserFault.faultExit t lam info hv)) := by
  have off := h.off.faultExit lam info hv
  unfold faultExit
  split <;> exact ⟨h.data.transfer rfl rfl rfl rfl,off⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem DataFields.debug (h : DataFields a.cpu) (e : PlatformEnv) :
    DataFields (debugException (input e a)) := by
  have off : UserInstr.BusLockOff (resetStepFields (input e a)) := h.off
  exact ⟨h.data.transfer rfl rfl rfl rfl,off.debugFault⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem DataFields.kernelDebug (h : DataFields a.cpu) (e : PlatformEnv) :
    DataFields (UserFault.debugResult e a) :=
  ⟨h.data.transfer rfl rfl rfl rfl,
    (h.debug e).off.faultExit false UserFault.debugInfo UserFault.debugHardware⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem DataFields.int1 (h : DataFields a.cpu) (e : PlatformEnv) (n : Nat) (ip : Addr) :
    let s := input e a
    DataFields (normalExit s (UserFault.int1Exit (int1Input s n ip) ip)) :=
  DataFields.normal (t := UserFault.int1Exit (int1Input (input e a) n ip) ip)
    ⟨h.data.transfer rfl rfl rfl rfl,h.off⟩ (input e a)

omit [Kernel.Proofs.NetworkConfig] in
theorem DataFields.syscall (h : DataFields a.cpu) (e : PlatformEnv) (n : Nat) (ip : Addr) :
    DataFields (callResult (input e a) n ip) :=
  DataFields.normal (t := SysTransition.enter
    (finishDecoded false (afterFetches (fetchInput (input e a)) n)) ip)
    ⟨h.data.transfer rfl rfl rfl rfl,h.off⟩ (input e a)

omit [Kernel.Proofs.NetworkConfig] in
theorem Source.faultSource (h : Source i a) (e : PlatformEnv)
    (post : UserInstr.Retained (fetchInput (input e a)) t)
    (ctrl : UserInstr.Controls (fetchInput (input e a)) t) (stack : t.SS.is_stack = some true) :
    TrapSource t :=
  h.trapSource e post ctrl stack (post.debug.ssCode h.ssCode) (post.debug.ssData h.ssData)
    (post.debug.busLock h.busOff h.busLock)

theorem Retired.continued (r : Retired w e sig k c i (normalExit (input e (raiseSignal (sig k) c)) t))
    (atK : RunSecurity.At I w e sig b k c) (src : Source i c)
    (post : UserInstr.StepContinued (fetchInput (input e (raiseSignal (sig k) c))) t)
    (ctrl : UserInstr.Controls (fetchInput (input e (raiseSignal (sig k) c))) t)
    (user : t.CPL = 3) (cs : UserInstr.CodeOK (fetchInput (input e (raiseSignal (sig k) c))) t)
    (roles : UserInstr.StrongerCode t) :
    let a := raiseSignal (sig k) c
    Source i (complete e a (normalExit (input e a) t)).1 := by
  have h := src.raise (sig k)
  have dbg := post.debug
  exact r.resume atK src post.toContinued ctrl user cs roles (dbg.ssCode h.ssCode)
    (dbg.ssData h.ssData) (dbg.taskSwitch h.task) (dbg.breakpoint h.breakpt)
    (dbg.busLock h.busOff h.busLock) (dbg.msr h.msr) (dbg.off h.busOff)
    (post.resume user h.canonical)

theorem DebugTrap.arrived (db : DebugTrap e (raiseSignal (sig k) c))
    (src : AtUser w sig k i c) (atK : RunSecurity.At I w e sig b k c) :
    ∃ t, Retired w e sig k c i t ∧ AtTrap w sig (k+1) i
        (complete e (raiseSignal (sig k) c) t).1 ∧ t.Event_Blocked.STI_BLOCKING = false := by
  obtain ⟨lam,hv,r,_,landing,sti⟩ := db.landing src.ready.toSource atK src.conditions
  have fields := (src.ready.raise (sig k)).fields.debug e
  exact ⟨_,r,⟨landing,(fields.hardware (input e (raiseSignal (sig k) c)) lam
    UserFault.debugInfo hv).complete e (raiseSignal (sig k) c)⟩,sti⟩

theorem Retired.arrivedInt1 (r : Retired w e sig k c i
      (normalExit (input e (raiseSignal (sig k) c))
        (UserFault.int1Exit (int1Input (input e (raiseSignal (sig k) c)) n ip) ip)))
    (atK : RunSecurity.At I w e sig b k c) (src : AtUser w sig k i c)
    (ctrl : UserInstr.Controls (fetchInput (input e (raiseSignal (sig k) c)))
      (UserFault.int1Exit (int1Input (input e (raiseSignal (sig k) c)) n ip) ip)) :
    let a := raiseSignal (sig k) c
    let s := input e a
    let t := normalExit s (UserFault.int1Exit (int1Input s n ip) ip)
    AtTrap w sig (k+1) i (complete e a t).1 :=
  ⟨r.int1Landing (n := n) (ip := ip) atK src.ready.toSource src.conditions ctrl,
    ((src.ready.raise (sig k)).fields.int1 e n ip).complete e (raiseSignal (sig k) c)⟩

end Kernel.Proofs.Direct.UserRun
