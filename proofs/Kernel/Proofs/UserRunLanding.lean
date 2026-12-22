import Kernel.Proofs.UserRunPrior
import Kernel.Proofs.UserRunPending

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.UserRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.World Kernel.Spec.Execution
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

structure SwitchFields {σ : Type} (s : X86.State σ) : Prop where
  nonCode : s.SS.is_code = some false
  flatStack : s.SS.is_64bit_mode_data_segment = some false
  mxcsr : FxState.ValidMXCSR s.MXCSR

structure Conditions (w : InitialWorld) (sig : SignalSchedule) (k : Nat) (c : PlatformState) : Prop
    extends Support w c, SwitchFields c.cpu where
  prior : Prior sig k c
  gdt : WordAt c.cpu.external 0x1200018 0x00cf13000000ffff

structure Landing (w : InitialWorld) (sig : SignalSchedule) (k : Nat) (i : Fin 16)
    (d : PlatformState) : Prop extends Conditions w sig k d where
  trap : Trap i d
  saved : UserSaved d

variable {I : Invariant} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k n : Nat} {a b c d : PlatformState} {i : Fin 16} {t s : BusCpu}
  {info : Exception_Info} {ip : Addr}

omit [Kernel.Proofs.NetworkConfig] in
theorem SwitchFields.raise (h : SwitchFields c.cpu) (x : Option AsyncSignal) :
    SwitchFields (raiseSignal x c).cpu := by
  rcases x with _ | (_ | _) <;> exact ⟨h.nonCode,h.flatStack,h.mxcsr⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem SwitchFields.normal (h : SwitchFields t) (s : BusCpu) :
    SwitchFields (normalExit s t) := by
  unfold normalExit
  split <;> exact ⟨h.nonCode,h.flatStack,h.mxcsr⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem SwitchFields.hardware (h : SwitchFields t) (s : BusCpu) (lam : Bool)
    (info : Exception_Info) (hv : UserFault.Hardware info.vector) :
    SwitchFields (faultExit s (UserFault.faultExit t lam info hv)) := by
  unfold faultExit
  split <;> exact ⟨h.nonCode,h.flatStack,h.mxcsr⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem SwitchFields.int1 (h : SwitchFields a.cpu) (e : PlatformEnv) (n : Nat) (ip : Addr) :
    let s := input e a
    SwitchFields (normalExit s (UserFault.int1Exit (int1Input s n ip) ip)) :=
  SwitchFields.normal (t := UserFault.int1Exit (int1Input (input e a) n ip) ip)
    ⟨h.nonCode,h.flatStack,h.mxcsr⟩ (input e a)

omit [Kernel.Proofs.NetworkConfig] in
theorem SwitchFields.syscall (h : SwitchFields a.cpu) (e : PlatformEnv) (n : Nat) (ip : Addr) :
    SwitchFields (callResult (input e a) n ip) :=
  SwitchFields.normal (t := SysTransition.enter
    (finishDecoded false (afterFetches (fetchInput (input e a)) n)) ip)
    ⟨rfl,rfl,h.mxcsr⟩ (input e a)

theorem Retired.conditions (r : Retired w e sig k c i t) (atK : RunSecurity.At I w e sig b k c)
    (old : Conditions w sig k c) (mem : UserMemory (complete e (raiseSignal (sig k) c) t).1.cpu.external)
    (fields : SwitchFields t) (ev : t.Current_Event = (raiseSignal (sig k) c).cpu.Current_Event) :
    Conditions w sig (k+1) (complete e (raiseSignal (sig k) c) t).1 :=
  ⟨r.support atK.boot.1 old.toSupport mem,⟨fields.nonCode,fields.flatStack,fields.mxcsr⟩,
    old.prior.next (fun h => ev.symm.trans h),(r.tables atK).gdt old.gdt⟩

theorem Raised.landing (h : Raised i e (raiseSignal (sig k) c) info t)
    (src : Source i c) (atK : RunSecurity.At I w e sig b k c)
    (old : Conditions w sig k c) (before : TrapSource t) (fields : SwitchFields t)
    (mx : t.FXSAVE_MXCSR_Mask = (raiseSignal (sig k) c).cpu.FXSAVE_MXCSR_Mask)
    (ev : t.Current_Event = (raiseSignal (sig k) c).cpu.Current_Event) :
    let a := raiseSignal (sig k) c
    ∃ (lam : Bool) (hv : UserFault.Hardware info.vector),
      let v := faultExit (input e a) (UserFault.faultExit t lam info hv)
      let d := (complete e a v).1
      Retired w e sig k c i v ∧ BootPair.ModelReplay w e sig k c ∧ Landing w sig (k+1) i d ∧
        d.cpu.Event_Blocked.STI_BLOCKING = t.Event_Blocked.STI_BLOCKING := by
  obtain ⟨lam,hv,r,replay,trap,saved,sti⟩ := h.retired src atK before mx
  have post := r.conditions atK old trap.memory (fields.hardware _ lam info hv)
    (h.event (src.raise (sig k)) ev r.step)
  exact ⟨lam,hv,r,replay,⟨post,trap,saved⟩,sti⟩

theorem DebugTrap.landing (h : DebugTrap e (raiseSignal (sig k) c))
    (src : Source i c) (atK : RunSecurity.At I w e sig b k c)
    (old : Conditions w sig k c) :
    let a := raiseSignal (sig k) c
    let s := input e a
    ∃ (lam : Bool) (hv : UserFault.Hardware UserFault.debugInfo.vector),
      let v := faultExit s (UserFault.faultExit (debugException s) lam UserFault.debugInfo hv)
      let d := (complete e a v).1
      Retired w e sig k c i v ∧ BootPair.ModelReplay w e sig k c ∧ Landing w sig (k+1) i d ∧
        d.cpu.Event_Blocked.STI_BLOCKING = false := by
  have raised := src.raise (sig k)
  have fields := old.toSwitchFields.raise (sig k)
  obtain ⟨lam,hv,r,rep,out,sti⟩ := (h.raised raised atK.boot.2.1).landing src atK old
    (raised.debugSource e) ⟨fields.nonCode,fields.flatStack,fields.mxcsr⟩ rfl rfl
  exact ⟨lam,hv,r,rep,out,sti.trans raised.sti⟩

theorem Retired.int1Landing (r : Retired w e sig k c i
      (normalExit (input e (raiseSignal (sig k) c))
        (UserFault.int1Exit (int1Input (input e (raiseSignal (sig k) c)) n ip) ip)))
    (atK : RunSecurity.At I w e sig b k c) (src : Source i c) (old : Conditions w sig k c)
    (ctrl : UserInstr.Controls (fetchInput (input e (raiseSignal (sig k) c)))
      (UserFault.int1Exit (int1Input (input e (raiseSignal (sig k) c)) n ip) ip)) :
    let a := raiseSignal (sig k) c
    let s := input e a
    let t := normalExit s (UserFault.int1Exit (int1Input s n ip) ip)
    Landing w sig (k+1) i (complete e a t).1 := by
  obtain ⟨trap,saved⟩ := r.int1 atK src ctrl
  have fields := (old.toSwitchFields.raise (sig k)).int1 e n ip
  refine ⟨r.conditions atK old trap.memory fields ?_,trap,saved⟩
  unfold normalExit
  split <;> rfl

theorem DebugEntry.conditions (h : DebugEntry w e sig k i d) (old : Conditions w sig k d) :
    let a := raiseSignal (sig k) d
    Conditions w sig (k+1) (complete e a (UserFault.debugResult e a)).1 := by
  obtain ⟨ready,_,_,_,_⟩ := h.landing
  have f := old.toSwitchFields.raise (sig k)
  exact ⟨⟨ready.present,ready.precise⟩,⟨f.nonCode,f.flatStack,f.mxcsr⟩,
    old.prior.debug e,h.tables.gdt old.gdt⟩

end Kernel.Proofs.Direct.UserRun
