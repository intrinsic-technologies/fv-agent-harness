import Kernel.Proofs.UserRunInt1
import Kernel.Proofs.UserInstrPaths

namespace Kernel.Proofs.Direct.UserRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.World Kernel.Spec.Execution
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {I : Invariant} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k n : Nat} {a b c : PlatformState} {i : Fin 16} {s t : BusCpu} {ip : Addr}

theorem normal_mxcsr (s t : BusCpu) :
    (normalExit s t).FXSAVE_MXCSR_Mask = t.FXSAVE_MXCSR_Mask := by
  unfold normalExit
  split <;> rfl

theorem decoded_controls (h : UserInstr.Controls (fetchInput s) t) :
    UserInstr.Controls s (normalExit s t) :=
  normal_controls s ⟨h.pat,h.deft,h.fixed,h.base,h.mask,h.vmx,h.backed,h.nmi⟩

variable [Kernel.Proofs.NetworkConfig]

omit [Kernel.Proofs.NetworkConfig] in
theorem Source.retained_event (h : Source i a) (e : PlatformEnv)
    (post : UserInstr.Retained (fetchInput (input e a)) t) : DispatchEvent t := by
  unfold DispatchEvent
  rw [post.event]
  exact h.event

omit [Kernel.Proofs.NetworkConfig] in
theorem Source.trapSource (h : Source i a) (e : PlatformEnv)
    (post : UserInstr.Retained (fetchInput (input e a)) t)
    (ctrl : UserInstr.Controls (fetchInput (input e a)) t)
    (stack : t.SS.is_stack = some true) (code : t.SS.is_code.isSome)
    (data : t.SS.is_64bit_mode_data_segment.isSome)
    (lock : t.Debug_Bus_Lock_Trap_Detected = false) : TrapSource t :=
  ⟨post.segments,h.retained_event e post,ctrl.nmi h.free,post.aet.trans h.aet,
    post.active,ctrl.vmx.trans h.slot.user.vmx,stack,code,data,lock⟩

theorem Retired.resume (r : Retired w e sig k c i (normalExit (input e (raiseSignal (sig k) c)) t))
    (atK : RunSecurity.At I w e sig b k c) (src : Source i c)
    (post : UserInstr.Continued (fetchInput (input e (raiseSignal (sig k) c))) t)
    (ctrl : UserInstr.Controls (fetchInput (input e (raiseSignal (sig k) c))) t)
    (user : t.CPL = 3)
    (cs : UserInstr.CodeOK (fetchInput (input e (raiseSignal (sig k) c))) t)
    (roles : UserInstr.StrongerCode t)
    (code : t.SS.is_code.isSome) (data : t.SS.is_64bit_mode_data_segment.isSome)
    (task : t.Debug_Task_Switch_Trap_Detected = false)
    (bp : t.Debug_Breakpoint_Trap_Detected = false)
    (lock : t.Debug_Bus_Lock_Trap_Detected = false)
    (msr : t.«MSRLIST::In_Process» = false)
    (off : t.IA32_DEBUGCTL.extractLsb' 2 1 = 0)
    (rip : Is_Canonical_Wrt_Position (finishStep t).RIP 48 = .ok true) :
    let a := raiseSignal (sig k) c
    Source i (complete e a (normalExit (input e a) t)).1 := by
  have h := src.raise (sig k)
  have ev := h.retained_event e post.retained
  have fields := post.user user
  have sel : t.CS.selector = 0x2b := cs.selector.trans h.roles.cs
  have rpl : t.CS.selector.extractLsb' 0 2 = 3 := by rw [sel]; rfl
  have regs := r.registers (decoded_controls ctrl) ((normal_mxcsr _ _).trans post.mxcsrMask)
  have slot := r.slot atK src.slot regs
  have mem := r.memory atK src.memory (decoded_controls ctrl).backed
  have mask := r.masked
  dsimp only
  revert slot mem mask
  unfold normalExit
  split
  all_goals
    intro next memory masked
    exact ⟨next ⟨user,rpl,cs.flat,fields.iopl,post.active,ctrl.vmx.trans h.slot.user.vmx⟩,memory,
      ⟨sel,fields.ss,roles.code,roles.data,cs.stack,fields.stack,fields.descriptor,fields.high,cs.flat⟩,
      post.segments.transfer rfl rfl rfl rfl,code,data,ev,fields.sti,ctrl.nmi h.free,
      masked,fields.vm,post.aet.trans h.aet,task,bp,lock,msr,off,rip⟩

theorem Retired.int1 (r : Retired w e sig k c i
      (normalExit (input e (raiseSignal (sig k) c))
        (UserFault.int1Exit (int1Input (input e (raiseSignal (sig k) c)) n ip) ip)))
    (atK : RunSecurity.At I w e sig b k c) (src : Source i c)
    (ctrl : UserInstr.Controls (fetchInput (input e (raiseSignal (sig k) c)))
      (UserFault.int1Exit (int1Input (input e (raiseSignal (sig k) c)) n ip) ip)) :
    let a := raiseSignal (sig k) c
    let s := input e a
    let t := normalExit s (UserFault.int1Exit (int1Input s n ip) ip)
    let d := (complete e a t).1
    Trap i d ∧ UserSaved d := by
  obtain ⟨trap,saved⟩ := (src.raise (sig k)).int1 e n ip
  exact ⟨r.trap atK src.slot src.memory (decoded_controls ctrl) (normal_mxcsr _ _) trap,
    r.saved atK saved⟩

end Kernel.Proofs.Direct.UserRun
