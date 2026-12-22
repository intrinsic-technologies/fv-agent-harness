import Kernel.Proofs.UserRunSource
import Kernel.Proofs.UserRunDebug

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.UserRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.World Kernel.Spec.Execution
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1100000
set_option pp.structureInstances false

structure Thrown [inst : Bindings] (i : Fin 16) (s : BusCpu)
    (info : Exception_Info) (t : BusCpu) : Prop where
  ready : UserFault.Ready inst i t
  vector : UserFault.Hardware info.vector
  cause : info.vector = 1 → t.Execution_Debug_Cause ≠ .Debug_No_Exception
  concurrent : t.Concurrent_Exception.valid = false
  post : UserInstr.Post i (UserInstr.ramCpu s) t
  controls : UserInstr.Controls s t
  selector : t.CS.selector = s.CS.selector
  resume : ∀ u, (Handle_Exception info.vector info.linear_address info.error_code).run t =
      some (.ok (),u) → X86.Machine.step s = some (.next (faultExit s u))

def Raised (i : Fin 16) (e : PlatformEnv) (a : PlatformState)
    (info : Exception_Info) (t : BusCpu) : Prop :=
  letI : Bindings := bindAt e a
  Thrown i (input e a) info t ∧
    ∀ st m es, AgreeOn (UserInstr.ReadSet i) m a.cpu.external → UserInstr.StackSupport a.cpu.external m →
      ∃ u, Thrown i (UserInstr.perturb (input e a) st m es) info u ∧
        UserInstr.ReplayWith es t u a.cpu.external m

variable {i : Fin 16} {a : PlatformState} {e : PlatformEnv} {s t u : BusCpu}
  {info : Exception_Info} {m n : Ram} {es : Events}

omit [Kernel.Proofs.NetworkConfig] in
theorem debug_thrown [inst : Bindings] (h : UserFault.Ready inst i s)
    (d : Deferred s)
    (debug : (Check_Debug_Traps s.Branch_Taken).run (resetStepFields s) =
      (.error (.raised (.Exception_Info UserFault.debugInfo)),debugException s))
    (uart : s.external.writesRev = []) (stores : s.external.storesRev = []) :
    Thrown i s UserFault.debugInfo (debugException s) := by
  refine ⟨debugException_ready h,?_,?_,rfl,debugException_post s h.user uart stores,
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,fun _ => id,id⟩,rfl,
    fun _ handle => step_debug_fault d debug handle⟩
  · unfold UserFault.Hardware UserFault.debugInfo
    decide
  · intro _
    change Debug_Cause.Debug_Trap ≠ .Debug_No_Exception
    decide

omit [Kernel.Proofs.NetworkConfig] in
theorem DebugTrap.raised (debug : DebugTrap e a) (h : Source i a)
    (he : EnvValid c6iMetalLayout e) :
    Raised i e a UserFault.debugInfo (debugException (input e a)) := by
  letI : Bindings := bindAt e a
  have first := debug.actual
  have ready := h.ready he
  refine ⟨debug_thrown ready first.1 first.2 rfl rfl,?_⟩
  intro st m es view support
  have alt := debug.alternate st m es
  exact ⟨_,debug_thrown (ready.perturb st m es view support) alt.1 alt.2 rfl rfl,
    debugException_replay (input e a) st m es⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem fetch_thrown [inst : Bindings] (h : UserFault.Ready inst i s)
    (d : Deferred s)
    (debug : (Check_Debug_Traps s.Branch_Taken).run (resetStepFields s) = (.ok (),debugged s))
    (run : Fetch_And_Execute.run (fetchInput s) = some (.error (.raised (.Exception_Info info)),t))
    (out : UserInstr.StrongExit i (fetchInput s) (.error (.raised (.Exception_Info info))) t) :
    Thrown i s info t := by
  obtain ⟨post,codes⟩ := out
  cases post with
  | fault _ vector cause active stack descriptor f user cs concurrent controls =>
    have roles := codes (by trivial) user
    have ready := (fetchInput_ready h).after_fault f controls cs.flat user active stack
      descriptor cs.stack roles.code roles.data
    exact ⟨ready,vector,cause,concurrent,fetchInput_post f,
      ⟨controls.pat,controls.deft,controls.fixed,controls.base,controls.mask,
       controls.vmx,controls.backed,controls.nmi⟩,cs.selector,
      fun _ handle => step_fault d debug run handle⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem CanFetch.raised (pass : CanFetch e a) (h : Source i a)
    (he : EnvValid c6iMetalLayout e)
    (f : @Fetched (bindAt e a) i (fetchInput (input e a))
      (.error (.raised (.Exception_Info info))) t) :
    Raised i e a info t := by
  letI : Bindings := bindAt e a
  have first := pass.actual
  have ready := h.ready he
  refine ⟨fetch_thrown ready first.1 first.2 f.run f.post,?_⟩
  intro st m es view support
  have alt := pass.alternate st m es
  obtain ⟨u,run,pair,post⟩ := f.replay st m es view support
  rw [← fetchInput_perturb] at run post
  exact ⟨u,fetch_thrown (ready.perturb st m es view support) alt.1 alt.2 run post,pair⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem same_controls (pair : UserInstr.ReplayWith es t u m n) : SameControls t u := by
  rw [← pair.cpu]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Thrown.post_handler [inst : Bindings] (h : Thrown i s info t) (lam : Bool)
    (mask : s.RFLAGS.extractLsb' 9 1 = 0) :
    UserInstr.Post i (UserInstr.ramCpu s) (faultExit s (UserFault.faultExit t lam info h.vector)) :=
  fault_post s (UserFault.fault_post lam info h.vector h.post h.ready.user mask)

omit [Kernel.Proofs.NetworkConfig] in
theorem Thrown.controls_handler [inst : Bindings] (h : Thrown i s info t) (lam : Bool) :
    UserInstr.Controls s (faultExit s (UserFault.faultExit t lam info h.vector)) :=
  fault_controls s (UserFault.fault_controls lam info h.vector h.controls)

end Kernel.Proofs.Direct.UserRun
