import Kernel.Proofs.AssemblyStartup
import Kernel.Proofs.UserRunCaller
import Kernel.Proofs.RegistryPCAssembly
import Kernel.Proofs.RunServiceRegistration
import Kernel.Proofs.ScheduleRunNext
import Kernel.Proofs.UserRunFirst

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotModel.Schedule (owner modeAddr)
open scoped X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

structure FirstSlots (x : PlatformState) : Prop where
  owned : owner x.cpu.external = 0
  restored : memLoad x.cpu.external (modeAddr 0) 32 = 0
  peer : ∃ ip sp : Addr, RoleLoader.Context x.cpu.external 1 ip sp ∧
    ip.toNat < 2^47 ∧ sp.toNat < 2^47

structure FirstStop (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (k : Nat) (x : PlatformState) : Prop where
  first : Registry.FirstState (traceWith e sig b) k
  slots : FirstSlots x
  landing : ∃ (up : Bool) (ip sp : Addr),
    Registry.Returned w e sig b up ip sp (SysTransition.sanitize 2) k x ∧
    (if up then RunService.Managed e sig b 0 k x else RunService.Unused e sig b k x)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {j k : Nat}

theorem FirstStop.registration (h : FirstStop w e sig b k x) :
    RunService.Registration e sig b k x := by
  obtain ⟨up,_,_,_,d⟩ := h.landing
  cases up with
  | false => exact .inl d
  | true => exact RunService.Managed.registration d

theorem FirstSlots.through (h : FirstSlots x)
    (src : UserRun.AtUser w sig k 0 x)
    (path : Span e sig (UserRun.UserEdge w e sig b 0) k x j y) : FirstSlots y := by
  refine ⟨(UserRun.UserEdge.fpuOwner path src).trans h.owned,?_,?_⟩
  · exact (UserRun.UserEdge.mode path src 0).trans h.restored
  · obtain ⟨ip,sp,ctx,low,stack⟩ := h.peer
    exact ⟨ip,sp,UserRun.UserEdge.savedContext path src ctx,low,stack⟩

theorem FirstStop.atIssue (h : Assembly.Chosen FirstStop w e sig b k x)
    (path : Span e sig (UserRun.UserEdge w e sig b 0) k x j y) :
    FirstSlots y ∧ ProcessRun.field y 0 ProcessRun.lm.procPidOff = 1 ∧
      ProcessRun.field y 1 ProcessRun.lm.procStateOff = 1 := by
  obtain ⟨_,_,_,out,_⟩ := h.2.landing
  exact ⟨h.2.slots.through h.1.cpu path,
    UserRun.UserEdge.firstTasks path h.1.cpu h.2.first out.state⟩

theorem FirstStop.prefixAt (boot : Assembly.Startup FirstStop w e sig b) (k : Nat) :
    (∃ j ≤ k, Kernel.Proofs.Checked.FirstUser (traceWith e sig b) j ∧
      Span e sig (Assembly.Tick w e sig b) 0 b j (traceWith e sig b j) ∧
      Assembly.Chosen FirstStop w e sig b j (traceWith e sig b j)) ∨
    (RunNmi.During e sig b 0 b 0 (Assembly.Chosen FirstStop w e sig b) k ∧
      CoveredPrefix e sig b (k+1) ∧
      Span e sig (Assembly.Tick w e sig b) 0 b (k+1) (traceWith e sig b (k+1))) := by
  obtain ⟨l,_,hi,exit,cov,path,checks⟩ :=
    boot.traceBound (b₀ := b) rfl covered_zero (Nat.zero_le (k+1))
  have kernel : ∀ t < l, (traceWith e sig b t).cpu.CPL ≠ 3 := by
    intro t lt
    rw [(checks t (Nat.zero_le _) lt).2.kernel]
    decide
  rcases Nat.lt_or_eq_of_le hi with early | rfl
  · have done := exit.resolve_left (Nat.ne_of_lt early)
    exact .inl ⟨l,Nat.le_of_lt_succ early,⟨done.1.cpu.ready.slot.user.cpl,kernel⟩,path,done⟩
  refine .inr ⟨⟨rfl,Nat.zero_le _,?_⟩,cov,path⟩
  intro t _ le done
  exact kernel t (Nat.lt_succ_of_le le) done.1.cpu.ready.slot.user.cpl

end Kernel.Proofs.Direct.RunGuardCold
