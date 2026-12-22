import Kernel.Proofs.AssemblySliceLoopNmi
import Kernel.Proofs.AssemblySliceAdmin
import Kernel.Proofs.KeyHandoffInteriorRoute

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Assembly.Slice
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open SlotModel.SysTransition (IssuedCall)
open KeyHandoff (KernelPath UserNext OtherUsers OutsideRequest)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {k n : Nat} {i : Fin 16} {ip : Addr}

def FreshGetpid (i : Fin 16) (x : PlatformState) : Prop :=
  regRax x.cpu = 31 ∧ ∃ entry sp, FreshPeer i x entry sp

structure RemainingCases : Prop where
  decode : ∀ {w e sig b k x i}, Here w e sig b k x → LaterUser w e sig b k x i →
    UserRun.Remaining i e (raiseSignal (sig k) x) → UserRun.Step w e sig b k x i
  syscall : ∀ {w e sig b k i n ip}, Here w e sig b (k+1) (traceWith e sig b (k+1)) →
    LaterUser w e sig b k (traceWith e sig b k) i →
    UserRun.UserEdge w e sig b i k (traceWith e sig b k)
      (traceWith e sig b (k+1)) (obsWith e sig b k) →
    IssuedCall w e sig b k i n ip → ¬ FreshGetpid i (traceWith e sig b k) →
    Move Recurring w e sig b (k+1) (traceWith e sig b (k+1)) ∧
      KernelPath e sig (k+1) (traceWith e sig b (k+1))
  fault : ∀ {w e sig b k x i y o}, Here w e sig b (k+1) y →
    LaterUser w e sig b k x i → traceWith e sig b k = x →
    UserRun.Transition w e sig b k x i y o → UserRun.UserEdge w e sig b i k x y o →
    UserRun.AtTrap w sig (k+1) i y → Move Recurring w e sig b (k+1) y ∧ KernelPath e sig (k+1) y

theorem RemainingCases.call (rest : RemainingCases)
    (here : Here w e sig b (k+1) (traceWith e sig b (k+1)))
    (src : LaterUser w e sig b k x i) (eq : traceWith e sig b k = x)
    (log : UserRun.UserEdge w e sig b i k x (traceWith e sig b (k+1)) (obsWith e sig b k))
    (call : IssuedCall w e sig b k i n ip) :
    Move Recurring w e sig b (k+1) (traceWith e sig b (k+1)) ∧
    KernelPath e sig (k+1) (traceWith e sig b (k+1)) := by
  subst x
  by_cases hit : FreshGetpid i (traceWith e sig b k)
  · obtain ⟨nr,entry,sp,peer⟩ := hit
    have key : KeyHandoff.FreshSource i (traceWith e sig b k) entry sp :=
      ⟨peer.owned,peer.run,peer.context,peer.ipLow,peer.spLow⟩
    exact ⟨reentryMove here (src.reenter here log call nr peer),key.pid call nr⟩
  exact rest.syscall here src log call hit

theorem RemainingCases.cases (rest : RemainingCases) : Cases :=
  ⟨rest.decode,fun p src eq log call => (rest.call p src eq log call).1,
    fun p src eq tr log fault => (rest.fault p src eq tr log fault).1⟩

theorem Later.atSlot {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b x : PlatformState} {k : Nat} {i : Fin 16}
    (h : Later w e sig b k x) (cpl : x.cpu.CPL = 3)
    (active : c6iMetalLayout.activeSlotOfCR3 x.cpu.CR3 = some i) : LaterUser w e sig b k x i := by
  cases h with
  | user src =>
    have eq := Option.some.inj (active.symm.trans src.user.cpu.ready.slot.active)
    subst i
    exact src
  | issued _ _ _ call =>
    have bad := call.call.landed.core.priv.symm.trans cpl
    contradiction
  | trap _ _ _ _ fault =>
    have bad := fault.trap.cpl.symm.trans cpl
    contradiction
  | handler _ _ trip =>
    have bad := trip.landing.1.symm.trans cpl
    contradiction

theorem RemainingCases.next (rest : RemainingCases)
    (p : Here w e sig b k x) (src : LaterUser w e sig b k x i) :
    UserNext w e sig b k x i := by
  have step : UserRun.Step w e sig b k x i :=
    (src.user.cpu.stepCases p src.user.system.tables).elim id (rest.decode p src)
  refine ⟨step.checked.attempt,?_⟩
  intro cov
  rcases step.outcome with gap | ⟨y,o,tr⟩
  · have eq := p.atIndex
    subst x
    exact (cov k (Nat.lt_succ_self _) gap).elim
  obtain ⟨_,atY,obs⟩ := tr.edge.actual p.atIndex p.covered
  subst y o
  have log := tr.userEdge p step.checked src.user.system.device.boundary
  rcases tr.route with (cpu | fault | ⟨_,_,issue⟩) | ⟨_,_,trip⟩
  · exact Resume.PrefixPlan.here cpu.ready.slot.user.cpl
  · have mid := hereNext p tr.edge log.run log.control (.trap src.user p.atIndex tr fault)
    exact (rest.fault mid src p.atIndex tr log fault).2
  · have call := src.user.issuedAt p tr issue
    have mid := hereNext p tr.edge log.run log.control (.syscall src.user p.atIndex call)
    exact (rest.call mid src p.atIndex log call).2
  · have atK := UserRun.at_prefix p
    exact Resume.PrefixPlan.step trip.trip.leave
      (KeyHandoff.nmi_user_leave trip (atK.cfg.symm ▸ (Direct.entry atK.boot).dma)
        (atK.cfg.symm ▸ (Direct.entry atK.boot).bar)) trip.post.slot.user.cpl

theorem RemainingCases.users (rest : RemainingCases) : OtherUsers (Following Later) := by
  intro w e sig b k x i out
  apply rest.next out.here (i := i)
  have active := out.user.cpu.ready.slot.active
  rcases out.origin with ⟨first,_⟩ | later
  · have eq := Option.some.inj (active.symm.trans first.1.cpu.ready.slot.active)
    subst i
    exact afterFirst first out.here.boot
  exact (followingLater later out.here.boot).atSlot out.user.cpu.ready.slot.user.cpl active

theorem RemainingCases.runAndKey (rest : RemainingCases)
    (admin : ∀ {w e b}, Booted pin w e b → ∀ sig, AdminPath w e sig b) :
    InductiveRun Assembly.ExecutionInvariant ∧ Kernel.Proofs.Checked.selectedStartupPageConfinement := by
  have d := rest.cases.driver fun hb sig => (adminStartup hb (admin hb sig)).toPrefix
  exact ⟨d.run,KeyHandoff.OtherUsers.startupPageConfinement rest.users d (keyStartup admin)⟩

end Kernel.Proofs.Direct.Assembly.Slice
