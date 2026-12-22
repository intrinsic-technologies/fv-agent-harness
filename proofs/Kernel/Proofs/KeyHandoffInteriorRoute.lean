import Kernel.Proofs.KeyHandoffInteriorSlice
import Kernel.Proofs.RunGuardOrigin

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.KeyHandoff
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Checked.Execution Kernel.Spec.PageTable
open scoped X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y a : PlatformState} {i : Fin 16} {j k n : Nat} {o : StepObs} {ip : Addr}
  {P : Check} {R Z : Resume.Post}

open RunGuardCold (Route EnteredCall RequestAt RequestBytes RequestNumber FirstStop)
variable {later : Invariant}

theorem entered_path (h : EnteredCall w e sig b j ip) :
    KernelPath e sig (j+1) (traceWith e sig b (j+1)) := by
  obtain ⟨_,_,start,prior⟩ := h.origin.prior
  obtain ⟨_,_,peer⟩ := fresh_at_issue start prior
  exact peer.pid h.issued h.number

def UserNext (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (k : Nat) (x : PlatformState) (i : Fin 16) : Prop :=
  UserRun.Attempt w e sig k x i ∧
    (CoveredPrefix e sig b (k+1) → KernelPath e sig (k+1) (traceWith e sig b (k+1)))

theorem request_next (p : Assembly.Here w e sig b k x) (h : RequestAt w e sig b k x)
    (code : RequestBytes x ∨ RequestNumber x) : UserNext w e sig b k x 0 := by
  have atK := UserRun.at_prefix p
  have src := h.user.cpu
  by_cases take : UserRun.TakeNmi (input e (raiseSignal (sig k) x))
  · obtain ⟨d,z,ev,r,trip⟩ := RunNmi.atUserTrip src atK take
    refine ⟨.inr ⟨_,trip.retired⟩,fun _ => ?_⟩
    rw [(trip.trip.enter.actual p.atIndex p.covered).2.1]
    exact Resume.PrefixPlan.step trip.trip.leave
      (nmi_user_leave trip (atK.cfg.symm ▸ (entry atK.boot).dma)
        (atK.cfg.symm ▸ (entry atK.boot).bar)) trip.post.slot.user.cpl
  have pass : UserRun.CanFetch e (raiseSignal (sig k) x) := by
    apply RunNmi.canFetch (src.ready.toSource.raise _) take
    rcases sig k with _ | (_ | _) <;> exact h.single
  have device := h.user.system.device.boundary
  rcases code with ⟨a0,a1,a2,a3,a4,_⟩ | ⟨nr,b0,b1⟩
  · obtain ⟨_,log,user,_⟩ := src.mappedPid p pass device a0 a1 a2 a3 a4
    exact ⟨(log.user src.ready.slot.user.cpl).1.attempt,
      fun _ => Resume.PrefixPlan.here user.ready.slot.user.cpl⟩
  · obtain ⟨tr,log,call⟩ := src.mappedSyscall p pass
      ⟨src.ready.slot.root,h.user.current,h.user.runnable⟩ h.user.system.roles device b0 b1
    refine ⟨(log.user src.ready.slot.user.cpl).1.attempt,fun _ => ?_⟩
    have actual := p.atIndex
    subst x
    exact entered_path ⟨h,nr,call,tr,log,h.device.after p src tr log⟩

structure OutsideRequest (later : Invariant) (w : InitialWorld) (e : PlatformEnv)
    (sig : SignalSchedule) (b : PlatformState) (k : Nat) (x : PlatformState) (i : Fin 16) : Prop where
  atK : RunSecurity.At Assembly.ExecutionInvariant w e sig b k x
  here : Assembly.Here w e sig b k x
  user : Assembly.User w e sig b k x i
  origin : (Assembly.Chosen FirstStop w e sig b k x ∧ ¬ RequestBytes x) ∨ later w e sig b k x

theorem route_cases (driver : Assembly.Driver (Route later))
    (atK : RunSecurity.At Assembly.ExecutionInvariant w e sig b k x) (src : Assembly.User w e sig b k x i) :
    UserNext w e sig b k x i ∨ OutsideRequest later w e sig b k x i := by
  obtain ⟨here,route,_⟩ := driver.userAt atK src.cpu.ready.slot.user.cpl
  have selected : RequestAt w e sig b k x → RequestBytes x ∨ RequestNumber x →
      UserNext w e sig b k x i := by
    intro h code
    have same := Option.some.inj (src.cpu.ready.slot.active.symm.trans h.user.cpu.ready.slot.active)
    subst i
    exact request_next here h code
  cases route with
  | paging pg =>
    have zero := pg.atCold.reached.hb.core.priv
    have bad := zero.symm.trans src.cpu.ready.slot.user.cpl
    contradiction
  | first start =>
    by_cases code : RequestBytes x
    · exact .inl (selected (.start start) (.inl code))
    · exact .inr ⟨atK,here,src,.inl ⟨start,code⟩⟩
  | running h code => exact .inl (selected h code)
  | handler _ _ _ trip =>
    have bad := trip.landing.1.symm.trans src.cpu.ready.slot.user.cpl
    contradiction
  | issued h =>
    have bad := h.issued.call.landed.core.priv.symm.trans src.cpu.ready.slot.user.cpl
    contradiction
  | next h => exact .inr ⟨atK,here,src,.inr h⟩

def OtherUsers (later : Invariant) : Prop :=
  ∀ {w e sig b k x i}, OutsideRequest later w e sig b k x i → UserNext w e sig b k x i

theorem OtherUsers.user (rest : OtherUsers later) (driver : Assembly.Driver (Route later))
    (h : RunSecurity.At Assembly.ExecutionInvariant w e sig b k x) (src : Assembly.User w e sig b k x i) :
    UserNext w e sig b k x i :=
  (route_cases driver h src).elim id rest

theorem OtherUsers.interior (rest : OtherUsers later) (driver : Assembly.Driver (Route later)) :
    Interior :=
  Interior.ofUser driver.run fun h src => (rest.user driver h src).2

theorem OtherUsers.attempts (rest : OtherUsers later) (driver : Assembly.Driver (Route later)) :
    RemainingAttempts :=
  fun h src _ => (rest.user driver h src).1

theorem OtherUsers.startupPageConfinement (rest : OtherUsers later) (driver : Assembly.Driver (Route later))
    (boot : Startup) : Kernel.Proofs.Checked.selectedStartupPageConfinement :=
  assembly driver.run boot (rest.attempts driver) (rest.interior driver)

end Kernel.Proofs.Direct.KeyHandoff
