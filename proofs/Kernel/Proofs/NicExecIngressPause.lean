import Kernel.Proofs.AssemblySliceEnd
import Kernel.Proofs.IngressRunSliceInterval
import Kernel.Proofs.IngressRunMacPrefix

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunIngress
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Spec.PageTable Assembly Assembly.Slice
open RunGuardCold (FirstStop adminPath)
open SlotModel.SysTransition (IssuedCall PidVisit PidFresh)
open SlotModel.Schedule (successor)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 340000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {rx : Rx}
  {b x y z a : PlatformState} {k j l m n : Nat} {i : Fin 16} {entry sp ip : Addr}
  {o r : StepObs} {up : Bool}

open RunNmi (UserPauses Resumed pauseThrough)
open RunService (Registration)

structure Compared (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (t : Nat) (c d : PlatformState) (obs : StepObs) : Prop where
  compare : ∀ {rx y}, Context Assembly.ExecutionInvariant Assembly.IngressCondition w e rx sig b t c y →
    PrivateBacked c.cpu.external → AtTick w e rx sig b t c y
  backed : Edge e sig t c d obs → PrivateBacked c.cpu.external → PrivateBacked d.cpu.external

theorem Compared.replay
    (tick : ∀ {rx y}, Context Assembly.ExecutionInvariant Assembly.IngressCondition w e rx sig b k x y →
      PrivateBacked x.cpu.external → AtTick w e rx sig b k x y)
    (rep : MacLog.Replays e (raiseSignal (sig k) x)) :
    Compared w e sig b k x z o :=
  ⟨tick,fun edge pre p hp => SlotModel.HighCert.replayPresent edge rep p (pre p hp)⟩

theorem Compared.user (step : UserRun.UserEdge w e sig b i k x z o)
    (ring : x.cpu.CPL = 3) : Compared w e sig b k x z o := by
  have checked := (step.user ring).1
  refine ⟨?_,?_⟩
  · intro rx y ctx pre
    have hit := checked.ingress ctx pre
    exact ⟨fun _ => hit.1,hit.2⟩
  intro edge pre
  obtain ⟨t,bus,state,_⟩ := retired_iff.mp edge
  rw [state]
  exact (userBacked (checked.attempt.retired bus) pre (checked.kind t bus)).complete bus

theorem Compared.leave (trip : RunNmi.UserRoundTrip i w e sig k x a z o r) :
    Compared w e sig b (k+1) a z r := by
  refine Compared.replay ?_ trip.leaveReplays
  intro rx y ctx pre
  have step := UserRun.UserEdge.leave (b := b) trip
  exact ⟨fun ring => ((step.user ring).1.ingress ctx pre).1,
    fun _ _ left right => ctx.userLeaveEffects pre trip left right⟩

theorem comparedPauses (path : UserPauses i w e sig k x j z)
    (cur : Here w e sig b k x) (u : User w e sig b k x i) (reg : Registration e sig b k x) :
    Span e sig (Compared w e sig b) k x j z := by
  induction path with
  | nil => exact .zero _ _
  | cons p _ ih =>
    obtain ⟨_,_,mid⟩ := u.firstNmi cur p
    obtain ⟨post,after,_,_⟩ := p.resumeRegistered mid u cur.atIndex reg
    have first := UserRun.UserEdge.enter p cur u.cpu u.system.device.boundary
    have both := p.trip.detour (P := Compared w e sig b)
      (Compared.user first u.cpu.ready.slot.user.cpl) (Compared.leave p)
    exact both.span.trans (ih (p.resumedHere mid post) post after)

theorem comparedPrefix (cur : Here w e sig b k x)
    (u : User w e sig b k x i) (reg : Registration e sig b k x) :
    Resume.PrefixPlan e sig (Compared w e sig b) k x
      (fun l c => UserPauses i w e sig k x l c ∧ Resumed i w e sig b l c ∧
        User w e sig b l c i ∧ Here w e sig b l c ∧ Registration e sig b l c) := by
  intro n lo
  obtain ⟨m,c,bound,path,stop⟩ := pauseThrough cur u.cpu lo
  obtain ⟨post,here,after,_⟩ := path.registeredSpan cur u reg
  have span := comparedPauses path cur u reg
  rcases stop with done | ⟨d,z,a,s,p,rfl | rfl⟩
  · exact .inl ⟨_,c,span,bound,path,done,post,here,after⟩
  · exact .inr ⟨c,span⟩
  · have enter := UserRun.UserEdge.enter p here post.cpu post.system.device.boundary
    exact .inr ⟨d,span.snoc p.trip.enter (Compared.user enter post.cpu.ready.slot.user.cpl)⟩

end Kernel.Proofs.Direct.RunIngress
