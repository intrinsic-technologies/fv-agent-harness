import Kernel.Proofs.IngressRunOrigin
import Kernel.Proofs.IngressRunBacking
import Kernel.Proofs.IngressLive

namespace Kernel.Proofs.Direct.RunIngress
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

variable {w : InitialWorld} {e : PlatformEnv} {rx : Rx} {sig : SignalSchedule}
  {b c x y : PlatformState} {k n : Nat} {t u : BusCpu} {o : StepObs}
  {I : Invariant} {J : Strengthening}

structure Stage (J : Strengthening) (w : InitialWorld) (e : PlatformEnv)
    (rx : Rx) (sig : SignalSchedule) (b : PlatformState) (k : Nat)
    (x y : PlatformState) : Prop where
  history : ProducerHistory e rx sig b k
  backing : SameBacking y.cpu.external x.cpu.external
  control : Together x y ∨ J w e rx sig b k x y

theorem Stage.start : Stage J w e rx sig b 0 b b :=
  ⟨.start,fun _ => Iff.rfl,.inl (.refl _)⟩

variable [Kernel.Proofs.NetworkConfig]

omit [Kernel.Proofs.NetworkConfig] in
theorem Twin.backed (twin : Twin x y t u)
    (same : SameBacking y.cpu.external x.cpu.external) (pre : PrivateBacked t.external.ram) :
    PrivateBacked u.external.ram := by
  intro a ha
  have old := pre a ha
  rcases twin.mem a with eq | ⟨l,r⟩
  · rw [← eq]
    exact old
  · rw [r]
    rw [l] at old
    exact (same a).mpr old

theorem Context.stageTwin (h : Context I (Stage J) w e rx sig b k x y)
    (same : Together x y)
    (left : BusStep e (raiseSignal (sig k) x) t)
    (right : BusStep (withRx e rx) (raiseSignal (sig k) y) u)
    (rel : Twin x y t u) (back : PrivateBacked t.external.ram) :
    Effects (Stage J) w e rx sig b k x y t u := by
  have rightBack := rel.backed h.pair.extra.backing back
  have after := h.together same left right rel
  have history := h.recordProducer h.pair.extra.history
  have fx := h.effectsOfTwin (J := Stage J) same h.pair.extra.backing left rel
  have bytes := h.deviceStep (u := u) left
    (h.ioRelated left (fun a _ => rel.presence h.pair.extra.backing a) (fun a _ _ => rel.mem a))
    (fun a _ => rel.mem a)
  have post := h.pair.ram.step h.left.covered h.left.actual left.retire
    (replay_complete left) (replay_complete right) bytes.2
  apply fx
  refine ⟨history,?_,.inl after⟩
  intro a
  by_cases ha : Excluded a
  · exact iff_of_true (rightBack.complete right a ha) (back.complete left a ha)
  · rw [post.1 a ha]

theorem Context.stageUniform (h : Context I (Stage J) w e rx sig b k x y)
    (same : Together x y)
    (step : InterruptReplay.Uniform e (raiseSignal (sig k) x) t)
    (right : BusStep (withRx e rx) (raiseSignal (sig k) y) u)
    (back : PrivateBacked t.external.ram) :
    Effects (Stage J) w e rx sig b k x y t u := by
  obtain ⟨v,run,rel⟩ := h.pair.twin same step
  have eq := RunSecurity.bus_unique run right
  subst v
  exact h.stageTwin same step.1 right rel back

end Kernel.Proofs.Direct.RunIngress
