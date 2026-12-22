import Kernel.Proofs.RunIngress
import Kernel.Proofs.IngressRunDecision

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunIngress
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.PacketFilter
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable {w : InitialWorld} {e : PlatformEnv} {rx : Rx} {sig : SignalSchedule}
  {b x y : PlatformState} {k j l p : Nat} {I : Invariant} {J : Strengthening}
  {f g : ByteArray}

abbrev nextProducer (d : Ena.Device) : Nat :=
  (d.rx.map Ena.IoQueue.head).getD 0 + d.ctrl.pendingRx.toList.length + d.ctrl.rxBacklog.length

omit [Kernel.Proofs.NetworkConfig] in
theorem nextProducer_nonHash (d : Ena.Device) : nextProducer d.nonHash = nextProducer d := by
  unfold nextProducer Ena.Device.nonHash
  dsimp only
  rw [List.length_map]
  cases d.ctrl.pendingRx <;> rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem nextProducer_eq {a c : NicState} (same : ingressNic a = ingressNic c) :
    nextProducer a.dev = nextProducer c.dev := by
  rw [← nextProducer_nonHash a.dev,← nextProducer_nonHash c.dev]
  exact congrArg (fun n : NicState => nextProducer n.dev) same

abbrev produced (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState) (i : Nat) :=
  nextProducer (traceWith e sig b i).nic.dev

def ProducerHistory (e : PlatformEnv) (rx : Rx) (sig : SignalSchedule)
    (b : PlatformState) (k : Nat) : Prop :=
  ∀ i < k, produced e sig b i = produced (withRx e rx) sig b i

omit [Kernel.Proofs.NetworkConfig] in
theorem ProducerHistory.start : ProducerHistory e rx sig b 0 :=
  fun _ hi => (Nat.not_lt_zero _ hi).elim

theorem Context.recordProducer (h : Context I J w e rx sig b k x y)
    (past : ProducerHistory e rx sig b k) : ProducerHistory e rx sig b (k+1) := by
  intro i hi
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | lt
  · unfold produced
    rw [h.left.actual,h.right.actual]
    exact nextProducer_eq h.pair.nic
  · exact past _ lt

structure Allocation (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (k p j : Nat) : Prop where
  past : j < k
  before : produced e sig b j ≤ p
  later : ∀ i, j < i → i ≤ k → p < produced e sig b i

omit [Kernel.Proofs.NetworkConfig] in
theorem ProducerHistory.common (hist : ProducerHistory e rx sig b k)
    (left : Allocation e sig b k p j) (right : Allocation (withRx e rx) sig b k p l) :
    j = l := by
  apply Nat.le_antisymm
  · apply Nat.le_of_not_lt
    intro lt
    have over := right.later j lt (Nat.le_of_lt left.past)
    rw [← hist j left.past] at over
    exact Nat.not_lt.mpr left.before over
  · apply Nat.le_of_not_lt
    intro lt
    have over := left.later l lt (Nat.le_of_lt right.past)
    rw [hist l right.past] at over
    exact Nat.not_lt.mpr right.before over

def FullOrigin (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (k p : Nat) (f : ByteArray) : Prop :=
  ∃ j, Allocation e sig b k p j ∧ e.rxFrames j = some f

omit [Kernel.Proofs.NetworkConfig] in
theorem ProducerHistory.origin (hist : ProducerHistory e rx sig b k)
    (left : FullOrigin e sig b k p f) (right : FullOrigin (withRx e rx) sig b k p g) :
    ∃ j, e.rxFrames j = some f ∧ rx j = some g := by
  obtain ⟨j,hj,a⟩ := left
  obtain ⟨l,hl,c⟩ := right
  have eq := hist.common hj hl
  subst l
  exact ⟨j,a,c⟩

open IngressFilter (decision run)

theorem Context.rxDecision (h : Context I J w e rx sig b k x y)
    (hist : ProducerHistory e rx sig b k)
    (complete : Bool) (size : f.size = g.size)
    (left : complete = true → FullOrigin e sig b k p f)
    (right : complete = true → FullOrigin (withRx e rx) sig b k p g) :
    let cfg := effectiveCfg pin w.deviceMac
    (run cfg f).2 = (run cfg g).2 ∧
    decision complete (run cfg f).1 = decision complete (run cfg g).1 ∧
    (decision complete (run cfg f).1 ≠ 0 → f = g ∧ accept w f = true) :=
  IngressFilter.paired_decision h.handling complete size
    (fun whole => hist.origin (left whole) (right whole))

end Kernel.Proofs.Direct.RunIngress
