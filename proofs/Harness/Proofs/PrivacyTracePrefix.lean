import Harness.Proofs.PublicDriverExecution
import Harness.Spec.Channel.HTTPS.Approval
import Harness.Proofs.SpecSupport.Agent.Privacy

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace JobChannel.HTTPS.Agent.Privacy
open Disclosure Device Kernel.Spec.Platform
open JobChannel.Direct (counted distance)
variable {ρ σ : Type} {tls : Engine ρ Disclosure.Input} {d : Driver σ} {z : ρ} {n k : Nat}

variable {x : Sample}

theorem feed_take {α : Type} (engine : Engine ρ α) (f : α → Shape) (state : engine.State)
    (xs : List α) (k : Nat) : engine.feed f state (xs.take k) = (engine.feed f state xs).take k := by
  induction xs generalizing state k with
  | nil => simp [Engine.feed]
  | cons a xs ih =>
    cases k with
    | zero => rfl
    | succ k => exact congrArg (Pulse.mk (f a) (engine.step state a).2 :: ·) (ih _ _)

theorem pulses_take (tls : Engine ρ Disclosure.Input) (z : ρ) (xs : List Disclosure.Input) (k : Nat) :
    pulses tls z (xs.take k) = (pulses tls z xs).take k :=
  feed_take tls _ _ _ _

theorem Projects.permitted (h : Projects d tls z x n) (k : Nat) : Approved (x.tape.take k) := by
  obtain ⟨cfg,peer,s,ok⟩ := h.policy
  obtain ⟨t,authorized,_⟩ := ok.restrict (List.take_prefix k _)
  exact ⟨cfg,peer,t,authorized⟩

theorem Projects.replay (h : Projects d tls z x n) (kernel : Kernel) :
    d.render (pulses tls z (x.tape.take n)) = observations x.run n := by
  rw [pulses_take]
  exact h.machine.prefix kernel (by simpa only [pulses,Engine.length] using h.horizon)

theorem Projects.early {y : Sample} (kernel : Kernel)
    (a : Projects d tls z x n) (b : Projects d tls z y n)
    (eq : x.tape.take n = y.tape.take n) : observations x.run n = observations y.run n := by
  rw [← a.replay kernel,← b.replay kernel,eq]

end JobChannel.HTTPS.Agent.Privacy
