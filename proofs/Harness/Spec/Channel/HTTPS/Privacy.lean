import Harness.Spec.Channel.HTTPS.Disclosure
import Harness.Spec.Channel.DirectPrivacy

/-! The TLS implementation and the validity of the public network simulation
are separate obligations. Neither hiding message sizes and timing nor any
particular TLS advantage is asserted. -/
set_option autoImplicit false
namespace JobChannel.HTTPS.Disclosure
open JobChannel.Direct (counted distance triangle)
open JobChannel.Padded.Online (gap)

/-- A fragment of ciphertext or public handshake traffic at the socket. -/
structure Pulse where
  event : Shape
  wire : List ByteArray

/-- The sample can include the public environment, coins of the client and
server, and the private launch credential, with the same law on each side. -/
structure Engine (ρ α : Type) where
  State : Type
  init : ρ → State
  step : State → α → State × List ByteArray

variable {ρ α : Type}

def Engine.feed (e : Engine ρ α) (observe : α → Shape) (s : e.State) :
    List α → List Pulse
  | [] => []
  | a :: xs =>
    let y := e.step s a
    ⟨observe a,y.2⟩ :: e.feed observe y.1 xs

theorem Engine.length (e : Engine ρ α) (observe : α → Shape) (s : e.State) (xs : List α) :
    (e.feed observe s xs).length = xs.length := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => exact congrArg Nat.succ (ih _)

abbrev Source (ρ : Type) := ρ → List Input
abbrev Channel (ρ : Type) := ρ → List Pulse
abbrev Test := List Pulse → Bool

def real (tls : Engine ρ Input) (job : Source ρ) : Channel ρ :=
  fun z => tls.feed shape (tls.init z) (job z)

def ideal (sim : Engine ρ Shape) (job : Source ρ) : Channel ρ :=
  fun z => sim.feed id (sim.init z) ((job z).map shape)

def cost (samples : List ρ) (tls : Engine ρ Input) (sim : Engine ρ Shape)
    (job : Source ρ) (test : Test) :=
  distance samples (test ∘ real tls job) (test ∘ ideal sim job)

def difference (left right : Source ρ) (z : ρ) :=
  decide ((left z).map shape ≠ (right z).map shape)

theorem simulate (samples : List ρ) (sim : Engine ρ Shape)
    (left right : Source ρ) (test : Test) :
    distance samples (test ∘ ideal sim left) (test ∘ ideal sim right) ≤
      counted samples (difference left right) := by
  apply JobChannel.Direct.switch
  intro z
  by_cases eq : (left z).map shape = (right z).map shape
  · left
    simp only [Function.comp,ideal,eq]
  · exact .inr (decide_eq_true eq)

/-- Counts on a finite sample, with multiplicity. Divide by the common
sample size for rates. -/
theorem reduction (samples : List ρ) (tls : Engine ρ Input) (sim : Engine ρ Shape)
    (left right : Source ρ) (test : Test) :
    distance samples (test ∘ real tls left) (test ∘ real tls right) ≤
      cost samples tls sim left test + cost samples tls sim right test +
        counted samples (difference left right) := by
  have a := triangle samples (test ∘ real tls left) (test ∘ ideal sim left) (test ∘ real tls right)
  have b := triangle samples (test ∘ ideal sim left) (test ∘ ideal sim right) (test ∘ real tls right)
  have c := simulate samples sim left right test
  unfold cost
  unfold distance gap at *
  omega

theorem matched (samples : List ρ) (tls : Engine ρ Input) (sim : Engine ρ Shape)
    (left right : Source ρ) (test : Test)
    (equal : ∀ z ∈ samples, (left z).map shape = (right z).map shape) :
    distance samples (test ∘ real tls left) (test ∘ real tls right) ≤
      cost samples tls sim left test + cost samples tls sim right test := by
  have none : samples.filter (difference left right) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro z mem
    obtain ⟨inList,ne⟩ := List.mem_filter.mp mem
    exact (of_decide_eq_true ne) (equal z inList)
  simpa only [counted,none,List.length_nil,Nat.add_zero] using
    reduction samples tls sim left right test

end JobChannel.HTTPS.Disclosure
