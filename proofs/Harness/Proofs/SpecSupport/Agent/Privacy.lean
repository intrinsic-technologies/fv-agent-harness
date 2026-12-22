import Harness.Spec.Agent.Service
import Harness.Proofs.SpecSupport.Platform.Charged

noncomputable section

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent

namespace Privacy
open Disclosure Device Kernel.Spec.Platform

structure Sample where
  run : KernelRun
  tape : List Disclosure.Input

def pulses {ρ : Type} (tls : Engine ρ Disclosure.Input) (z : ρ) (xs : List Disclosure.Input) :=
  tls.feed shape (tls.init z) xs

def Approved (xs : List Disclosure.Input) := ∃ cfg peer s, Release cfg peer s xs

structure Projects {ρ σ : Type} (d : Driver σ) (tls : Engine ρ Disclosure.Input) (z : ρ)
    (x : Sample) (n : Nat) : Prop where
  horizon : n ≤ x.tape.length
  policy : Approved x.tape
  machine : Controlled d x.run (pulses tls z x.tape)

abbrev Experiment (ρ : Type) := ρ → Sample
abbrev Observer := List StepObs → Bool

def source {ρ : Type} (x : Experiment ρ) (n : Nat) : Source ρ := fun z => (x z).tape.take n
def external {ρ : Type} (x : Experiment ρ) (n : Nat) (z : ρ) := observations (x z).run n
def watch {σ : Type} (d : Driver σ) (test : Observer) : Test := test ∘ d.render

def Complete {ρ σ : Type} (d : Driver σ) (tls : Engine ρ Disclosure.Input)
    (coins : List ρ) (n : Nat) (x : Experiment ρ) :=
  ∀ z ∈ coins, Projects d tls z (x z) n

def Authorized {ρ : Type} (coins : List ρ) (xs : Source ρ) :=
  ∀ z ∈ coins, Approved (xs z)

end Privacy

open Disclosure Device Harness.Spec.Runtime

def Session.sample (x : Session) : Privacy.Sample := ⟨x.run,x.tape⟩

structure Trial {ρ σ : Type} (d : Driver σ) (tls : Engine ρ AppInput) (z : ρ) (x : Session) : Prop
    extends Boundary x where
  localDriver : Controlled d x.run (Privacy.pulses tls z x.tape)

structure Prefix {ρ σ : Type} (d : Driver σ) (tls : Engine ρ AppInput) (z : ρ)
    (x : Session) (n : Nat) : Prop where
  history : ∃ book, Release x.app.settings x.trace.receipts book (x.tape.take n) ∧
    book.log <+: (x.app.book x.steps).log ∧ book.replies <+: (x.app.book x.steps).replies
  publicView : d.render (Privacy.pulses tls z (x.tape.take n)) = observations x.run n
  network : ∀ i < n, NetworkStep x.run i
  charged : Accounted x.run n

def Sampled {ρ σ : Type} (d : Driver σ) (tls : Engine ρ AppInput) (coins : List ρ) (n : Nat)
    (f : ρ → Session) := ∀ z ∈ coins, n ≤ (f z).clock ∧ Trial d tls z (f z)

def inputs {ρ : Type} (f : ρ → Session) (n : Nat) : Source ρ := fun z => (f z).tape.take n
def view {ρ : Type} (f : ρ → Session) (n : Nat) (z : ρ) := observations (f z).run n

end JobChannel.HTTPS.Agent
