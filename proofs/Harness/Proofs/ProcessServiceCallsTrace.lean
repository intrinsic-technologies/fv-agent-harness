import Harness.Proofs.ProcessTransportCursorForms

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.ServiceTrace
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open _root_.Harness.Spec.Runtime (large)
open _root_.Harness.Proofs.ProcessSlotTransport (CodeAt)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

def During (P : Nat → Prop) (i l : Nat) : Prop :=
  ∀ j, i ≤ j → j < l → P j

def Segment (P : Nat → Prop) (i t : Nat) (Q : Nat → Prop) : Prop :=
  During P i t ∨ ∃ l, i ≤ l ∧ l ≤ t ∧ During P i l ∧ Q l

def Retry (r : KernelRun) (s : Slot.CPU) (j : Nat) : Prop :=
  User r.state j 0 →
    Boundary r j s ∧ ¬ Call large r.state 0 j ∧ ¬ User r.state (j+1) 0 ∧
      ((∃ u, ServiceStep s u) ∨ CodeAt s [15,5])

def Advance : Prop :=
  ∀ {r : KernelRun} {k i t : Nat} {s u : Slot.CPU},
    Horizon r k t → ViewAt r k t → ExecutesForms r t → ServiceStep s u →
    k ≤ i → i ≤ t → Boundary r i s →
      Segment (Retry r s) i t fun j => j < t ∧ Boundary r j s ∧ Boundary r (j+1) u

end JobChannel.HTTPS.Agent.ServiceElf.Transport.ServiceTrace

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.ServiceTrace
open Kernel.Spec.Guarantees.ProcessView
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

def Through (P B : Nat → Prop) (i t : Nat) (Q : Nat → Prop) : Prop :=
  (During P i t ∧ B t) ∨ ∃ l, i ≤ l ∧ l ≤ t ∧ During P i l ∧ Q l

def AdvanceThrough : Prop :=
  ∀ {r : KernelRun} {k i t : Nat} {s u : Slot.CPU},
    Horizon r k t → ViewAt r k t → ExecutesForms r t → ServiceStep s u →
    k ≤ i → i ≤ t → Boundary r i s →
      Through (Retry r s) (fun j => User r.state j 0 → Boundary r j s) i t
        fun j => j < t ∧ Boundary r j s ∧ Boundary r (j+1) u

end JobChannel.HTTPS.Agent.ServiceElf.Transport.ServiceTrace
