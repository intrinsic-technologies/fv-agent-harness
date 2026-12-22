import Harness.Proofs.ProcessScrubTrace
import Harness.Proofs.ProcessScrubWalk
import Harness.Proofs.ProcessTlsEntrySpObservation
import Harness.Proofs.ProcessServiceCallsTrace

set_option autoImplicit false
namespace Harness.Proofs.ProcessScrub
open Harness.Spec.Headline Harness.Spec.ServiceSlot Harness.Spec.ServiceSecurity
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ServiceElf
open JobChannel.HTTPS.Agent.ServiceElf.Transport
open Kernel.Spec.Machine
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

def Regular (r : KernelRun) (k t j : Nat) : Prop :=
  Step r k t j ∧
    (serviceArrival r j ServiceSite.erase = true → gpr (r.state (j+1)).cpu 7 ≠ access)

def CertQuiet : Prop :=
  ∀ {r : KernelRun} {j : Nat} {s u : Slot.CPU}, Boundary r j s → CertStep s u → ¬ AtCall r j

def ServiceQuiet : Prop :=
  ∀ {r : KernelRun} {j : Nat} {s u : Slot.CPU}, Boundary r j s → ServiceStep s u →
    s.RIP.toNat < 0x100004c6e → ¬ AtCall r j

def ServiceThrough : Prop :=
  ∀ {r : KernelRun} {k i t : Nat} {s u : Slot.CPU},
    Horizon r k t → ViewAt r k t → ExecutesForms r t → ServiceStep s u →
    ProtectedTarget u → ProtectedWrite s u → s.RIP.toNat < 0x100004c6e →
    k ≤ i → i ≤ t → Boundary r i s →
    (∀ {j}, Boundary r (j+1) u → TlsEntrySp.Observation r j) →
      ServiceTrace.Through (Regular r k t) (fun j => ¬ AtCall r j) i t
        fun l => i < l ∧ Boundary r l u

def ServiceCallThrough : Prop :=
  ∀ {r : KernelRun} {k i t : Nat} {s u : Slot.CPU},
    Horizon r k t → ViewAt r k t → ExecutesForms r t → ServiceStep s u →
    ProtectedTarget u → ProtectedWrite s u → s.RIP.toNat < 0x100004c6e →
    k ≤ i → i ≤ t → Boundary r i s →
    (∀ {j}, Boundary r j s → Boundary r (j+1) u → TlsEntrySp.Observation r j) →
      ServiceTrace.Through (Regular r k t) (fun j => ¬ AtCall r j) i t
        fun l => ∃ j, i ≤ j ∧ j+1 = l ∧ Boundary r j s ∧ Boundary r l u

def ProtectedThrough : Prop :=
  ∀ {r : KernelRun} {k i t : Nat} {s u : Slot.CPU},
    Horizon r k t → ViewAt r k t → ExecutesForms r t → ProtectedWalk s u →
    k ≤ i → i ≤ t → Boundary r i s →
    (∀ {j}, Boundary r (j+1) u → TlsEntrySp.Observation r j) →
      ServiceTrace.Through (Regular r k t) (fun j => ¬ AtCall r j) i t
        fun l => Boundary r l u

def WipeEntry (r : KernelRun) (i : Nat) (entry : Slot.CPU) : Prop :=
  serviceArrival r i ServiceSite.erase = true ∧ Boundary r (i+1) entry ∧
    gpr entry 7 = access

inductive GuardedErase : Slot.CPU → Slot.CPU → Prop
  | nil (s) : GuardedErase s s
  | cons {s u v : Slot.CPU} (step : CertStep s u) (target : ProtectedTarget u)
      (effect : ProtectedWrite s u ∨
        ∃ n < accessSize, JobChannel.Broker.Linked.Binary.PutByte s u 0x18db (bump access n) 0)
      (tail : GuardedErase u v) : GuardedErase s v

def EraseThrough : Prop :=
  ∀ {r : KernelRun} {k i t : Nat} {s u : Slot.CPU},
    Horizon r k t → ViewAt r k t → ExecutesForms r t → GuardedErase s u →
    k ≤ i → i < t → WipeEntry r i s →
    (∀ {j}, Boundary r (j+1) u → TlsEntrySp.Observation r j) →
      ServiceTrace.Through (Regular r k t) (fun j => ¬ AtCall r j) (i+1) t
        fun l => Boundary r l u

end Harness.Proofs.ProcessScrub
