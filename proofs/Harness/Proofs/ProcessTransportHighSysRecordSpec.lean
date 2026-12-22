import Harness.Proofs.ProcessTransportHighSysSpec
import Harness.Spec.Agent.Pipes

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighSys
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open _root_.Harness.Spec.Runtime (large)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

def WriteRecord : Prop :=
  ∀ {r : KernelRun} {k n i m : Nat} {p : Code.Port} {s b : Slot.CPU} {bs : Bytes},
    Horizon r k (k+n) → FirstUser r.state k → ViewAt r k (k+n) →
    Request p s → p.fd = 1 → Returned r k (k+i) (k+n) (k+m) p s b bs →
    ∃ who, PipeHistory who large r.state k (k+n) ∧ ∃ j,
      Retries r (k+i) j s ∧ Resumed r j (k+m) ∧
      ((bs = [] ∧ ∀ u < k+m, ∀ xs, Commit r.state k u (Pipes.index .reply) true xs →
          who u ≠ (0,j)) ∨
        ∃ u, j < u ∧ u < k+m ∧ Commit r.state k u (Pipes.index .reply) true bs ∧
          who u = (0,j))

def PendingWrite : Prop :=
  ∀ {r : KernelRun} {k start j u : Nat} {p : Code.Port} {s : Slot.CPU} {xs offered : Bytes},
    Request p s → p.fd = 1 → Retries r start j s →
    Issuer large r.state k u (Pipes.index .reply) true xs 0 j →
    Resident s.external (gpr s 6) offered → (gpr s 2).toNat ≤ offered.length →
    xs <+: offered

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighSys
