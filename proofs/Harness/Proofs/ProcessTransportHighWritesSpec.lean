import Harness.Proofs.ProcessTransportHighSysSpec

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighSys

open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open _root_.Harness.Spec.Headline
open _root_.Harness.Spec.Runtime (large)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

structure Writes : Prop where
  quiet : ∀ {r : KernelRun} {k t i m : Nat},
    Horizon r k t → ViewAt r k t → User r.state (k+i) 0 → i ≤ m → k+m ≤ t →
    (∀ j, k+i ≤ j → j < k+m → Call large r.state 0 j → nr r.state j ≠ 1 ∧ nr r.state j ≠ 3) →
      Pipes.sent r k m .reply = Pipes.sent r k i .reply
  stopped : ∀ {r : KernelRun} {k t i : Nat} {p : Code.Port} {s : Slot.CPU} {xs : Bytes},
    Horizon r k t → ViewAt r k t → User r.state (k+i) 0 →
    Request p s → p.fd = 1 → Stopped r (k+i) t s →
    Resident s.external (gpr s 6) xs → (gpr s 2).toNat ≤ xs.length →
      ∃ out, Pipes.sent r k (t-k) .reply = Pipes.sent r k i .reply ++ out ∧ out <+: xs
  returned : ∀ {r : KernelRun} {k t i m : Nat} {p : Code.Port} {s b : Slot.CPU} {bs : Bytes},
    Horizon r k t → FirstUser r.state k → ViewAt r k t → User r.state (k+i) 0 →
    Request p s → p.fd = 1 → Returned r k (k+i) t (k+m) p s b bs →
      Pipes.sent r k m .reply = Pipes.sent r k i .reply ++ bs

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighSys
