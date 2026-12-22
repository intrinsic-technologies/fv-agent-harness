import Harness.Proofs.ProcessServiceCallsBoundary
import Harness.Proofs.ProcessServiceCallsStages

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.ServiceTrace
open _root_.Harness.Proofs.ProcessScrub (Regular AtCall)
open JobChannel.Gate JobChannel.Startup JobChannel.CoreTransfer X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

def ClockThrough : Prop :=
  ∀ {r : KernelRun} {k t i ra : Nat} {s u a : Slot.CPU},
    Run r k t → CertClockCall s u a ra →
    Launch.Machine.srcEnd + 48 ≤ (stackPtr s).toNat →
    k ≤ i → i ≤ t → Boundary r i a →
    Through (Regular r k t) (fun j => ¬ AtCall r j) i t fun l =>
      i < l ∧ ∃ b v, Boundary r l b ∧
        (physicalEnv r k t).syscall a b ∧ Clock.Response a b v

def ClockAt : Prop :=
  ∀ {r : KernelRun} {k t i ra : Nat} {s u a : Slot.CPU},
    Run r k t → ClockCall s u a ra →
    Launch.Machine.srcEnd + 48 ≤ (stackPtr s).toNat →
    k ≤ i → i ≤ t → Boundary r i a →
    Through (Regular r k t) (fun j => ¬ AtCall r j) i t fun l =>
      i < l ∧ ∃ b v, Boundary r l b ∧
        (physicalEnv r k t).syscall a b ∧ Clock.Response a b v

end JobChannel.HTTPS.Agent.ServiceElf.Transport.ServiceTrace
