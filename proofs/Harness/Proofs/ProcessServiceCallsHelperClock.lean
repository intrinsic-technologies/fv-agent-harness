import Harness.Proofs.ProcessServiceCallsClock
import Harness.Proofs.ProcessScrubHelperSpec

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.ServiceTrace
open _root_.Harness.Proofs.ProcessScrub (HelperStep HelperCut)
open JobChannel.Gate JobChannel.Startup JobChannel.CoreTransfer X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

def HelperClockThrough : Prop :=
  ∀ {r : KernelRun} {k t i ra : Nat} {s u a : Slot.CPU},
    Run r k t → CertClockCall s u a ra →
    Launch.Machine.srcEnd + 48 ≤ (stackPtr s).toNat →
    k ≤ i → i ≤ t → Boundary r i a →
    Through (HelperStep r k t) (HelperCut r) i t fun l =>
      i < l ∧ ∃ b v, Boundary r l b ∧
        (physicalEnv r k t).syscall a b ∧ Clock.Response a b v

end JobChannel.HTTPS.Agent.ServiceElf.Transport.ServiceTrace
