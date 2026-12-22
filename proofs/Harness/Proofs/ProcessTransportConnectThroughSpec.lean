import Harness.Proofs.ProcessTransportActiveSetup
import Harness.Proofs.ProcessServiceCallsStages
import Harness.Proofs.ProcessTransportConnectWait
import Harness.Proofs.ServiceSecureSequence

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Proofs.ProcessScrub (Regular AtCall)
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer JobChannel.Network.Fixture
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

def ConfigureThrough : Prop :=
  ∀ {r : KernelRun} {k i t : Nat} {z : Socket} {s : Slot.CPU},
    ServiceTrace.Run r k t → k ≤ i → i ≤ t → Boundary r i s →
    Reach (AppWalk.config r k) z → Secure.Setup.State s 0x1519 →
    Resident s.external Secure.accessAddr (mac (AppWalk.config r k).nicMac) →
    SocketAt s z → z.phase = .idle → stackPtr s = 0x103fef930 →
    ServiceTrace.Through (Regular r k t) (fun j => ¬ AtCall r j) i t fun l =>
      ∃ y u, Boundary r l u ∧ Reach (AppWalk.config r k) y ∧
        Secure.Setup.Saved s u ∧ Secure.Setup.State u 0x1568 ∧ stackPtr u = 0x103fef930 ∧
        y.streams = z.streams ++ [[]] ∧ y.q.pending = [] ∧
        (gpr u 0 = 0xffffffff ∨
          (gpr u 0 = 0 ∧ CloseWait u (AppWalk.config r k) y ∧ memLoad u.external Global.state 32 = 2)) ∧
        NoReset r k i l ∧ CleanLow r i l

end JobChannel.HTTPS.Agent.ServiceElf.Transport
