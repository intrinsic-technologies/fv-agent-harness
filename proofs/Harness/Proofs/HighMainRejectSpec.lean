import Harness.Proofs.ProcessTransportCursorWalk
import Harness.Proofs.ServiceMainReject
import Harness.Proofs.HighMainSpec

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Http.Cpu
open _root_.Harness.Spec.Headline
open _root_.Harness.Proofs.Headline.Transport (Socket)
open AppWalk (config)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

def RejectStart : Prop :=
  ∀ {root s : Slot.CPU} {key : Option Bytes}, Code.Rejected root s key →
    ∃ o t, CertWalk s t ∧ Code.Failure.Sending root s o t 0x4bfb ∧
      Code.Port.failure.used t = 0

def InvalidStart : Prop :=
  ∀ {root s : Slot.CPU} {key : Option Bytes} {book : History.State},
    Code.Context root s key book → At s 0x4bfd →
    ∃ o t, CertWalk s t ∧ Code.Failure.Sending root s o t 0x4c02 ∧
      Code.Port.failure.used t = 0

def FailureBack : Prop :=
  ∀ {root origin o s : Slot.CPU} {ret : Nat},
    Code.Failure.Caller root origin o s ret → At s 0x4c68 →
    ∃ t, CertWalk s t ∧ Code.Cleaning root t 1

def Leave : Prop :=
  ∀ {root s : Slot.CPU} {rc : Nat}, Code.Cleaning root s rc →
    ∃ t, CertWalk s t ∧ Code.Exit t rc

def Cleanup : Prop :=
  ∀ {r : KernelRun} {k n t : Nat} {z : Socket} {root s : Slot.CPU} {rc : Nat},
    Run r k t → Linked r k n t (config r k) z s →
    Code.Cleaning root s rc → WireFromTls r t

def Invalid : Prop :=
  ∀ {r : KernelRun} {k n t : Nat} {z : Socket} {root s : Slot.CPU} {book : History.State},
    Run r k t → Linked r k n t (config r k) z s →
    Code.Context root s (Main.bootKey r k) book → At s 0x4bfd → WireFromTls r t

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain
