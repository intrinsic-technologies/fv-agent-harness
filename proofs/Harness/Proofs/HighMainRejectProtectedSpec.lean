import Harness.Proofs.HighMainRejectEraseSpec
import Harness.Proofs.ProcessScrubCleanWalk
import Harness.Proofs.HighMainCertPathSpec
import Harness.Proofs.ProcessScrubEvidence
import Harness.Proofs.ServiceMainReject

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open Http.Cpu
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

def ProtectedQuitFailure : Prop :=
  ∀ {s : Slot.CPU}, At s 0x4c02 →
    ∃ t, ProtectedPath s t 0x4bd3 ∧ gpr t = setReg (gpr s) 13 1

def KeepsScratch (s u : Slot.CPU) : Prop :=
  _root_.Harness.Proofs.ProcessScrub.Scratch s → _root_.Harness.Proofs.ProcessScrub.Scratch u

def AccessWipe (s u : Slot.CPU) : Prop :=
  ∃ a b c, ProtectedWalk s a ∧ CertStep a b ∧ ProtectedWrite a b ∧
    At b 0x18cc ∧ gpr b 7 = Code.access ∧ EraseWalk Code.access Code.accessSize b c ∧
    ProtectedWalk c u ∧ KeepsScratch s a ∧ KeepsScratch a c ∧ KeepsScratch c u

def ProtectedLeave : Prop :=
  ∀ {root s : Slot.CPU} {rc : Nat}, Code.Cleaning root s rc →
    ∃ t, AccessWipe s t ∧ Code.Exit t rc

def ProtectedFailureBack : Prop :=
  ∀ {root origin o s : Slot.CPU} {ret : Nat},
    Code.Failure.Caller root origin o s ret → At s 0x4c68 →
    ∃ t, ProtectedWalk s t ∧ Code.Cleaning root t 1 ∧ KeepsScratch s t

def ProtectedFailureStart : Prop :=
  ∀ {root s o : Slot.CPU} {key : Option Bytes} {book : History.State} {ret : Nat},
    Code.Context root s key book → Code.Invoke s o 0x4c0f ret 5 → Keep s o [4] →
    ((ret = 0x4bfb ∧ gpr s 13 = 1) ∨ ret = 0x4c02) →
    ∃ t, AccessWipe o t ∧ Code.Failure.Sending root s o t ret ∧ Code.Port.failure.used t = 0

def ProtectedPostErases : Prop :=
  ∀ {s : Slot.CPU}, CleanupReady s → ∃ v u, AfterErases s v u ∧ CleanProtectedWalk s u

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain
