import Harness.Proofs.LibFootAbove
import Harness.Proofs.ProcessTransportActiveSetup
import Harness.Proofs.ProcessServiceCallsStages
import Harness.Proofs.ProcessScrubHelperSpec
import Harness.Proofs.HighMainCertPathSpec
import Harness.Proofs.ProcessTransportSend
import Harness.Proofs.ProcessTransportPush
import Harness.Proofs.ProcessTransportPushSkip

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport

open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView Kernel.Spec.PacketFilter
open Kernel.Spec.Platform
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Proofs.ProcessScrub (Regular AtCall HelperStep HelperCut)
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer JobChannel.Broker.Linked
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

def TraceSendSegment : Prop :=
  ∀ {r : KernelRun} {k i t d j : Nat} {s : Slot.CPU} {vs : List CoreTransfer.Word}
    {cfg : FilterConfig} {z : Socket} {act : _root_.Harness.Proofs.Headline.Transport.Action}
    {stamp : JobChannel.Network.TCP.Stamp} {bs : JobChannel.Bytes},
    ServiceTrace.Run r k t → k ≤ i → i ≤ t → Boundary r i s → Reach cfg z →
    Launch.Machine.Frame s 0x3f4 (d+19) (pcAt j :: vs) →
    GlobalAccess s → SendRoute s cfg → StampAt s stamp → SendArgs s stamp bs →
    Segment cfg z act (JobChannel.Network.TCP.packet cfg stamp bs) →
    (pcAt j).toNat < 0x100004c6e → SafeReturn (pcAt j) → ProtectedOffset j →
    Launch.Machine.srcEnd + 152 ≤ (stackPtr s).toNat →
    ServiceTrace.Through (HelperStep r k t) (HelperCut r) i t fun l =>
      i < l ∧ ∃ u, ∃ ok : Bool, Boundary r l u ∧
        Reach cfg (if ok then _root_.Harness.Proofs.Headline.Transport.step cfg z act else z) ∧
        SendResult s u j vs cfg ok ∧ CleanLow r i l ∧
        LibFoot.Above r i l (stackPtr s).toNat

def TracePushIdle : Prop :=
  ∀ {r : KernelRun} {k i t d j : Nat} {s : Slot.CPU} {vs : List CoreTransfer.Word}
    {cfg : FilterConfig} {z : Socket},
    ServiceTrace.Run r k t → k ≤ i → i ≤ t → Boundary r i s → Reach cfg z →
    Launch.Machine.Frame s 0xceb (d+5) (pcAt j :: vs) → DataReadable s netState 4 →
    (memLoad s.external netState 32 ≠ 2 ∧ memLoad s.external netState 32 ≠ 3) →
    (pcAt j).toNat < 0x100004c6e → SafeReturn (pcAt j) → ProtectedOffset j →
    Launch.Machine.srcEnd + 40 ≤ (stackPtr s).toNat →
    ServiceTrace.Through (HelperStep r k t) (HelperCut r) i t fun l =>
      i < l ∧ ∃ u, Boundary r l u ∧ Reach cfg z ∧
        Launch.Machine.Frame u j 0 vs ∧ Kept s u ∧
        stackPtr u = stackPtr s + 8 ∧ gpr u 0 = 0 ∧
        Binary.Change s u ((stackPtr s).toNat-40) (stackPtr s).toNat ∧ CleanLow r i l ∧
        LibFoot.Above r i l (stackPtr s).toNat

def TracePushOnline : Prop :=
  ∀ {r : KernelRun} {k i t d j : Nat} {s : Slot.CPU} {vs : List CoreTransfer.Word}
    {cfg : FilterConfig} {z : Socket} {params : Peer},
    ServiceTrace.Run r k t → k ≤ i → i ≤ t → Boundary r i s → Reach cfg z →
    Launch.Machine.Frame s 0xceb (d+25) (pcAt j :: vs) → GlobalAccess s →
    SendRoute s cfg → SocketAt s z → PeerAt s params → z.phase = .online →
    (pcAt j).toNat < 0x100004c6e → SafeReturn (pcAt j) → ProtectedOffset j →
    Launch.Machine.srcEnd + 200 ≤ (stackPtr s).toNat →
    ServiceTrace.Through (HelperStep r k t) (HelperCut r) i t fun l =>
      i < l ∧ ∃ u z', Boundary r l u ∧ Reach cfg z' ∧ Push.Online s u j vs cfg z z' ∧ CleanLow r i l ∧
        LibFoot.Above r i l (stackPtr s).toNat

end JobChannel.HTTPS.Agent.ServiceElf.Transport
