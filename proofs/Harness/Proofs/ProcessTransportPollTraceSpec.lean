import Harness.Proofs.ProcessTransportActiveSetup
import Harness.Proofs.ProcessServiceCallsStages
import Harness.Proofs.ProcessScrubHelperSpec
import Harness.Proofs.HighMainCertPathSpec
import Harness.Proofs.ProcessTransportPollResult

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView Kernel.Spec.PacketFilter
open Kernel.Spec.Platform
open _root_.Harness.Proofs.Headline.Transport (Socket Peer Reach)
open _root_.Harness.Proofs.ProcessScrub (HelperStep HelperCut)
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer JobChannel.Broker.Linked
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

def TracePollOnline : Prop :=
  ∀ {r : KernelRun} {k i t d j : Nat} {s : Slot.CPU} {vs : List CoreTransfer.Word}
    {cfg : FilterConfig} {z : Socket} {params : Peer},
    ServiceTrace.Run r k t → k ≤ i → i ≤ t → Boundary r i s → Reach cfg z →
    Launch.Machine.Frame s 0x75d (d+35) (pcAt j :: vs) → GlobalAccess s →
    SendRoute s cfg → SocketAt s z → PeerAt s params → z.phase = .online →
    (pcAt j).toNat < 0x100004c6e → SafeReturn (pcAt j) → ProtectedOffset j →
    Launch.Machine.srcEnd + 280 ≤ (stackPtr s).toNat →
    ServiceTrace.Through (HelperStep r k t) (HelperCut r) i t fun l =>
      i < l ∧ ∃ u z', Boundary r l u ∧ Reach cfg z' ∧ Poll.Online s u j vs cfg z z' ∧
        CleanLow r i l

def TracePollOpening : Prop :=
  ∀ {r : KernelRun} {k i t d : Nat} {s : Slot.CPU} {vs : List CoreTransfer.Word}
    {cfg : FilterConfig} {z : Socket},
    ServiceTrace.Run r k t → k ≤ i → i ≤ t → Boundary r i s → Reach cfg z →
    Launch.Machine.Frame s 0x75d (d+35) (pcAt 0x3b1 :: vs) → GlobalAccess s →
    SendRoute s cfg → SocketAt s z → z.phase = .sentSyn →
    (memLoad s.external Global.rcv_len 64).toNat ≤ 65536 →
    Launch.Machine.srcEnd + 280 ≤ (stackPtr s).toNat →
    ServiceTrace.Through (HelperStep r k t) (HelperCut r) i t fun l =>
      i < l ∧ ∃ u z', Boundary r l u ∧ Reach cfg z' ∧ Poll.Opening s u vs cfg z z' ∧
        CleanLow r i l

end JobChannel.HTTPS.Agent.ServiceElf.Transport
