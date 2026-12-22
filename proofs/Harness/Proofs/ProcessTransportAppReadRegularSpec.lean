import Harness.Proofs.ProcessTransportAppReadRoute
import Harness.Proofs.ProcessServiceCallsStages
import Harness.Proofs.ProcessTransportActiveSetup
import Harness.Proofs.ServiceStringPostHistory

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppRead
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec.PacketFilter
open _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Proofs.ProcessScrub (Regular AtCall)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

def RegularWalk : Prop :=
  ∀ {r : KernelRun} {k i t : Nat} {cfg : FilterConfig} {z : Socket} {peer : Peer}
      {s : Slot.CPU},
    ServiceTrace.Run r k t → k ≤ i → i ≤ t → Boundary r i s →
    Reach cfg z → z.phase = .online → Recv.NetworkAt s cfg z peer →
    Main.bootKey r k ≠ none → Secure.Point s 0x178d 11 [pcAt 0x2368] →
    gpr s 7 = Secure.inBuf → gpr s 6 = 16384 → WritableRange s Secure.inBuf 16384 →
    Secure.globalEnd + 5216 ≤ (stackPtr s).toNat → (stackPtr s).toNat ≤ 0x103ff0000 →
    ActiveSetup r k i → PostHistory r k i →
    ServiceTrace.Through (Regular r k t) (fun j => ¬ AtCall r j) i t fun l =>
      i < l ∧ ∃ y q v bs, Boundary r l v ∧ Reach cfg y ∧ y.phase = .online ∧
        Recv.NetworkAt v cfg y q ∧ y.prior = z.prior ∧ Result s v bs ∧
        NoReset r k i l ∧ PostHistory r k l

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppRead
