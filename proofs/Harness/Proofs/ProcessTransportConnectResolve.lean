import Harness.Proofs.ProcessTransportConnectPaths
import Harness.Proofs.ProcessTransportPollInterface

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1700000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec.Guarantees Kernel.Spec.PacketFilter
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

theorem PollPath.resolve {r : KernelRun} {k t : Nat} {cfg : FilterConfig}
    {result : Prop} (h : PollPath r k t cfg result)
    (opening : Poll.OpeningCall r k t cfg) (online : Poll.OnlineCall r k t cfg) :
    WireFromTls r t ∨ result := by
  induction h with
  | cut done => exact .inl done
  | returned out => exact .inr out
  | opening link frame wait syn _ ih =>
    rcases opening (d := 0) link frame wait.access wait.route wait.socket syn wait.size with
      done|⟨m,u,z',lt,last,resp,q⟩
    · exact .inl done
    exact ih lt last resp q
  | online link frame wait _ ih =>
    obtain ⟨peer,atPeer⟩ := wait.peer
    rcases online (d := 0) (j := 0xbe6) link frame wait.access wait.route wait.socket
        atPeer wait.phase (by decide) (by decide) with done|⟨m,u,z',lt,last,resp,q⟩
    · exact .inl done
    exact ih lt last resp q.toNoSend

end JobChannel.HTTPS.Agent.ServiceElf.Transport
