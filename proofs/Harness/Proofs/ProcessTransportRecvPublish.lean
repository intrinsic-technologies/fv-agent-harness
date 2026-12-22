import Harness.Proofs.ProcessTransportSend
import Harness.Proofs.ProcessTransportRecvUpdate
import Harness.Proofs.ProcessTransportRecvPhysical

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Spec.Headline (WireFromTls)
open Kernel.Spec.PacketFilter (FilterConfig)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {k t : Nat} {cfg : FilterConfig}

theorem Horizon.receiveCallsOfPoll (cut : Horizon r k t) (sim : Simulates r k t)
    (view : ViewAt r k t) (ret : SendReturns r t)
    (poll : ∀ {n : Nat} {s : Slot.CPU} {z : Socket} {p : Peer} {vs : List CoreTransfer.Word},
      Linked r k n t cfg z s → Launch.Machine.Frame s 0x75d 35 (pcAt 0xe31 :: vs) →
      GlobalAccess s → SendRoute s cfg → SocketAt s z → PeerAt s p → z.phase = .online →
      WireFromTls r t ∨ ∃ m u z', n < m ∧ Linked r k m t cfg z' u ∧
        Poll.Online s u 0xe31 vs cfg z z' ∧ InsideBio r (k+n) (k+m)) :
    Recv.NetworkCalls r k t cfg := by
  constructor
  · intro n s z p vs link frame net online _
    rcases poll link frame net.access net.route net.sock
        net.peer online with done | ⟨m,u,y,lt,last,result,quiet⟩
    · exact .inl done
    · exact .inr ⟨m,u,y,Nat.le_of_lt lt,last,result,quiet.toNoSend⟩
  · intro n s z p vs link frame net online args stamp seg
    exact Recv.Updated.returned link net online
      (link.sendSegment (d := 16) cut sim view (cut.dispatches view) ret frame net.access net.route stamp args
        seg (by decide) (by decide))

end JobChannel.HTTPS.Agent.ServiceElf.Transport
