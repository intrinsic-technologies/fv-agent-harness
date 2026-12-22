import Harness.Proofs.ProcessTransportBioWire
import Harness.Proofs.ProcessTransportRecvBoundary
import Harness.Proofs.ProcessTransportCursorStart

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Bio
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Spec.ServiceSecurity (slotCpu)
open Kernel.Spec.PacketFilter (FilterConfig)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

attribute [local irreducible] _root_.Harness.Spec.Runtime.Run.state

variable {r : KernelRun} {k n t : Nat} {root entry : Slot.CPU}
    {cfg : FilterConfig} {z : Socket} {peer : Peer} {bs rest : Bytes}

structure Arrival (r : KernelRun) (k n t : Nat) (cfg : FilterConfig)
    (z : Socket) (root : Slot.CPU) (bs : Bytes) : Prop where
  data : Offered root bs
  access : GlobalAccess root
  online : z.phase = .online
  link : Linked r k n t cfg (offer z bs) root

theorem Arrival.send (h : Arrival r k n t cfg z root bs)
    (sock : SocketAt root z) (remote : PeerAt root peer) (route : SendRoute root cfg)
    (matchBytes : z.q.pending ++ bs = bs ++ rest)
    (p : Horizon r k t) (run : Simulates r k t)
    (view : ViewAt r k t)
    (push : Callee r k t cfg 0xceb 0xc9f) (poll : Callee r k t cfg 0x75d 0xcbb) :
    Answered (physicalEnv r k t) r k n t cfg (offer z bs) root bs rest := by
  have pending : Pending cfg (offer z bs) bs rest 0 :=
    ⟨h.link.reach,h.online,h.link.reach.tracked.valid.1,Nat.zero_le _,by
      rw [List.drop_zero]
      exact matchBytes⟩
  exact h.data.wire ⟨pending,h.access,sock.observed bs,remote,route,h.data.data⟩
    h.link p run view push poll

theorem Arrival.stopped (h : Arrival r k n t cfg z root bs) (dead : Dead root)
    (p : Horizon r k t) (run : Simulates r k t)
    (view : ViewAt r k t) :
    WireFromTls r t ∨ ∃ j u, n < j ∧ Linked r k j t cfg (offer z bs) u ∧
      NoSend r (k+n) (k+j) ∧ Stopped root u ∧ SameTransport root u := by
  rcases h.data.deadWire h.access dead h.link p run view with done | ⟨j,u,lt,next,q,stop⟩
  · exact .inl done
  have room : Binary.floor ≤ (stackPtr root).toNat - 72 := by
    have := stackBound h.data.frame
    omega
  exact .inr ⟨j,u,lt,next,q,stop,.above stop.delta (Nat.le_trans (by decide) room)⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Bio
