import Harness.Proofs.ProcessTransportRecvModel

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Recv
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open _root_.Harness.Proofs.Headline.Transport
open Kernel.Spec.PacketFilter
local notation "Fr" => Launch.Machine.Frame

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
    {s t : X86.State σ} {n : Nat} {vs : List Word}
    {z : Socket} {p : Peer} {cfg : FilterConfig}

def Apart (s : X86.State σ) (vs : List Word) : Prop :=
  (gpr s 14).toNat + (gpr s 15).toNat ≤ floor ∨
    (stackPtr s).toNat + 8*vs.length ≤ (gpr s 14).toNat

theorem ToDrain.frame (d : ToDrain s t) (h : Fr s 0xe56 n vs) (away : Apart s vs) :
    Fr t 0xe8b n vs := by
  have sp : stackPtr t = stackPtr s := d.kept 4 (by decide)
  refine ⟨d.point.mapped,h.wide,d.point.ready,d.point.ip,?_⟩
  rcases away with below | above
  · have low := h.bank.free.low
    exact h.bank.next sp d.changed (by omega)
  · exact ⟨by rw [sp]; exact h.bank.free.move d.changed,
      by rw [sp]; exact Mover.upperBelow d.changed h.bank.used above⟩

theorem Drained.frame (d : Drained s t) (h : Fr s 0xe8b n vs) : Fr t 0xea4 n vs := by
  have sp : stackPtr t = stackPtr s := d.kept 4 (by decide)
  exact ⟨d.point.mapped,h.wide,d.point.ready,d.point.ip,
    h.bank.next sp d.changed (Nat.le_trans (by decide) h.bank.free.low)⟩

structure NetworkAt (s : X86.State σ) (cfg : FilterConfig) (z : Socket) (p : Peer) : Prop where
  sock : SocketAt s z
  peer : PeerAt s p
  route : SendRoute s cfg
  access : GlobalAccess s

theorem NetworkAt.above {lo hi : Nat} (h : NetworkAt s cfg z p) (reach : Reach cfg z)
    (d : Binary.Change s t lo hi) (low : 0x100060130 ≤ lo) :
    NetworkAt t cfg z p := by
  have same := SameTransport.above d (Nat.le_trans (by decide) low)
  exact ⟨h.sock.preserve reach.tracked.valid.1 same,h.peer.preserve same,
    h.route.keep d (Nat.le_trans (by decide) low),h.access.keep d⟩

theorem Drained.network (d : Drained s t) (h : NetworkAt s cfg z p)
    (reach : Reach cfg z) (len : gpr s 0 = memLoad s.external Global.rcv_len 64)
    (used : (gpr s 3).toNat ≤ (gpr s 0).toNat) :
    ∃ q, NetworkAt t cfg z q :=
  ⟨_,d.socketAt reach h.sock,d.peerAt h.peer len used,h.route.keep d.changed (by decide),
    h.access.keep d.changed⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Recv
