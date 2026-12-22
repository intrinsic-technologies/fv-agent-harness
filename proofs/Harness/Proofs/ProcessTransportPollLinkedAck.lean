import Harness.Proofs.ProcessTransportPollAckSetup
import Harness.Proofs.ProcessTransportCursorAck

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView Kernel.Spec.PacketFilter
open Kernel.Spec.Platform
open _root_.Harness.Spec.Headline (WireFromTls)
open _root_.Harness.Proofs.Headline.Transport
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {k n t d : Nat} {s root : Slot.CPU} {cfg : FilterConfig}
    {z : Socket} {peer : Peer} {vs : List CoreTransfer.Word}

structure AfterRetire (root s u : Slot.CPU) (cfg : FilterConfig) (z : Socket)
    (slots : Nat) (vs : List CoreTransfer.Word) : Prop where
  here : Here root u 0x9f4 slots vs
  saved : Kept s u
  writes : Writes s u (stackPtr root).toNat 280
  access : GlobalAccess u
  route : SendRoute u cfg
  socket : SocketAt u z
  peer : ∃ p, PeerAt u p
  state : memLoad u.external Global.state 32 = memLoad s.external Global.state 32
  packet : Payload (gpr u 10) (gpr u 13) (gpr u 15)

theorem linkedAck (h : Linked r k n t cfg z s) (p : Horizon r k t)
    (run : Simulates r k t) (view : ViewAt r k t) (dispatch : Dispatches r k t)
    (here : Here root s 0x9c8 (d+10) vs) (access : GlobalAccess s) (route : SendRoute s cfg)
    (sock : SocketAt s z) (online : z.phase = .online) (params : PeerAt s peer)
    (packet : PacketAt s) :
    WireFromTls r t ∨ ∃ m u ack, n ≤ m ∧ Linked r k m t cfg (onAck z ack) u ∧
      AfterRetire root s u cfg (onAck z ack) (d+10) vs ∧ InsideBio r (k+n) (k+m) := by
  obtain ⟨a,setup⟩ := beforeAck here access route sock h.reach params packet
  rcases h.walkBio p run setup.walk with done | ⟨j,nj,start,first⟩
  · exact .inl done
  obtain ⟨x,y,zs,frame⟩ := setup.here.frame
  let ack := UInt32.ofBitVec (dword a 7)
  rcases start.onAckQuiet (depth := d) p view run dispatch frame setup.access setup.socket
      online ack rfl with done | ⟨l,b,jl,link,back,mid⟩
  · exact .inl done
  have pos : Http.Cpu.At b 0x9e9 :=
    ⟨back.frame.mapped,back.frame.ready,back.frame.wide,back.frame.rip⟩
  have hb := setup.here.afterCall pos back.sp back.saved back.writes.change
  obtain ⟨u,path,keep,payload⟩ := hb.reload back.access (setup.packet.after back)
  rcases link.walkBio p run path.walk with done | ⟨m,lm,last,after⟩
  · exact .inl done
  have cu := hb.readOnly path (keep 4 (by decide)) (keep 5 (by decide))
  have depth := setup.here.depth
  have w : Writes a b (stackPtr a).toNat 80 := Writes.ack back.writes (by omega)
  have same : SameTransport b u := by intro x _; rw [path.mem]
  have kept : Kept b u := fun r hr => keep r
    ((show ∀ i ∈ preserved, i ∉ ([0,10,11] : List Reg) by decide) r hr)
  obtain ⟨pp,remote⟩ := setup.peer
  have through := back.writes.change.then (Binary.Change.still path.mem)
  refine .inr ⟨m,u,ack,by omega,last,⟨cu,thenKept setup.saved (thenKept back.saved kept),
    (setup.writes.join (w.grow (by omega) (by omega))).join (.still path.mem),
    back.access.same path.mem,setup.route.keep through (by decide),
    back.socket.preserve back.reach.tracked.valid.1 same,
    ⟨pp,(back.writes.peer remote).preserve same⟩,?_,payload⟩,first.join (mid.join after)⟩
  rw [path.mem,back.writes.load Global.state 32 (by decide),setup.state]

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll
