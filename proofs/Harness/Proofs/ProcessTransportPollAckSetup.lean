import Harness.Proofs.ProcessTransportPollFinPost
import Harness.Proofs.ProcessTransportPollReload
import Harness.Proofs.ProcessTransportPollWindow
import Harness.Proofs.ProcessTransportPollMemory

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu Global
open _root_.Harness.Proofs.Headline.Transport
open Kernel.Spec.PacketFilter (FilterConfig)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t root : X86.State σ} {cfg : FilterConfig} {z : Socket} {peer : Peer}
    {n : Nat} {vs : List Word}

structure BeforeAck (root s t : X86.State σ) (cfg : FilterConfig) (z : Socket)
    (n : Nat) (vs : List Word) : Prop where
  here : Here root t 0x9e4 n vs
  walk : CertWalk s t
  saved : Kept s t
  writes : Writes s t (stackPtr root).toNat 280
  access : GlobalAccess t
  route : SendRoute t cfg
  socket : SocketAt t z
  peer : ∃ p, PeerAt t p
  state : memLoad t.external Global.state 32 = memLoad s.external Global.state 32
  packet : SavedPacket t

theorem beforeAck [Separate σ] (h : Here root s 0x9c8 n vs)
    (access : GlobalAccess s) (route : SendRoute s cfg) (sock : SocketAt s z)
    (reach : Reach cfg z) (params : PeerAt s peer) (packet : PacketAt s) :
    ∃ t, BeforeAck root s t cfg z n vs := by
  obtain ⟨x,y,v,f⟩ := h.frame
  obtain ⟨a,pa,wa,ka,da,wnd,window⟩ := updateWindow
    ⟨f.mapped,f.ready,f.wide,f.rip⟩ access packet
  have kept : Kept s a := fun r hr => ka r
    ((show ∀ i ∈ preserved, i ∉ ([0] : List Reg) by decide) r hr)
  have ha := h.net pa (ka 4 (by decide)) kept da
  have aa := access.keep da
  obtain ⟨t,ht,walk,regs,d,ptr⟩ := ha.spill aa
  have low := ha.low
  have depth := ha.depth
  have high : floor ≤ (stackPtr root).toNat := by omega
  have above : config.toNat + 22 ≤ (stackPtr a).toNat+8 :=
    Nat.le_trans (by decide : config.toNat + 22 ≤ floor) (by omega)
  have same := SameTransport.above d (Nat.le_trans (by decide) (show floor ≤ (stackPtr a).toNat+8 by omega))
  have size := loadAcross (x := rcv_len) (bits := 64) da (by decide) (by decide)
  have remote : PeerAt a {peer with peerWnd := wnd} :=
    ⟨(loadAcross (x := rcv_nxt) (bits := 32) da (by decide) (by decide)).trans params.rcvNxt,
      by rw [size]; exact params.size,by rw [size]; exact params.window,
      (loadAcross (x := peer_mss) (bits := 16) da (by decide) (by decide)).trans params.mss,
      params.pos,params.bound,window⟩
  have cap := reach.tracked.valid.1
  refine ⟨t,ht,wa.join walk,fun r hr => (congrFun regs r).trans (kept r hr),
    (Writes.net da high).join (Writes.stack d (by omega) (by omega) (by omega)),
    aa.keep d, (route.keep da (by decide)).keep d above,
    (sock.keep cap da (by decide)).preserve cap same,⟨_,remote.preserve same⟩,?_,?_⟩
  · exact (same.load Global.state 32 (by decide)).trans
      (loadAcross (x := Global.state) (bits := 32) da (by decide) (by decide))
  · unfold SavedPacket
    rw [ptr,regs,ka 6 (by decide),ka 13 (by decide),ka 15 (by decide)]
    exact packet

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll
