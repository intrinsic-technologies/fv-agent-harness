import Harness.Proofs.ProcessTransportConnectModel
import Harness.Proofs.ProcessTransportCursorAccess
import Harness.Proofs.ProcessTransportCursorKeep
import Harness.Proofs.ProcessTransportCursorPeer
import Harness.Proofs.ProcessTransportCursorSegment
import Harness.Proofs.ProcessTransportSendArgs
import Harness.Proofs.Headline.TransportTracked

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu
open _root_.Harness.Proofs.Headline.Transport
open JobChannel.Network.TCP Kernel.Spec.PacketFilter
local notation "Fr" => Launch.Machine.Frame

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] [Separate σ] {s t u : X86.State σ} {n : Nat} {vs : List Word}
    {cfg : FilterConfig} {sock : Socket}

variable {seq : BitVec 32} {flags : Word} {ret : Nat} {peer : Peer}

omit [Bindings] in
private theorem toBits (v : UInt32) : BitVec.ofNat 32 v.toNat = v.toBitVec := by
  rw [← UInt32.toNat_toBitVec,BitVec.ofNat_toNat,BitVec.setWidth_eq]

omit [Separate σ] in
theorem ControlCall.lower (h : ControlCall s t n vs ret seq flags) :
    floor ≤ (stackPtr s).toNat - 8 := by
  have := h.frame.bank.free.low
  have := h.depth
  omega

omit [Separate σ] in
theorem ControlCall.keep (h : ControlCall s t n vs ret seq flags)
    (a : GlobalAccess s) (ok : Reach cfg sock) (atS : SocketAt s sock)
    (route : SendRoute s cfg) :
    GlobalAccess t ∧ SocketAt t sock ∧ SendRoute t cfg :=
  ⟨a.keep h.delta,atS.keep ok.tracked.valid.1 h.delta
    (.above (Nat.le_trans (by decide) h.lower)),
    route.keep h.delta (Nat.le_trans (by decide) h.lower)⟩

def synStamp (sock : Socket) (win : UInt16) : Stamp :=
  ⟨sock.seed.port,sock.frames.length,sock.seed.sequence.toNat,0,2,win⟩

def finStamp (sock : Socket) (peer : Peer) : Stamp :=
  ⟨sock.seed.port,sock.frames.length,sock.q.nxt.toNat,peer.rcvNxt.toNat,17,peer.window⟩

variable [StackModel σ]

theorem enterSyn (p : Fr s 0x37e (n+20) vs)
    (a : GlobalAccess s) (ok : Reach cfg sock) (atS : SocketAt s sock)
    (route : SendRoute s cfg) (phase : sock.phase = .opening ∨ sock.phase = .sentSyn)
    (size : (memLoad s.external Global.rcv_len 64).toNat ≤ 65536) :
    ∃ t win, ControlCall s t (n+19) vs 0x392 sock.seed.sequence.toBitVec 2 ∧
      GlobalAccess t ∧ SocketAt t sock ∧ SendRoute t cfg ∧
      SendArgs t (synStamp sock win) [] ∧ StampAt t (synStamp sock win) ∧
      Segment cfg sock (.syn win) (packet cfg (synStamp sock win) []) := by
  obtain ⟨t,h,_⟩ := synFromSocket p (a.read (by decide)) atS phase
  obtain ⟨access,atT,rt⟩ := h.keep a ok atS route
  have active : sock.phase ≠ .idle := by rcases phase with e|e <;> simp [e]
  have low := h.lower
  have high := Nat.le_of_lt (stackPtr s).isLt
  have nsz : (memLoad t.external rcvLength 64).toNat ≤ 65536 := by
    rw [loadBefore h.delta _ _ (Nat.le_trans (by decide) low) (by omega)]
    exact size
  let room := min (65536 - (memLoad t.external rcvLength 64).toNat) 16384
  let win := UInt16.ofBitVec (BitVec.ofNat 16 room)
  refine ⟨t,win,h,access,atT,rt,SendArgs.empty _ ?_ ?_ h.length,
    ⟨atT.port active,atT.tx,?_,nsz,?_⟩,Segment.syn phase win⟩
  · change dword t 7 = BitVec.ofNat 32 sock.seed.sequence.toNat
    rw [dword,h.sequence,toBits]
    simp
  · rw [dword,h.bits]; rfl
  · rw [ite_eq_left (show (synStamp sock win).flags &&& 16 = 0 from
      (by decide : (2 : UInt8) &&& 16 = 0))]
    rfl
  · change (BitVec.ofNat 16 room).toNat = room
    have bound : room ≤ 16384 := Nat.min_le_right _ _
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

theorem enterFin (p : Fr s 0xbfd (n+20) vs)
    (a : GlobalAccess s) (ok : Reach cfg sock) (atS : SocketAt s sock)
    (route : SendRoute s cfg) (phase : sock.phase = .online) (atPeer : PeerAt s peer) :
    ∃ t, ControlCall s t (n+19) vs 0xc11 sock.q.nxt.toBitVec 17 ∧
      GlobalAccess t ∧ SocketAt t sock ∧ SendRoute t cfg ∧ PeerAt t peer ∧
      SendArgs t (finStamp sock peer) [] ∧ StampAt t (finStamp sock peer) ∧
      Segment cfg sock (.fin peer.rcvNxt peer.window) (packet cfg (finStamp sock peer) []) := by
  obtain ⟨t,h,_⟩ := finFromSocket p (a.read (by decide)) atS phase
  obtain ⟨access,atT,rt⟩ := h.keep a ok atS route
  have active : sock.phase ≠ .idle := by simp [phase]
  have q := atPeer.keep h.delta
    ⟨.inl (Nat.le_trans (by decide) h.lower),.inl (Nat.le_trans (by decide) h.lower),
     .inl (Nat.le_trans (by decide) h.lower),.inl (Nat.le_trans (by decide) h.lower)⟩
  refine ⟨t,h,access,atT,rt,q,SendArgs.empty _ ?_ ?_ h.length,
    ⟨atT.port active,atT.tx,?_,q.size,q.window⟩,Segment.fin phase peer.rcvNxt peer.window⟩
  · change dword t 7 = BitVec.ofNat 32 sock.q.nxt.toNat
    rw [dword,h.sequence,toBits]
    simp
  · rw [dword,h.bits]; rfl
  · rw [ite_eq_right (show (finStamp sock peer).flags &&& 16 ≠ 0 from
      (by decide : (17 : UInt8) &&& 16 ≠ 0))]
    change BitVec.ofNat 32 peer.rcvNxt.toNat = memLoad t.external Global.rcv_nxt 32
    rw [q.rcvNxt,toBits]

end JobChannel.HTTPS.Agent.ServiceElf.Transport
