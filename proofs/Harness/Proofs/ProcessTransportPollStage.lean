import Harness.Proofs.ProcessTransportPollHandshakeModel
import Harness.Proofs.ProcessTransportPollWindow
import Harness.Proofs.ProcessTransportPollOptions
import Harness.Proofs.ProcessTransportPollMemory
import Harness.Proofs.ProcessTransportCursorKeep

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu Global
open _root_.Harness.Proofs.Headline.Transport
open JobChannel.Network.TCP Kernel.Spec.PacketFilter

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t : X86.State σ} {z : Socket} {cfg : FilterConfig} {top depth i : Nat}

theorem Parsed.route (h : Parsed s t i) (r : SendRoute s cfg) : SendRoute t cfg := by
  have mac {x : Word} {bs : Bytes} (a : Resident s.external x bs)
      (above : peer_mss.toNat + 2 ≤ x.toNat) (endAt : x.toNat + bs.length ≤ 2^64) :
      Resident t.external x bs := by
    apply a.kept (Nat.le_refl _)
    intro j lt
    apply h.delta.other
    right
    rw [bump,BitVec.toNat_add_of_lt] <;> simp only [BitVec.toNat_ofNat] <;> omega
  exact ⟨mac r.next (by decide) (by change (config+6).toNat + 6 ≤ _; decide),
    mac r.nic (by decide) (by change config.toNat + 6 ≤ _; decide),
    (loadAcross (x := config+12) (bits := 32) h.delta (by decide) (by decide)).trans r.src,
    (loadAcross (x := config+16) (bits := 32) h.delta (by decide) (by decide)).trans r.dst,
    (loadAcross (x := config+20) (bits := 16) h.delta (by decide) (by decide)).trans r.port⟩

theorem Installed.delta (h : Installed s t) :
    Binary.Change s t peer_wnd.toNat (rcv_nxt.toNat+4) := by
  obtain ⟨a,rx,st⟩ := h.stores
  exact (rx.expand (by decide) (by decide)).then (st.expand (by decide) (by decide))

theorem Installed.peer (h : Installed s t)
    (size : (memLoad s.external rcv_len 64).toNat ≤ 65536)
    (pos : 0 < (memLoad s.external peer_mss 16).toNat)
    (bound : (memLoad s.external peer_mss 16).toNat ≤ 1460) :
    ∃ p, PeerAt t p := by
  obtain ⟨wnd,v⟩ := h.wnd
  let free := 65536 - (memLoad t.external rcv_len 64).toNat
  let p : Peer := ⟨UInt32.ofBitVec (memLoad t.external rcv_nxt 32),
    (min free 16384).toUInt16,UInt16.ofBitVec (memLoad s.external peer_mss 16),wnd⟩
  refine ⟨p,rfl,?_,?_,loadAcross (x := peer_mss) (bits := 16) h.delta (by decide) (by decide),
    pos,bound,v⟩
  · rw [loadAcross (x := rcv_len) (bits := 64) h.delta (by decide) (by decide)]
    exact size
  · exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.min_le_right free 16384)
      (by decide : 16384 < 65536))

theorem Installed.socket (h : Installed s t) (sock : SocketAt s z) (reach : Reach cfg z)
    (syn : z.phase = .sentSyn) (ack : dword s 7 = memLoad s.external Global.iss 32 + 1) :
    SocketAt t {z with phase := .online} ∧ dword t 7 = z.q.nxt.toBitVec := by
  have live : z.phase ≠ .idle := by rw [syn]; decide
  have start : dword s 7 = (startSeq z.seed).toBitVec := by
    rw [ack,sock.iss live]
    rfl
  have q := reach.synStart (.inr syn)
  have queue : QueueAt t z.q := by
    rw [q]
    exact ⟨h.una.trans start,h.nxt.trans start,
      (loadAcross (x := snd_len) (bits := 64) h.delta (by decide) (by decide)).trans
        (sock.syn (.inr syn)).len,Resident.nil⟩
  have tx : memLoad t.external net_stats 64 = memLoad s.external net_stats 64 := by
    obtain ⟨a,rx,st⟩ := h.stores
    rw [loadAcross (x := net_stats) (bits := 64) st (by decide) (by decide),
      loadAcross (x := net_stats) (bits := 64) rx (by decide) (by decide)]
  refine ⟨⟨tx.trans sock.tx,?_,
    fun _ => (loadAcross (x := lport) (bits := 16) h.delta (by decide) (by decide)).trans
      (sock.port live),
    fun _ => (loadAcross (x := Global.iss) (bits := 32) h.delta (by decide) (by decide)).trans
      (sock.iss live),?_,fun _ => queue⟩,?_⟩
  · exact Or.inl h.estab
  · simp
  · rw [dword,h.keep 7 (by decide),q]
    exact start

structure Staged (s t : X86.State σ) (cfg : FilterConfig) (z : Socket)
    (top depth : Nat) : Prop extends At t 0xaa1 where
  walk : CertWalk s t
  keep : Keep s t [0,1,2,8]
  writes : Writes s t top depth
  access : GlobalAccess t
  route : SendRoute t cfg
  sock : SocketAt t {z with phase := .online}
  peer : ∃ p, PeerAt t p
  seq : dword t 7 = z.q.nxt.toBitVec

theorem stage [Separate σ] [StackModel σ] (p : At s 0x8f9) (access : GlobalAccess s)
    (packet : PacketAt s) (route : SendRoute s cfg) (sock : SocketAt s z)
    (reach : Reach cfg z) (syn : z.phase = .sentSyn)
    (ack : dword s 7 = memLoad s.external Global.iss 32 + 1)
    (size : (memLoad s.external rcv_len 64).toNat ≤ 65536) (high : floor ≤ top) :
    ∃ t, Parsed s t 0xb9a ∨ Staged s t cfg z top depth := by
  obtain ⟨a,err|⟨pa,pos,bound⟩⟩ := options p access packet
  · exact ⟨a,.inl err⟩
  have aa := access.keep pa.delta
  obtain ⟨t,pt⟩ := install pa.toAt aa (packet.keep pa.keep)
  have len : (memLoad a.external rcv_len 64).toNat ≤ 65536 := by
    rw [loadAcross (x := rcv_len) (bits := 64) pa.delta (by decide) (by decide)]
    exact size
  have seq : dword a 7 = memLoad a.external Global.iss 32 + 1 := by
    rw [loadAcross (x := Global.iss) (bits := 32) pa.delta (by decide) (by decide),
      dword,pa.keep 7 (by decide)]
    exact ack
  obtain ⟨online,edi⟩ := pt.socket (sock.keep reach.tracked.valid.1 pa.delta (by decide))
    reach syn seq
  refine ⟨t,.inr ⟨pt.toAt,pa.walk.join pt.walk,?_,
    (Writes.net pa.delta high).join (Writes.net pt.delta high),aa.keep pt.delta,
    (pa.route route).keep pt.delta (by decide),online,pt.peer len pos bound,edi⟩⟩
  intro r free
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
  refine Eq.trans (pt.keep r ?_) (pa.keep r ?_)
  · simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
    exact ⟨free.1,free.2.2.2⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
    exact ⟨free.1,free.2.1,free.2.2.1⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll
