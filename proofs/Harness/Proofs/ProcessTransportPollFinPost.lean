import Harness.Proofs.ProcessTransportPollFin
import Harness.Proofs.ProcessTransportCursorPeer
import Harness.Proofs.ProcessTransportCursorDead
import Harness.Proofs.ProcessTransportPollAvailable

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1400000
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
    {i j n lo hi : Nat} {vs : List Word}

theorem Here.low (h : Here root s i n vs) : floor ≤ (stackPtr s).toNat := by
  obtain ⟨_,_,_,f⟩ := h.frame
  exact f.bank.free.low

theorem Here.net (h : Here root s i n vs) (p : At t j)
    (sp : stackPtr t = stackPtr s) (kept : Kept s t)
    (ch : Binary.Change s t lo hi) (below : hi ≤ floor := by decide) : Here root t j n vs :=
  h.afterCall p sp kept (ch.expand (Nat.le_refl _) (Nat.le_trans below h.low))

theorem socketState (sock : SocketAt s z) (reach : Reach cfg z)
    (phase : z.phase = .online)
    (d : Binary.Change s t Global.state.toNat (Global.state.toNat+4))
    (st : StateAt t .online) : SocketAt t z := by
  refine ⟨(loadAcross (x := net_stats) (bits := 64) d (by decide) (by decide)).trans sock.tx,
    by rw [phase]; exact st,
    fun live => (loadAcross (x := lport) (bits := 16) d (by decide) (by decide)).trans
      (sock.port live),
    fun live => (loadAcross (x := Global.iss) (bits := 32) d (by decide) (by decide)).trans
      (sock.iss live),?_,fun _ =>
      (sock.queue phase).keep reach.tracked.valid.1 d (by decide) (by decide) (.inr (by decide))⟩
  simp [phase]

theorem FinPath.delta (h : FinPath s t) :
    Binary.Change s t Global.state.toNat (rcv_nxt.toNat+4) := by
  obtain ⟨a,rx,st⟩ := h.stores
  exact (rx.expand (by decide) (by decide)).then (st.expand (by decide) (by decide))

theorem FinPath.post (h : FinPath s t) (params : PeerAt s peer)
    (sock : SocketAt s z) (reach : Reach cfg z) (phase : z.phase = .online) :
    SocketAt t z ∧ (∃ p, PeerAt t p) ∧ (Dead s → Dead t) := by
  obtain ⟨a,rx,st⟩ := h.stores
  have size := loadAcross (x := rcv_len) (bits := 64) h.delta (by decide) (by decide)
  let p : Peer := {peer with rcvNxt := UInt32.ofBitVec (memLoad t.external rcv_nxt 32)}
  refine ⟨socketState (sock.keep reach.tracked.valid.1 rx (by decide)) reach phase st ?_,
    ⟨p,rfl,by rw [size]; exact params.size,by rw [size]; exact params.window,
      (loadAcross (x := peer_mss) (bits := 16) h.delta (by decide) (by decide)).trans params.mss,
      params.pos,params.bound,
      (loadAcross (x := peer_wnd) (bits := 32) h.delta (by decide) (by decide)).trans params.wnd⟩,?_⟩
  · rcases h.state with eq|⟨_,fin⟩
    · have state := sock.state
      rw [phase] at state
      unfold StateAt
      rw [eq]
      exact state
    · exact Or.inr (Or.inl fin)
  · intro old
    rcases h.state with eq|⟨live,_⟩
    · exact eq.trans old
    · exact False.elim ((by decide : (4 : BitVec 32) ≠ 2) (Eq.trans (Eq.symm old) live))

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll
