import Harness.Proofs.ProcessTransportPushFlight
import Harness.Proofs.ProcessTransportPushWindow
import Harness.Proofs.ProcessTransportPushMss
import Harness.Proofs.ProcessTransportPushArgs
import Harness.Proofs.ProcessTransportCursorPeer

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu JobChannel.Network.TCP

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t : X86.State σ} {q : Queue}

open _root_.Harness.Proofs.Headline.Transport (Peer)

structure PushReady (s : X86.State σ) (q : Queue) : Prop extends FlightAt s q where
  base : gpr s 12 = Global.sndbuf
  limit : gpr s 15 = 32768
  live : q.flight < q.buf.length

theorem pushDecision {peer : Peer} (p : At s 0xd35)
    (g : GlobalAccess s) (params : PeerAt s peer) (ready : PushReady s q) :
    (∃ t, CertPath s t 0xdd1 ∧ Keep s t [1]) ∨
    (∃ t, CertPath s t 0xd70 ∧ Keep s t [0,1,2,6,14] ∧
      PushRegs t q peer ∧ (gpr t 14).toNat = q.count peer.peerMss peer.peerWnd ∧
      0 < q.count peer.peerMss peer.peerWnd) := by
  obtain ⟨a,pa,room,ka⟩ := pushWindow (q := q) p g params ready.limit ready.used
  by_cases shut : min peer.peerWnd.toNat 32768 ≤ q.flight
  · rw [ite_eq_left shut] at pa
    exact .inl ⟨a,pa,ka⟩
  rw [ite_eq_right shut] at pa
  have avail := Nat.lt_of_not_le shut
  have len : (gpr a 0).toNat = q.buf.length := by rw [ka 0 (by decide),ready.len]
  have used : (gpr a 2).toNat = q.flight := by rw [ka 2 (by decide),ready.used]
  have ma : PeerAt a peer :=
    params.keep (Binary.Change.still (lo := 0) (hi := 0) pa.mem) (by decide)
  obtain ⟨b,pb,kb,count,positive⟩ := pushMss (q := q) pa.toAt (g.same pa.mem)
    ma len used (room avail) ready.live avail
  have seq : dword b 7 = q.nxt.toBitVec := by
    unfold dword
    rw [kb 7 (by decide),ka 7 (by decide)]
    exact ready.seq
  have ptr : gpr b 12 = Global.sndbuf := by rw [kb 12 (by decide),ka 12 (by decide),ready.base]
  have start : (gpr b 2).toNat = q.flight := by rw [kb 2 (by decide),used]
  obtain ⟨t,pt,kt,regs⟩ := pushArgs (peer := peer) pb.toAt seq ptr start count
  refine .inr ⟨t,(pa.join pb).join pt,?_,regs,by rw [kt 14 (by decide),count],positive⟩
  intro j free
  have ok : ∀ i : Reg, i ∉ ([0,1,2,6,14] : List Reg) →
      i ∉ ([1,2,6] : List Reg) ∧ i ∉ ([0,6,14] : List Reg) ∧ i ∉ ([1] : List Reg) := by decide
  obtain ⟨x,y,z⟩ := ok j free
  rw [kt j x,kb j y,ka j z]

end JobChannel.HTTPS.Agent.ServiceElf.Transport
