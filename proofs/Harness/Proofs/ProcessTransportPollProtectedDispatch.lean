import Harness.Proofs.ProcessTransportPollStableWalk
import Harness.Proofs.ProcessTransportPollProtectedStage
import Harness.Proofs.ProcessTransportPollProtectedSynAck
import Harness.Proofs.ProcessTransportPollDispatch

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll.Trace
attribute [local instance] SiteScope.noFill
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Http.Cpu
open _root_.Harness.Proofs.Headline.Transport
open Kernel.Spec.PacketFilter (FilterConfig)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t root : X86.State σ} {cfg : FilterConfig} {z z₀ : Socket}
    {i n count : Nat} {vs : List Word} {peer : Peer}

theorem handshake [Separate σ] [StackModel σ]
    (h : Round root s cfg z₀ z 0x8de n count vs) (packet : PacketAt s)
    (syn : z.phase = .sentSyn) :
    ∃ t, PollWalk 0x100060130 s t ∧ (Round root t cfg z₀ z 0x9b1 n count vs ∨
      Point root t cfg z₀ z 0xb9a n vs ∨ ReadyReply root t cfg z₀ z n count vs) := by
  obtain ⟨a,path,ka⟩ := synAck h.pos h.access
  rcases path with skip | ⟨pa,ack⟩
  · exact ⟨a,skip.pollNet,.inl (h.forward skip.toProtectedPath.pollPath ka)⟩
  have q := h.forward pa.toProtectedPath.pollPath ka
  have seq : dword a 7 = memLoad a.external Global.iss 32 + 1 := by rw [pa.mem,ack]
  obtain ⟨t,path,err|ready⟩ := stage (depth := 0) q.pos q.access (packet.keep ka)
    q.route q.socket q.reach syn seq q.size q.here.low
  · have kept : Kept a t := fun r hr => err.keep r
      ((show ∀ j ∈ preserved, j ∉ ([0,1,2] : List Reg) by decide) r hr)
    refine ⟨t,pa.pollNet.join path,.inr (.inl ⟨⟨q.access.keep err.delta,err.route q.route,
      q.reach,q.socket.keep q.reach.tracked.valid.1 err.delta (by decide),q.phase,?_,?_⟩,
      q.here.net err.toAt (err.keep 4 (by decide)) kept err.delta,
      q.writes.join (.net err.delta q.high),q.same,q.online,
      fun dead => Dead.sender (q.dead dead) err.delta (by decide)⟩)⟩
    · rw [loadAcross (x := Global.rcv_len) (bits := 64) err.delta (by decide) (by decide)]
      exact q.size
    · simp [syn]
  have kept : Kept a t := fun r hr => ready.keep r
    ((show ∀ j ∈ preserved, j ∉ ([0,1,2,8] : List Reg) by decide) r hr)
  have depth := q.here.depth
  have state := q.socket.state
  rw [syn] at state
  change memLoad a.external Global.state 32 = 1 at state
  refine ⟨t,pa.pollNet.join path,.inr (.inr ⟨q.here.afterCall ready.toAt
    (ready.keep 4 (by decide)) kept ready.writes.change,
    q.writes.join (ready.writes.grow (by omega) (by omega)),q.same,ready.access,ready.route,
    q.reach,q.phase,q.online,?_,ready.sock,ready.peer,ready.seq,q.toIteration.kept kept⟩)⟩
  intro dead
  exact False.elim ((by decide : (4 : BitVec 32) ≠ 1) ((q.dead dead).symm.trans state))

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll.Trace
