import Harness.Proofs.ProcessTransportPollTailInterface
import Harness.Proofs.ProcessTransportPollRound
import Harness.Proofs.ProcessTransportPollStage
import Harness.Proofs.ProcessTransportPollReplyBack
import Harness.Proofs.ProcessTransportPollSynAck

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll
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

structure ReadyReply (root s : X86.State σ) (cfg : FilterConfig) (z₀ z : Socket)
    (n count : Nat) (vs : List Word) : Prop where
  here : Here root s 0xaa1 n vs
  writes : Writes root s (stackPtr root).toNat 280
  same : Preserved z₀ z
  access : GlobalAccess s
  route : SendRoute s cfg
  reach : Reach cfg z
  phase : z.phase = .sentSyn ∨ z.phase = .online
  online : z₀.phase = .online → z.phase = .online
  dead : Dead root → Dead s
  socket : SocketAt s {z with phase := .online}
  peer : ∃ p, PeerAt s p
  seq : dword s 7 = z.q.nxt.toBitVec
  iter : Iteration s count

omit [Bindings] in
theorem onlineSocket (phase : z.phase = .online) : ({z with phase := .online} : Socket) = z := by
  rw [← phase]

theorem Round.reply (h : Round root s cfg z₀ z 0xaa1 n count vs)
    (online : z.phase = .online) (seq : dword s 7 = z.q.nxt.toBitVec) :
    ReadyReply root s cfg z₀ z n count vs :=
  ⟨h.here,h.writes,h.same,h.access,h.route,h.reach,h.phase,h.online,h.dead,
    by rw [onlineSocket online]; exact h.socket,h.peer online,seq,h.toIteration⟩

theorem ReadyReply.success (h : ReadyReply root s cfg z₀ z n count vs)
    (back : ReplyBack s t cfg z peer true) (reach : Reach cfg (replied cfg z peer true)) :
    Round root t cfg z₀ (replied cfg z peer true) 0x9b1 n count vs := by
  have phase : (replied cfg z peer true).phase = .online := by
    unfold replied
    rw [replyStep]
    rfl
  have depth := h.here.depth
  have sock := back.socket
  rw [onlineSocket phase] at sock
  exact ⟨⟨⟨back.access,back.route,reach,sock,.inr phase,back.params.size,
      fun _ => ⟨peer,back.params⟩⟩,
    h.here.afterCall back.toAt back.sp back.kept back.writes.change,
    h.writes.join (back.writes.grow (by omega) (by omega)),
    h.same.trans (repliedPreserved _ _ _ _),fun _ => phase,
    fun dead => back.dead (h.dead dead)⟩,h.iter.kept back.kept⟩

theorem ReadyReply.failed (h : ReadyReply root s cfg z₀ z n count vs)
    (back : ReplyBack s t cfg z peer false) : Failed root t cfg z₀ z n vs := by
  have depth := h.here.depth
  refine ⟨h.here.afterCall back.toAt back.sp back.kept back.writes.change,
    h.writes.join (back.writes.grow (by omega) (by omega)),h.same,back.access,back.route,
    h.reach,h.phase,h.online,?_,back.failed rfl⟩
  intro online
  exact ⟨by rw [← onlineSocket online]; exact back.socket,peer,back.params⟩

theorem Round.handshake [Separate σ] [StackModel σ]
    (h : Round root s cfg z₀ z 0x8de n count vs) (packet : PacketAt s)
    (syn : z.phase = .sentSyn) :
    ∃ t, CertWalk s t ∧ (Round root t cfg z₀ z 0x9b1 n count vs ∨
      Point root t cfg z₀ z 0xb9a n vs ∨ ReadyReply root t cfg z₀ z n count vs) := by
  obtain ⟨a,path,ka⟩ := synAck h.pos h.access
  rcases path with skip | ⟨pa,ack⟩
  · exact ⟨a,skip.walk,.inl (h.forward skip ka)⟩
  have q := h.forward pa ka
  have seq : dword a 7 = memLoad a.external Global.iss 32 + 1 := by rw [pa.mem,ack]
  obtain ⟨t,err|ready⟩ := stage (depth := 0) q.pos q.access (packet.keep ka)
    q.route q.socket q.reach syn seq q.size q.here.low
  · have kept : Kept a t := fun r hr => err.keep r
      ((show ∀ j ∈ preserved, j ∉ ([0,1,2] : List Reg) by decide) r hr)
    refine ⟨t,pa.walk.join err.walk,.inr (.inl ⟨⟨q.access.keep err.delta,err.route q.route,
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
  refine ⟨t,pa.walk.join ready.walk,.inr (.inr ⟨q.here.afterCall ready.toAt
    (ready.keep 4 (by decide)) kept ready.writes.change,
    q.writes.join (ready.writes.grow (by omega) (by omega)),q.same,ready.access,ready.route,
    q.reach,q.phase,q.online,?_,ready.sock,ready.peer,ready.seq,q.toIteration.kept kept⟩)⟩
  intro dead
  exact False.elim ((by decide : (4 : BitVec 32) ≠ 1) ((q.dead dead).symm.trans state))

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll
