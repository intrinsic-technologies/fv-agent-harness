import Harness.Proofs.ProcessTransportPollReply
import Harness.Proofs.ProcessTransportRecvControl
import Harness.Proofs.ProcessTransportPollMemory
import Harness.Proofs.ProcessTransportPollSend

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1700000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu
open _root_.Harness.Proofs.Headline.Transport
open Kernel.Spec.PacketFilter (FilterConfig)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s a b t : X86.State σ} {n : Nat} {vs : List Word}
    {cfg : FilterConfig} {z : Socket} {peer : Peer} {ok : Bool}

def replied (cfg : FilterConfig) (z : Socket) (p : Peer) (ok : Bool) :=
  if ok then _root_.Harness.Proofs.Headline.Transport.step cfg z (replyAction z p) else z

structure ReplyBack (s t : X86.State σ) (cfg : FilterConfig) (z : Socket) (p : Peer)
    (ok : Bool) : Prop extends At t (if ok then 0x9b1 else 0xb1b) where
  sp : stackPtr t = stackPtr s
  kept : Kept s t
  writes : Writes s t (stackPtr s).toNat 160
  access : GlobalAccess t
  route : SendRoute t cfg
  socket : SocketAt t { (replied cfg z p ok) with phase := .online }
  params : PeerAt t p
  failed : ok = false → memLoad t.external Global.state 32 = 4
  dead : memLoad s.external Global.state 32 = 4 → memLoad t.external Global.state 32 = 4

theorem ReplyCall.back [StackModel σ] (call : ReplyCall s a n vs)
    (sock : SocketAt a {z with phase := .online}) (reach : Reach cfg z)
    (params : PeerAt a peer) (sent : SendResult a b 0xaaf vs cfg ok) :
    ∃ t, CertWalk b t ∧ ReplyBack s t cfg z peer ok := by
  have depth := call.depth
  have low := call.frame.bank.free.low
  have top : floor ≤ (stackPtr s).toNat - 8 := by omega
  have before : Writes s a (stackPtr s).toNat 160 :=
    Writes.stack call.delta top (Nat.le_refl _) (by omega)
  have both := before.join (sent.writes.poll.grow (by omega) (by omega))
  have sp : stackPtr b = stackPtr s := by
    rw [sent.sp,← BitVec.toNat_inj,BitVec.toNat_add_of_lt]
    · exact depth
    · change (stackPtr a).toNat + 8 < 2^64
      rw [depth]
      exact (stackPtr s).isLt
  have prev : Kept s a := by
    intro r f
    exact call.keep r ((show ∀ j ∈ preserved, j ∉ ([1,2,4,6] : List Reg) by decide) r f)
  have left : memLoad a.external Global.state 32 = memLoad s.external Global.state 32 :=
    loadAcross (x := Global.state) (bits := 32) call.delta (by decide) (.inl (Nat.le_trans (by decide) top))
  have sb := sent.controlBound (z := {z with phase := .online}) reach.tracked.valid.1
    sock rfl peer.rcvNxt peer.window false
  have state : SocketAt b { (replied cfg z peer ok) with phase := .online } := by
    unfold replied
    rw [replyStep]
    cases ok <;> exact sb
  obtain ⟨t,pt,gt⟩ := replyReturn ⟨sent.frame.mapped,sent.frame.ready,sent.frame.wide,
    sent.frame.rip⟩
  rw [dword,sent.status] at pt
  have atT : At t (if ok then 0x9b1 else 0xb1b) := by cases ok <;> exact pt.toAt
  have same := SameTransport.above (show Binary.Change b t floor floor from .still pt.mem)
    (by decide)
  have cap : ({ (replied cfg z peer ok) with phase := .online } : Socket).q.buf.length ≤
      JobChannel.Network.TCP.capacity := by
    unfold replied
    rw [replyStep]
    cases ok <;> exact reach.tracked.valid.1
  refine ⟨t,pt.walk,atT,(congrFun gt 4).trans sp,
    thenKept prev (fun j hj => (congrFun gt j).trans (sent.saved j hj)),
    both.join (.still pt.mem),sent.access.same pt.mem,
    sent.route.keep (show Binary.Change b t floor floor from .still pt.mem) (by decide),
    state.preserve cap same,(sent.peer params).preserve same,?_,?_⟩
  · intro bad
    rw [pt.mem,sent.state,bad]
    rfl
  · intro bad
    rw [pt.mem]
    exact sent.dead (left.trans bad)

omit [Bindings] in
theorem repliedPreserved (cfg : FilterConfig) (z : Socket) (p : Peer) (ok : Bool) :
    Preserved z (replied cfg z p ok) := by
  unfold replied
  rw [replyStep]
  cases ok <;> exact ⟨rfl,rfl,rfl,rfl⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll
