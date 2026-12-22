import Harness.Proofs.ProcessTransportPushClock
import Harness.Proofs.ProcessTransportPushAdvance

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Push
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Network.TCP Kernel.Spec.PacketFilter
open _root_.Harness.Proofs.Headline.Transport (Socket Peer Reach)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {root s t : X86.State σ} {cfg : FilterConfig} {old z : Socket}
    {params : Peer} {n : Nat} {vs : List Word}

structure Head (root s : X86.State σ) (cfg : FilterConfig) (old z : Socket)
    (params : Peer) (n : Nat) (vs : List Word) : Prop where
  ctx : Context root s cfg old z params
  branch : PushFrame root s 0xdd1 n vs ∨ (PushFrame root s 0xd35 n vs ∧ PushReady s z.q)

theorem Published.next [Separate σ] [StackModel σ]
    (h : Published root s cfg old z params 0xda8 n vs) (regs : PushCursors s z.q) :
    ∃ t, CertWalk s t ∧
      Head root t cfg old (_root_.Harness.Proofs.Headline.Transport.push cfg z params) params n vs := by
  have queue : QueueAt s z.q := h.ctx.socket.queue h.ctx.online
  have cap : z.q.buf.length ≤ capacity := h.ctx.cap
  obtain ⟨a,pa,wa,ka,da,qa,nxt,una⟩ := pushAdvance (mss := params.peerMss) (wnd := params.peerWnd)
    h.frame.here h.ctx.access queue cap regs h.count
  have sp : stackPtr a = stackPtr s := ka 4 (by decide)
  have high := h.frame.frame.bank.free.low
  have depth := h.frame.sp
  have above : 0x100060128 ≤ Binary.floor := by decide
  have fa : PushFrame root a 0xdb2 n vs :=
    ⟨⟨pa.mapped,pa.wide,pa.ready,pa.ip,h.frame.frame.bank.next sp da
      (Nat.le_trans (by decide) high)⟩,by rw [sp]; exact depth,
      (ka 13 (by decide)).trans h.frame.keep,(ka 3 (by decide)).trans h.frame.zero⟩
  have ca := h.ctx.advanced da (by omega) qa
  let cur := z.q.advance params.peerMss params.peerWnd
  have limit : cur.buf.length ≤ capacity := cap
  obtain ⟨t,pt,flight,kt⟩ := pushAgain (q := cur) fa.here ca.access qa limit nxt una
  have ft := fa.same pt kt
  refine ⟨t,wa.join pt.walk,ca.same pt.mem,?_⟩
  by_cases live : cur.flight < cur.buf.length
  · rw [ite_eq_left live] at ft
    exact .inr ⟨ft,flight,(kt 12 (by decide)).trans ((ka 12 (by decide)).trans h.base),
      (kt 15 (by decide)).trans ((ka 15 (by decide)).trans h.limit),live⟩
  · rw [ite_eq_right live] at ft
    exact .inl ft

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Push
