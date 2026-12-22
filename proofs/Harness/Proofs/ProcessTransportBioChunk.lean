import Harness.Proofs.ProcessTransportBioStart

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Bio
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Network.TCP
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu
open _root_.Harness.Proofs.Headline.Transport
open Kernel.Spec.PacketFilter (FilterConfig)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
    {root s t : X86.State σ} {cfg : FilterConfig} {z : Socket} {peer : Peer}
    {bs rest : Bytes} {used n k cut : Nat} {vs : List Word} {ptr : Word}

structure SavedLoop (s : X86.State σ) (ptr : Word) (bs : Bytes) (used : Nat) : Prop where
  done : (gpr s 13).toNat = used
  length : (gpr s 14).toNat = bs.length
  pointer : gpr s 3 = ptr
  base : gpr s 15 = Global.sndbuf

omit [Bindings] trans event [MemoryModel σ] [DataModel σ] in
theorem SavedLoop.keep (h : SavedLoop s ptr bs used) (same : Kept s t) :
    SavedLoop t ptr bs used := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [same 13 (by decide),h.done]
  · rw [same 14 (by decide),h.length]
  · rw [same 3 (by decide),h.pointer]
  · rw [same 15 (by decide),h.base]

structure Piece (root t : X86.State σ) (cfg : FilterConfig) (z : Socket) (peer : Peer)
    (cut : Nat) (ptr : Word) (bs rest : Bytes) (used n k : Nat) (vs : List Word) : Prop where
  work : Work root t 0xc8e k vs
  state : Sending t cfg z peer cut ptr bs rest used
  below : (stackPtr root).toNat ≤ cut
  regs : SavedLoop t ptr bs used
  size : gpr t 12 = BitVec.ofNat 64 n
  dst : gpr t 7 = bump Global.sndbuf z.q.buf.length
  src : gpr t 6 = bump ptr used
  amount : gpr t 2 = BitVec.ofNat 64 n

theorem Head.arguments (h : Head root s cfg z peer cut ptr bs rest used k vs)
    (copied : n = count used bs.length z.q.buf.length) :
    ∃ t, CertPath s t 0xc8e ∧ Piece root t cfg z peer cut ptr bs rest used n k vs := by
  have cap := h.state.pending.cap
  have fill : (gpr s 7).toNat = z.q.buf.length := by
    rw [h.queued,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt cap (by decide))]
  obtain ⟨a,pa,ka,size⟩ := countStep h.work.here h.done h.length fill h.state.pending.done cap
  obtain ⟨t,pt,kt,dst,src,len,bx,r15⟩ := copyArgs pa.toAt
  have path := pa.join pt
  have sp : stackPtr t = stackPtr s := (kt 4 (by decide)).trans (ka 4 (by decide))
  have countEq : gpr a 12 = BitVec.ofNat 64 n := by
    rw [copied,← size,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  have idx : gpr s 13 = BitVec.ofNat 64 used := by
    rw [← h.done,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  refine ⟨t,path,h.work.along path sp,h.state.same path.mem,h.below,
    ⟨?_,?_,?_,?_⟩,(kt 12 (by decide)).trans countEq,?_,?_,len.trans countEq⟩
  · rw [kt 13 (by decide),ka 13 (by decide),h.done]
  · rw [kt 14 (by decide),ka 14 (by decide),h.length]
  · rw [bx,ka 2 (by decide),h.pointer]
  · rw [r15,ka 1 (by decide),h.base]
  · rw [dst,ka 7 (by decide),ka 1 (by decide),h.queued,h.base,bump,BitVec.add_comm]
  · rw [src,ka 2 (by decide),ka 13 (by decide),h.pointer,idx]; rfl

structure BeforePush (root t : X86.State σ) (cfg : FilterConfig) (z : Socket) (peer : Peer)
    (cut : Nat) (ptr : Word) (bs rest : Bytes) (used n k : Nat) (vs : List Word) : Prop where
  work : Work root t 0xc9a k vs
  state : Sending t cfg z peer cut ptr bs rest (used+n)
  below : (stackPtr root).toNat ≤ cut
  regs : SavedLoop t ptr bs used
  size : gpr t 12 = BitVec.ofNat 64 n

variable [Separate σ] [StackModel σ]

theorem Piece.enqueue (h : Piece root s cfg z peer cut ptr bs rest used n (k+2) vs)
    (copied : n = count used bs.length z.q.buf.length) :
    ∃ u, CertWalk s u ∧
      BeforePush root u cfg (xportSend z n) peer cut ptr bs rest used n (k+2) vs := by
  obtain ⟨a,_,frame⟩ := h.work.slots
  have below : (stackPtr s).toNat ≤ cut := by
    have := h.work.depth
    have := h.below
    omega
  obtain ⟨t,c⟩ := h.state.pending.piece copied frame h.state.access h.state.source below
    h.dst h.src h.amount
  obtain ⟨u,out⟩ := h.state.afterCopy copied frame below h.dst h.size c.toCopied
  exact ⟨u,c.cert.join (.one out.cert),
    h.work.next (atFrame out.frame) out.sp out.writes,
    out.next,h.below,h.regs.keep out.saved,(out.saved 12 (by decide)).trans h.size⟩

theorem Head.enqueue (h : Head root s cfg z peer cut ptr bs rest used (k+2) vs) :
    let n := count used bs.length z.q.buf.length
    ∃ u, CertWalk s u ∧
      BeforePush root u cfg (xportSend z n) peer cut ptr bs rest used n (k+2) vs := by
  obtain ⟨t,path,args⟩ := h.arguments rfl
  obtain ⟨u,w,before⟩ := args.enqueue rfl
  exact ⟨u,path.walk.join w,before⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Bio
