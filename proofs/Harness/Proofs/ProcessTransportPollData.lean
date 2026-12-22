import Harness.Proofs.ProcessTransportPollFinPost
import Harness.Proofs.ProcessTransportPollFill
import Harness.Proofs.ProcessTransportPollReply

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2000000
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
    {i n : Nat} {vs : List Word}

structure DataPath (s t : X86.State σ) (z : Socket) (i : Nat) : Prop extends At t i where
  walk : CertWalk s t
  sp : stackPtr t = stackPtr s
  kept : Kept s t
  delta : Binary.Change s t rcv_len.toNat (rcv_nxt.toNat+4)
  socket : SocketAt t z
  peer : ∃ p, PeerAt t p
  dead : Dead s → Dead t

theorem DataPath.prepend {a : X86.State σ} (h : DataPath a t z i)
    {j : Nat} (path : CertPath s a j) (sp : stackPtr a = stackPtr s) (kept : Kept s a) :
    DataPath s t z i :=
  ⟨h.toAt,path.walk.join h.walk,h.sp.trans sp,thenKept kept h.kept,
    (Binary.Change.still path.mem).then h.delta,h.socket,h.peer,
    fun dead => h.dead (by unfold Dead; rw [path.mem]; exact dead)⟩

theorem dataResponse [Separate σ] [StackModel σ]
    (h : Here root s 0x9fe n vs) (access : GlobalAccess s)
    (sock : SocketAt s z) (reach : Reach cfg z) (phase : z.phase = .online)
    (params : PeerAt s peer) (pkt : Payload (gpr s 10) (gpr s 13) (gpr s 15)) :
    ∃ t, DataPath s t z 0xa9b := by
  obtain ⟨_,_,_,f⟩ := h.frame
  obtain ⟨a,branch,ga⟩ := inOrder ⟨f.mapped,f.ready,f.wide,f.rip⟩ access
  have sp : stackPtr a = stackPtr s := congrFun ga 4
  have kept : Kept s a := fun j _ => congrFun ga j
  rcases branch with dup | pa
  · obtain ⟨t,pt,w⟩ := duplicate dup.toAt (access.same dup.mem)
    have d := (Binary.Change.still dup.mem).then w.change
    exact ⟨t,pt,dup.walk.join (.one w.cert),(congrFun w.regs 4).trans sp,
      thenKept kept (fun j _ => congrFun w.regs j),d.expand (by decide) (by decide),
      sock.keep reach.tracked.valid.1 d (by decide),⟨peer,params.keep d (by decide)⟩,
      fun dead => dead.sender d (by decide)⟩
  have same : SameTransport s a := by intro x _; rw [pa.mem]
  have ha := h.readOnly pa sp (congrFun ga 5)
  have aa := access.same pa.mem
  obtain ⟨b,fill⟩ := receiveData pa.toAt aa (by rw [ga]; exact pkt) (params.preserve same)
    (sock.preserve reach.tracked.valid.1 same) reach
  have hb := ha.net fill.toAt fill.sp fill.keep fill.delta
  obtain ⟨t,fin⟩ := handleFin hb (aa.keep fill.delta)
  obtain ⟨_,remote⟩ := fill.peer
  obtain ⟨socket,after,dead⟩ := fin.post remote fill.socket reach phase
  have k : Kept b t := fun j hj => fin.keep j
    ((show ∀ i ∈ preserved, i ∉ ([11] : List Reg) by decide) j hj)
  have step : DataPath a t z 0xa9b :=
    ⟨fin.toAt,fill.walk.join fin.walk,(fin.keep 4 (by decide)).trans fill.sp,thenKept fill.keep k,
      fill.delta.then (fin.delta.expand (by decide) (by decide)),socket,after,
      fun old => dead (fill.state.trans old)⟩
  exact ⟨t,step.prepend pa sp kept⟩

theorem packetResponse [Separate σ] [StackModel σ]
    (h : Here root s 0x9f4 n vs) (access : GlobalAccess s)
    (sock : SocketAt s z) (reach : Reach cfg z) (phase : z.phase = .online)
    (params : PeerAt s peer) (pkt : Payload (gpr s 10) (gpr s 13) (gpr s 15)) :
    ∃ t, DataPath s t z 0x9b1 ∨ DataPath s t z 0xaa1 ∧ dword t 7 = z.q.nxt.toBitVec := by
  obtain ⟨_,_,_,f⟩ := h.frame
  obtain ⟨a,branch,ka⟩ := dataOrFin ⟨f.mapped,f.ready,f.wide,f.rip⟩
  have sp : stackPtr a = stackPtr s := ka 4 (by decide)
  have kept : Kept s a := fun j hj => ka j
    ((show ∀ i ∈ preserved, i ∉ ([0] : List Reg) by decide) j hj)
  rcases branch with skip | pa
  · have same : SameTransport s a := by intro x _; rw [skip.mem]
    exact ⟨a,.inl ⟨skip.toAt,skip.walk,sp,kept,.still skip.mem,
      sock.preserve reach.tracked.valid.1 same,⟨peer,params.preserve same⟩,
      fun dead => dead.preserve same⟩⟩
  have same : SameTransport s a := by intro x _; rw [pa.mem]
  have ha := h.readOnly pa sp (ka 5 (by decide))
  obtain ⟨b,result⟩ := dataResponse ha (access.same pa.mem)
    (sock.preserve reach.tracked.valid.1 same) reach phase (params.preserve same)
    (by rw [ka 10 (by decide),ka 13 (by decide),ka 15 (by decide)]; exact pkt)
  have path := result.prepend pa sp kept
  obtain ⟨t,pt,kt,arg⟩ := replySeq path.toAt (access.keep path.delta) path.socket phase
  have last : SameTransport b t := by intro x _; rw [pt.mem]
  obtain ⟨q,remote⟩ := path.peer
  have k : Kept b t := fun j hj => kt j
    ((show ∀ i ∈ preserved, i ∉ ([7] : List Reg) by decide) j hj)
  exact ⟨t,.inr ⟨⟨pt.toAt,path.walk.join pt.walk,(kt 4 (by decide)).trans path.sp,
    thenKept path.kept k,path.delta.then (.still pt.mem),
    path.socket.preserve reach.tracked.valid.1 last,⟨q,remote.preserve last⟩,
    fun old => (path.dead old).preserve last⟩,arg⟩⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll
