import Harness.Proofs.ProcessTransportBioTraceChecks
import Harness.Proofs.ProcessTransportProtectedStableSpec
import Harness.Proofs.ProcessTransportBioChunk

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Bio
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Network.TCP
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu
attribute [local instance] SiteScope.noFill
open _root_.Harness.Proofs.Headline.Transport
open Kernel.Spec.PacketFilter (FilterConfig)
local notation "Fr" => Launch.Machine.Frame

open Global

section
variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
    {s t : X86.State σ} {cfg : FilterConfig} {z : Socket} {bs rest : Bytes}
    {used n cut lo hi k : Nat} {vs : List Word} {ptr : Word}

theorem Pending.protectPiece [Separate σ] [StackModel σ] (h : Pending cfg z bs rest used)
    (copied : n = count used bs.length z.q.buf.length)
    (p : Fr s 0xc8e (k+2) vs) (m : GlobalAccess s)
    (data : Source s cut ptr bs) (below : (stackPtr s).toNat ≤ cut)
    (dst : gpr s 7 = bump sndbuf z.q.buf.length) (src : gpr s 6 = bump ptr used)
    (length : gpr s 2 = BitVec.ofNat 64 n) (copy : StableCopyCallApart)
    (high : Launch.Machine.srcEnd + 16 ≤ (stackPtr s).toNat) :
    ∃ t, CertCopied s t 0xc93 (k+2) vs ((bs.drop used).take n) ∧
      CleanProtectedWalk s t ∧ StableWalk (stackPtr s).toNat s t := by
  obtain ⟨cap,inside,_,_,_⟩ := h.progress copied
  have len : ((bs.drop used).take n).length = n := by
    rw [List.length_take,Nat.min_eq_left inside]
  have atS : At s 0xc8e := ⟨p.mapped,p.ready,p.wide,p.rip⟩
  obtain ⟨a,call⟩ := atS.call p.bank.room 0x1f 0xc93 0xfffff38c
    (pinnedc8e p.wide) rfl rfl (by decide)
  obtain ⟨room,eq⟩ := roomForCopy m cap
  have off := data.size
  have done := h.done
  have ss : (bump ptr used).toNat = ptr.toNat + used := by
    rw [bump,BitVec.toNat_add_of_lt] <;> simp only [BitVec.toNat_ofNat] <;> omega
  have upper : sndbuf.toNat + capacity ≤ Secure.arenaAddr.toNat := by decide
  have low := data.low
  have space := copySpace p
  have endArena : Secure.connectedAddr.toNat ≤ Binary.floor := by decide
  rw [List.length_drop] at inside
  have cert := CertStep.ofStep atS (opc8e p.wide) ⟨p.rip,p.bank.room⟩
    (pinnedc8e p.wide) (by decide) (by rw [call.rip]; decide) call.step
  refine copy (bs := (bs.drop used).take n) p call cert (by decide) (by decide) ?_ ?_ ?_ ?_ ?_ ?_ high ?_ (by decide)
  · rw [dst,len]; exact room
  · rw [src]; exact (data.data.drop done).take n
  · rw [dst,eq]; exact Nat.le_trans (by decide) (Nat.le_add_right _ _)
  · rw [dst,src,len,eq,ss]
    have side := data.side
    exact ⟨by omega,.inr (by omega),by omega⟩
  · rw [dst,eq,len]
    have b : sndbuf.toNat + capacity ≤ Binary.floor := by decide
    omega
  · rw [len,length]
  · rw [dst,eq,len]
    have start : 0x10002f280 ≤ sndbuf.toNat := by decide
    have stop : sndbuf.toNat + capacity ≤ 0x100060130 := by decide
    constructor <;> omega
end

section
variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
    {s t u : X86.State σ} {cfg : FilterConfig} {z : Socket} {peer : Peer} {bs rest : Bytes}
    {used n cut lo hi k : Nat} {vs : List Word} {ptr : Word}

theorem Sending.protectStore [Separate σ] (h : Sending s cfg z peer cut ptr bs rest used)
    (copied : n = count used bs.length z.q.buf.length)
    (p : Fr s 0xc8e (k+2) vs) (below : (stackPtr s).toNat ≤ cut)
    (dst : gpr s 7 = bump sndbuf z.q.buf.length) (size : gpr s 12 = BitVec.ofNat 64 n)
    (c : Copied s t 0xc93 (k+2) vs ((bs.drop used).take n)) (stores : ProtectedPacketStores) :
    ∃ u, Stored s t u cfg z peer cut ptr bs rest used n (k+2) vs ∧ SenderWalk cut t u := by
  obtain ⟨cap,inside,_,_,_⟩ := h.pending.progress copied
  obtain ⟨a,stack,buf⟩ := c.delta
  have space := copySpace p
  have old := h.scratch stack space below
  have loc := (roomForCopy h.access cap).2
  have len : ((bs.drop used).take n).length = n := by
    rw [List.length_take,Nat.min_eq_left inside]
  have bytes := c.bytes
  rw [dst] at bytes buf
  rw [loc,len] at buf
  have m := old.access.keep buf
  have q := c.frame
  have atT : At t 0xc93 := ⟨q.mapped,q.ready,q.wide,q.rip⟩
  have write := m.write (x := snd_len) (n := 8) (by decide)
  have rmw := m.rmw (x := snd_len) (n := 8) (by decide)
  obtain ⟨u,pu,store,sock,pending⟩ := h.pending.enqueue copied old.socket buf bytes atT
    ((c.kept 12 (by decide)).trans size) write rmw
  have cert := CertStep.ofStep atT (opc93 p.wide) ⟨atT.ip,write,rmw⟩ (pinnedc93 p.wide)
    (by decide) (by rw [pu.ip]; decide) store.next
  have ch : Binary.Change t u snd_len.toNat (snd_len.toNat + 8) := store.change
  have sp : stackPtr u = stackPtr t := congrFun store.regs 4
  have lower : snd_len.toNat + 8 ≤ sndbuf.toNat := by decide
  have upper : sndbuf.toNat + z.q.buf.length + n ≤ rcvbuf.toNat := by
    change sndbuf.toNat + z.q.buf.length + n ≤ sndbuf.toNat + capacity
    omega
  have before : rcvbuf.toNat ≤ Binary.floor := by decide
  have un : snd_len.toNat + 8 ≤ (stackPtr s).toNat := by omega
  have bank := q.bank.next sp ch (by rw [c.sp]; exact un)
  have small := old.source.keep buf (.inl (Nat.le_trans upper (by decide)))
  have link := old.link.keep buf (.enqueue (Nat.le_add_right _ _) upper)
  have delta : Binary.Change s u snd_len.toNat (stackPtr s).toNat :=
    ((stack.expand (by omega) (Nat.le_refl _)).then (buf.expand (by omega) (by omega))).then
      (ch.expand (Nat.le_refl _) un)
  have bound : 0x100060128 ≤ Binary.floor := by decide
  have writes : SendWrites s u (stackPtr s).toNat 288 := by
    have base : SendWrites s a (stackPtr s).toNat 288 :=
      .stack stack (by omega) (by omega) (Nat.le_refl _)
    have copied : SendWrites a t (stackPtr s).toNat 288 :=
      .region buf (by omega) (.inr ⟨Nat.le_trans (by decide) (Nat.le_add_right _ _),
        Nat.le_trans upper (by decide)⟩)
    exact (base.join copied).join (.region ch (by omega) (by decide))
  have storeAt : PacketStore t u 0xc9a snd_len (BitVec.ofNat 64 (z.q.buf.length+n)) :=
    ⟨store,cert⟩
  refine ⟨u,⟨⟨pending,m.keep ch,sock,link.keep ch (by decide),
    h.route.keep delta (by decide),small.keep ch (.inl (by decide))⟩,
    ⟨pu.mapped,p.wide,pu.ready,pu.ip,bank⟩,CleanProtectedWalk.step cert,sp.trans c.sp,?_,writes⟩,
    ⟨stores.network storeAt (by decide) (by decide) (by decide),
      .change store.next ch (Nat.le_trans un below)⟩⟩
  intro r ok
  exact (congrFun store.regs r).trans (c.kept r ok)
end

section
variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
    {root s t : X86.State σ} {cfg : FilterConfig} {z : Socket} {peer : Peer}
    {bs rest : Bytes} {used n k cut : Nat} {vs : List Word} {ptr : Word}

theorem Head.protectArguments (h : Head root s cfg z peer cut ptr bs rest used k vs)
    (copied : n = count used bs.length z.q.buf.length) :
    ∃ t, StablePath 0 s t 0xc8e ∧ Piece root t cfg z peer cut ptr bs rest used n k vs := by
  have cap := h.state.pending.cap
  have fill : (gpr s 7).toNat = z.q.buf.length := by
    rw [h.queued,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt cap (by decide))]
  obtain ⟨a,pa,ka,size⟩ := protectCountStep h.work.here h.done h.length fill h.state.pending.done cap
  obtain ⟨t,pt,kt,dst,src,len,bx,r15⟩ := protectCopyArgs pa.toAt
  have path := pa.join pt
  have sp : stackPtr t = stackPtr s := (kt 4 (by decide)).trans (ka 4 (by decide))
  have countEq : gpr a 12 = BitVec.ofNat 64 n := by
    rw [copied,← size,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  have idx : gpr s 13 = BitVec.ofNat 64 used := by
    rw [← h.done,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  refine ⟨t,path,h.work.along (callbackPath path) sp,h.state.same path.mem,h.below,
    ⟨?_,?_,?_,?_⟩,(kt 12 (by decide)).trans countEq,?_,?_,len.trans countEq⟩
  · rw [kt 13 (by decide),ka 13 (by decide),h.done]
  · rw [kt 14 (by decide),ka 14 (by decide),h.length]
  · rw [bx,ka 2 (by decide),h.pointer]
  · rw [r15,ka 1 (by decide),h.base]
  · rw [dst,ka 7 (by decide),ka 1 (by decide),h.queued,h.base,bump,BitVec.add_comm]
  · rw [src,ka 2 (by decide),ka 13 (by decide),h.pointer,idx]; rfl
end

section
variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
    {root s t : X86.State σ} {cfg : FilterConfig} {z : Socket} {peer : Peer}
    {bs rest : Bytes} {used n k cut : Nat} {vs : List Word} {ptr : Word}
variable [Separate σ] [StackModel σ]

theorem Piece.protectEnqueue (h : Piece root s cfg z peer cut ptr bs rest used n (k+2) vs)
    (copied : n = count used bs.length z.q.buf.length)
    (copy : StableCopyCallApart) (stores : ProtectedPacketStores)
    (room : Launch.Machine.srcEnd + 344 ≤ (stackPtr root).toNat) :
    ∃ u, SenderWalk cut s u ∧
      BeforePush root u cfg (xportSend z n) peer cut ptr bs rest used n (k+2) vs := by
  obtain ⟨a,_,frame⟩ := h.work.slots
  have below : (stackPtr s).toNat ≤ cut := by
    have := h.work.depth
    have := h.below
    omega
  obtain ⟨t,c,path,stable⟩ := h.state.pending.protectPiece copied frame h.state.access h.state.source below
    h.dst h.src h.amount copy (by have := h.work.depth; omega)
  obtain ⟨u,out,put⟩ := h.state.protectStore copied frame below h.dst h.size c.toCopied stores
  exact ⟨u,(SenderWalk.mk path (stable.mono below)).join put,
    h.work.next (atFrame out.frame) out.sp out.writes,
    out.next,h.below,h.regs.keep out.saved,(out.saved 12 (by decide)).trans h.size⟩

theorem Head.protectEnqueue (h : Head root s cfg z peer cut ptr bs rest used (k+2) vs)
    (copy : StableCopyCallApart) (stores : ProtectedPacketStores)
    (room : Launch.Machine.srcEnd + 344 ≤ (stackPtr root).toNat) :
    let n := count used bs.length z.q.buf.length
    ∃ u, SenderWalk cut s u ∧
      BeforePush root u cfg (xportSend z n) peer cut ptr bs rest used n (k+2) vs := by
  obtain ⟨t,path,args⟩ := h.protectArguments rfl
  obtain ⟨u,w,before⟩ := args.protectEnqueue rfl copy stores room
  exact ⟨u,((readonly path).mono (Nat.zero_le _)).join w,before⟩
end

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Bio
