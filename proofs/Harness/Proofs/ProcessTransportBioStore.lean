import Harness.Proofs.ProcessTransportSendWrites
import Harness.Proofs.ProcessTransportBioCopy
import Harness.Proofs.ProcessTransportCursorWalk
import Harness.Proofs.ProcessTransportCursorPeer
import Harness.Proofs.ProcessTransportSendArgs

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Bio
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Network.TCP
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu
open _root_.Harness.Proofs.Headline.Transport
open Kernel.Spec.PacketFilter (FilterConfig)
open Global
local notation "Fr" => Launch.Machine.Frame

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
    {s t u : X86.State σ} {cfg : FilterConfig} {z : Socket} {peer : Peer} {bs rest : Bytes}
    {used n cut lo hi k : Nat} {vs : List Word} {ptr : Word}

structure Sending (s : X86.State σ) (cfg : FilterConfig) (z : Socket) (peer : Peer)
    (cut : Nat) (ptr : Word) (bs rest : Bytes) (used : Nat) : Prop where
  pending : Pending cfg z bs rest used
  access : GlobalAccess s
  socket : SocketAt s z
  link : PeerAt s peer
  route : SendRoute s cfg
  source : Source s cut ptr bs

theorem Sending.scratch (h : Sending s cfg z peer cut ptr bs rest used)
    (ch : Binary.Change s t lo hi) (low : Binary.floor ≤ lo) (high : hi ≤ cut) :
    Sending t cfg z peer cut ptr bs rest used := by
  have off : OutsidePeer lo hi :=
    ⟨.inl (Nat.le_trans (by decide) low),.inl (Nat.le_trans (by decide) low),
      .inl (Nat.le_trans (by decide) low),.inl (Nat.le_trans (by decide) low)⟩
  exact ⟨h.pending,h.access.keep ch,
    h.socket.keep h.pending.cap ch (.above (Nat.le_trans (by decide) low)),
    h.link.keep ch off,h.route.keep ch (Nat.le_trans (by decide) low),
    h.source.keep ch (.inr ⟨low,high⟩)⟩

theorem Sending.same (h : Sending s cfg z peer cut ptr bs rest used)
    (e : t.external = s.external) : Sending t cfg z peer cut ptr bs rest used :=
  h.scratch (.still e) (Nat.le_refl _) (Nat.le_refl _)

structure Stored (s t u : X86.State σ) (cfg : FilterConfig) (z : Socket) (peer : Peer)
    (cut : Nat) (ptr : Word) (bs rest : Bytes) (used n k : Nat) (vs : List Word) : Prop where
  next : Sending u cfg (xportSend z n) peer cut ptr bs rest (used+n)
  frame : Fr u 0xc9a k vs
  cert : CertStep t u
  sp : stackPtr u = stackPtr s
  saved : Kept s u
  writes : SendWrites s u (stackPtr s).toNat 288

theorem Sending.afterCopy [Separate σ] (h : Sending s cfg z peer cut ptr bs rest used)
    (copied : n = count used bs.length z.q.buf.length)
    (p : Fr s 0xc8e (k+2) vs) (below : (stackPtr s).toNat ≤ cut)
    (dst : gpr s 7 = bump sndbuf z.q.buf.length) (size : gpr s 12 = BitVec.ofNat 64 n)
    (c : Copied s t 0xc93 (k+2) vs ((bs.drop used).take n)) :
    ∃ u, Stored s t u cfg z peer cut ptr bs rest used n (k+2) vs := by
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
  refine ⟨u,⟨pending,m.keep ch,sock,link.keep ch (by decide),
    h.route.keep delta (by decide),small.keep ch (.inl (by decide))⟩,
    ⟨pu.mapped,p.wide,pu.ready,pu.ip,bank⟩,cert,sp.trans c.sp,?_,writes⟩
  intro r ok
  exact (congrFun store.regs r).trans (c.kept r ok)

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Bio
