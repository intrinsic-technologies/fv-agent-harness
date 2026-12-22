import Harness.Proofs.ProcessTransportBioWork
import Harness.Proofs.ProcessTransportBioLoop
import Harness.Proofs.ProcessTransportBioStore

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1700000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Bio
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Network.TCP
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu
open _root_.Harness.Proofs.Headline.Transport
open Kernel.Spec.PacketFilter (FilterConfig)
local notation "Fr" => Launch.Machine.Frame

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
    {root s t : X86.State σ} {cfg : FilterConfig} {z : Socket} {peer : Peer}
    {bs rest : Bytes} {used n cut : Nat} {vs : List Word} {ptr : Word}

structure Head (root s : X86.State σ) (cfg : FilterConfig) (z : Socket) (peer : Peer)
    (cut : Nat) (ptr : Word) (bs rest : Bytes) (used n : Nat) (vs : List Word) : Prop where
  work : Work root s 0xc69 n vs
  state : Sending s cfg z peer cut ptr bs rest used
  below : (stackPtr root).toNat ≤ cut
  done : (gpr s 13).toNat = used
  length : (gpr s 14).toNat = bs.length
  pointer : gpr s 2 = ptr
  base : gpr s 1 = Global.sndbuf
  queued : gpr s 7 = BitVec.ofNat 64 z.q.buf.length

structure Early (s t : X86.State σ) (cfg : FilterConfig) (z : Socket) (peer : Peer)
    (cut : Nat) (ptr : Word) (bs rest : Bytes) : Prop where
  state : Sending t cfg z peer cut ptr bs rest 0
  out : Binary.Returned s t Secure.dataStart
  writes : SendWrites s t (stackPtr s).toNat 344
  value : (memLoad t.external Global.state 32 = 4 ∧ gpr t 0 = 0xffffffffffffffff) ∨
    (bs.length = 0 ∧ gpr t 0 = 0)

variable [Separate σ] [StackModel σ]

theorem Sending.start (h : Sending s cfg z peer cut ptr bs rest 0)
    (p : Fr s 0xc22 (n+7) (pcAt 0x166c :: vs)) (below : (stackPtr s).toNat ≤ cut)
    (pointer : gpr s 7 = ptr) (length : (gpr s 6).toNat = bs.length) :
    ∃ t, CertWalk s t ∧ (Early s t cfg z peer cut ptr bs rest ∨
      Head s t cfg z peer cut ptr bs rest 0 n vs) := by
  have state := h.socket.state
  rw [h.pending.online] at state
  obtain ⟨a,pa,ka,ax⟩ := stateGuard (atFrame p) h.access state
  have sp : stackPtr a = stackPtr s := ka 4 (by decide)
  have keep : Kept s a := by
    have free : ∀ r ∈ preserved, r ∉ ([0,1] : List Reg) := by decide
    exact fun r ok => ka r (free r ok)
  by_cases dead : memLoad s.external Global.state 32 = 4
  · rw [ite_eq_left dead] at pa
    obtain ⟨t,pt,w,st,mem,kt⟩ := xret (afterFrame p pa sp)
      (Nat.lt_of_lt_of_le (by decide) p.wide) (by decide)
    have same := mem.trans pa.mem
    refine ⟨t,pa.walk.join w,.inl ⟨h.same same,⟨pt.ready,pt.rip.trans p.bank.top.symm,
      by rw [st,sp],?_,.still same⟩,.still same,.inl ⟨by rw [same,dead],(kt 0 (by decide)).trans ax⟩⟩⟩
    have free : ∀ r ∈ preserved, r ∉ ([4] : List Reg) := by decide
    exact fun r ok => (kt r (free r ok)).trans (keep r ok)
  rw [ite_eq_right dead] at pa
  obtain ⟨b,save,w⟩ := xenter (afterFrame p pa sp)
  have base := Work.begin p pa sp keep save
  have ha := h.same pa.mem
  have hb := ha.scratch save.delta save.frame.bank.free.low (by rw [sp]; exact below)
  obtain ⟨c,pc,gc⟩ := lengthGuard save.here
  have sc : stackPtr c = stackPtr b := by change gpr c 4 = _; rw [gc]; rfl
  have hc := hb.same pc.mem
  have len : (gpr b 6).toNat = bs.length := by
    rw [save.keep 6 (by decide),ka 6 (by decide),length]
  cases zero : (gpr b 6 == 0) with
  | true =>
    rw [zero] at pc
    obtain ⟨d,pd,gd⟩ := zeroCode pc.toAt
    obtain ⟨t,wt,out,same,ans⟩ := (base.along pc sc).returnCode pd gd
    have empty : bs.length = 0 := by rw [← len,beq_iff_eq.mp zero]; rfl
    exact ⟨t,pa.walk.join (w.join (pc.walk.join wt)),.inl ⟨hc.same same,out,
      (base.along pc sc).writes.join (.still same),.inr ⟨empty,ans⟩⟩⟩
  | false =>
    rw [zero] at pc
    obtain ⟨t,pt,kt,src,fill,idx,buf⟩ := initialArgs pc.toAt hc.access
      (hc.socket.queue hc.pending.online)
    have st : stackPtr t = stackPtr c := kt 4 (by decide)
    refine ⟨t,pa.walk.join (w.join (pc.walk.join pt.walk)),.inr
      ⟨(base.along pc sc).along pt st,hc.same pt.mem,below,by rw [idx]; rfl,?_,?_,buf,fill⟩⟩
    · rw [kt 14 (by decide),gc]
      exact len
    · rw [src,gc]
      exact (save.keep 7 (by decide)).trans ((ka 7 (by decide)).trans pointer)

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Bio
