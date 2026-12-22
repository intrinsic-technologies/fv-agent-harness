import Harness.Proofs.ProcessTransportBioChunk

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Bio
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu
open _root_.Harness.Proofs.Headline.Transport
open Kernel.Spec.PacketFilter (FilterConfig)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
    {root s t : X86.State σ} {cfg : FilterConfig} {z : Socket} {peer : Peer}
    {bs rest : Bytes} {used n k cut i : Nat} {vs : List Word} {ptr : Word}

structure Ended (root t : X86.State σ) (cfg : FilterConfig) (z : Socket) (peer : Peer)
    (cut : Nat) (ptr : Word) (bs rest : Bytes) (used : Nat) : Prop where
  state : Sending t cfg z peer cut ptr bs rest used
  out : Binary.Returned root t Secure.dataStart
  writes : SendWrites root t (stackPtr root).toNat 344
  result : (memLoad t.external Global.state 32 = 4 ∧ gpr t 0 = 0xffffffffffffffff) ∨
    (used = bs.length ∧ z.q.pending = rest ∧ gpr t 0 = BitVec.ofNat 64 bs.length)

structure Checking (root s : X86.State σ) (cfg : FilterConfig) (z : Socket) (peer : Peer)
    (cut : Nat) (ptr : Word) (bs rest : Bytes) (used k : Nat) (vs : List Word) (i : Nat) :
    Prop where
  work : Work root s i k vs
  state : Sending s cfg z peer cut ptr bs rest used
  below : (stackPtr root).toNat ≤ cut
  regs : SavedLoop s ptr bs used

theorem Early.ended (h : Early root t cfg z peer cut ptr bs rest) :
    Ended root t cfg z peer cut ptr bs rest 0 := by
  refine ⟨h.state,h.out,h.writes,?_⟩
  rcases h.value with ⟨dead,res⟩|⟨empty,res⟩
  · exact .inl ⟨dead,res⟩
  · exact .inr ⟨empty.symm,h.state.pending.finished (by omega),by rw [empty]; exact res⟩

variable [StackModel σ]

theorem Work.reject (p : Work root s 0xcd1 k vs)
    (h : Sending s cfg z peer cut ptr bs rest used)
    (dead : memLoad s.external Global.state 32 = 4) :
    ∃ t, CertWalk s t ∧ Ended root t cfg z peer cut ptr bs rest used := by
  obtain ⟨a,pa,ga⟩ := errorCode p.here
  obtain ⟨t,w,out,mem,ans⟩ := p.returnCode pa ga
  exact ⟨t,w,h.same mem,out,p.writes.join (.still mem),.inl ⟨by rw [mem,dead],ans⟩⟩

theorem afterPush (p : Work root s 0xc9f k vs)
    (h : Sending s cfg z peer cut ptr bs rest (used+n))
    (below : (stackPtr root).toNat ≤ cut) (regs : SavedLoop s ptr bs used)
    (size : gpr s 12 = BitVec.ofNat 64 n)
    (failed : (dword s 0).msb = true → memLoad s.external Global.state 32 = 4) :
    ∃ t, CertWalk s t ∧ (Ended root t cfg z peer cut ptr bs rest (used+n) ∨
      Checking root t cfg z peer cut ptr bs rest (used+n) k vs 0xca6) := by
  obtain ⟨a,pa,ga⟩ := pushStatus p.here
  have sa : stackPtr a = stackPtr s := congrFun ga 4
  cases sign : (dword s 0).msb with
  | true =>
    rw [sign] at pa
    obtain ⟨t,w,done⟩ := (p.along pa sa).reject (h.same pa.mem) (by rw [pa.mem]; exact failed sign)
    exact ⟨t,pa.walk.join w,.inl done⟩
  | false =>
    rw [sign] at pa
    obtain ⟨t,pt,gt⟩ := advance pa.toAt
    have sp : stackPtr t = stackPtr a := by change gpr t 4 = _; rw [gt]; rfl
    refine ⟨t,pa.walk.join pt.walk,.inr ⟨(p.along pa sa).along pt sp,
      h.same (pt.mem.trans pa.mem),below,?_,?_,?_,?_⟩⟩
    · have done := h.pending.done
      have bound := h.source.size
      rw [gt,ga]
      change (gpr s 13 + gpr s 12).toNat = _
      have nx : (gpr s 12).toNat = n := by
        rw [size,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
      rw [BitVec.toNat_add_of_lt (by rw [regs.done,nx]; omega),regs.done,nx]
    · rw [gt,ga]; exact regs.length
    · rw [gt,ga]; exact regs.pointer
    · rw [gt,ga]; exact regs.base

theorem Checking.afterPoll (h : Checking root s cfg z peer cut ptr bs rest used k vs 0xcbb)
    (failed : (dword s 0).msb = true → memLoad s.external Global.state 32 = 4) :
    ∃ t, CertWalk s t ∧ (Ended root t cfg z peer cut ptr bs rest used ∨
      Checking root t cfg z peer cut ptr bs rest used k vs 0xca6) := by
  obtain ⟨a,pa,ga⟩ := pollStatus h.work.here
  have sa : stackPtr a = stackPtr s := congrFun ga 4
  cases sign : (dword s 0).msb with
  | true =>
    rw [sign] at pa
    obtain ⟨t,w,done⟩ := (h.work.along pa sa).reject (h.state.same pa.mem)
      (by rw [pa.mem]; exact failed sign)
    exact ⟨t,pa.walk.join w,.inl done⟩
  | false =>
    rw [sign] at pa
    exact ⟨a,pa.walk,.inr ⟨h.work.along pa sa,h.state.same pa.mem,h.below,
      h.regs.keep (fun r _ => congrFun ga r)⟩⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Bio
