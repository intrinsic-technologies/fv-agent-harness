import Harness.Proofs.ProcessTransportBioReturn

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
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ] [StackModel σ]
    {root s : X86.State σ} {cfg : FilterConfig} {z : Socket} {peer : Peer}
    {bs rest : Bytes} {used k cut : Nat} {vs : List Word} {ptr : Word}

theorem Checking.branch (h : Checking root s cfg z peer cut ptr bs rest used k vs 0xca6) :
    ∃ t, CertWalk s t ∧
      ((z.q.buf.length = capacity ∧ Checking root t cfg z peer cut ptr bs rest used k vs 0xcb6) ∨
       (used < bs.length ∧ Head root t cfg z peer cut ptr bs rest used k vs) ∨
       Ended root t cfg z peer cut ptr bs rest used) := by
  have live := h.state.pending
  obtain ⟨a,pa,ga⟩ := fullGuard h.work.here h.state.access
    (h.state.socket.queue live.online) live.cap
  have sa : stackPtr a = stackPtr s := by change gpr a 4 = _; rw [ga]; rfl
  have ha := h.state.same pa.mem
  have regs : SavedLoop a ptr bs used := by
    apply h.regs.keep
    intro r hr
    have ne : ∀ r ∈ preserved, r ≠ 7 := by decide
    rw [ga,setReg,ite_eq_right (ne r hr)]
  by_cases full : z.q.buf.length = capacity
  · rw [ite_eq_left full] at pa
    exact ⟨a,pa.walk,.inl ⟨full,h.work.along pa sa,ha,h.below,regs⟩⟩
  rw [ite_eq_right full] at pa
  obtain ⟨b,pb,gb⟩ := remaining pa.toAt
  rw [regs.done,regs.length] at pb
  have sb : stackPtr b = stackPtr a := by change gpr b 4 = _; rw [gb]; rfl
  have hb := ha.same pb.mem
  by_cases more : used < bs.length
  · rw [ite_eq_left more] at pb
    refine ⟨b,pa.walk.join pb.walk,.inr (.inl ⟨more,(h.work.along pa sa).along pb sb,
      hb,h.below,?_,?_,?_,?_,?_⟩)⟩
    · rw [gb]; exact regs.done
    · rw [gb]; exact regs.length
    · rw [gb]; exact regs.pointer
    · rw [gb]; exact regs.base
    · rw [gb,ga]; rfl
  rw [ite_eq_right more] at pb
  have finished := Nat.le_of_not_gt more
  have eq := Nat.le_antisymm live.done finished
  obtain ⟨c,pc,gc⟩ := successCode pb.toAt
  obtain ⟨t,wt,out,mem,result⟩ := ((h.work.along pa sa).along pb sb).returnCode pc gc
  refine ⟨t,pa.walk.join (pb.walk.join wt),.inr (.inr
    ⟨hb.same mem,out,((h.work.along pa sa).along pb sb).writes.join (.still mem),
      .inr ⟨eq,live.finished finished,?_⟩⟩)⟩
  rw [result,gb,← regs.length,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  rfl

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Bio
