import Harness.Proofs.ProcessTransportPollStableWalk
import Harness.Proofs.ProcessTransportPollReturn
import Harness.Proofs.ProcessTransportProtectedRestore

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll.Trace
attribute [local instance] SiteScope.noFill
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu
local notation "Fr" => Launch.Machine.Frame

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] [StackModel σ] {s t : X86.State σ}
    {n : Nat} {vs : List Word}

theorem ackRestore (root : X86.State σ)
    (p : Fr s 0xf72 n (gpr root 3 :: gpr root 14 :: gpr root 5 :: vs))
    (live : ∀ j ∈ ([12,13,15] : List Reg), gpr s j = gpr root j) :
    ∃ t, Fr t 0xf76 0 vs ∧ PollWalk 0 s t ∧ Kept root t ∧
      stackPtr t = stackPtr s + 8 + 8 + 8 ∧ t.external = s.external := by
  have h : At s 0xf72 := ⟨p.mapped,p.ready,p.wide,p.rip⟩
  obtain ⟨a,ra,ia,ea⟩ := (h.site (pinnedf72 p.wide)).popReg p.bank.used.1
    0xf73 3 1 (opf72 p.wide).step (opf72 p.wide).writes rfl rfl rfl
  have pa := p.pop ra ia ea.mem ea.rsp
  have ha : At a 0xf73 := ⟨pa.mapped,ra,p.wide,ia⟩
  obtain ⟨b,rb,ib,eb⟩ := (ha.site (pinnedf73 p.wide)).popReg pa.bank.used.1
    0xf75 14 2 (opf73 p.wide).step (opf73 p.wide).writes rfl rfl rfl
  have pb := pa.pop rb ib eb.mem eb.rsp
  have hb : At b 0xf75 := ⟨pb.mapped,rb,p.wide,ib⟩
  obtain ⟨t,rt,it,et⟩ := (hb.site (pinnedf75 p.wide)).popReg pb.bank.used.1
    0xf76 5 1 (opf75 p.wide).step (opf75 p.wide).writes rfl rfl rfl
  have a₁ := CertStep.ofStep h (opf72 p.wide) ⟨h.ip,p.bank.used.1⟩ (pinnedf72 p.wide)
    (by decide) (by rw [ia]; decide) ea.step
  have a₂ := CertStep.ofStep ha (opf73 p.wide) ⟨ha.ip,pa.bank.used.1⟩ (pinnedf73 p.wide)
    (by decide) (by rw [ib]; decide) eb.step
  have a₃ := CertStep.ofStep hb (opf75 p.wide) ⟨hb.ip,pb.bank.used.1⟩ (pinnedf75 p.wide)
    (by decide) (by rw [it]; decide) et.step
  refine ⟨t,pb.pop rt it et.mem et.rsp,
    (((PollWalk.read a₁ ea.mem ia).join (PollWalk.read a₂ eb.mem ib)).join (PollWalk.read a₃ et.mem it)),?_,
    by rw [et.rsp,eb.rsp,ea.rsp]; rfl,et.mem.trans (eb.mem.trans ea.mem)⟩
  intro j hj
  by_cases bp : j = 5
  · subst j; exact et.set.trans pb.bank.top
  have rest : ∀ j ∈ preserved, j ≠ 5 → j ∉ ([4,5] : List Reg) := by decide
  rw [et.keep j (rest j hj bp)]
  by_cases high : j = 14
  · subst j; exact eb.set.trans pa.bank.top
  have low : ∀ j ∈ preserved, j ≠ 14 → j ∉ ([4,14] : List Reg) := by decide
  rw [eb.keep j (low j hj high)]
  by_cases bx : j = 3
  · subst j; exact ea.set.trans p.bank.top
  have plain : ∀ j ∈ preserved, j ≠ 5 → j ≠ 14 → j ≠ 3 →
      j ∉ ([4,3] : List Reg) ∧ j ∈ ([12,13,15] : List Reg) := by decide
  obtain ⟨outside,inside⟩ := plain j hj bp high bx
  exact (ea.keep j outside).trans (live j inside)

theorem ackReturn (p : Fr s 0xf76 n (pcAt 0x9e9 :: vs)) :
    ∃ t, Fr t 0x9e9 0 vs ∧ PollWalk 0 s t ∧ Kept s t ∧
      stackPtr t = stackPtr s + 8 ∧ t.external = s.external := by
  have h : At s 0xf76 := ⟨p.mapped,p.ready,p.wide,p.rip⟩
  obtain ⟨t,last⟩ := ret (h.site (pinnedf76 p.wide)) p.bank.used.1
    (by rw [p.bank.top]; exact Nat.lt_of_lt_of_le (by decide) p.wide) rfl rfl
  exact ⟨t,p.pop last.ready (last.rip.trans p.bank.top) last.mem last.rsp,
    PollWalk.read (.ofStep h (opf76 p.wide)
      ⟨⟨h.ip,p.bank.used.1⟩,by rw [p.bank.top]; exact Nat.lt_of_lt_of_le (by decide) p.wide⟩
      (pinnedf76 p.wide) (by decide) (by rw [last.rip,p.bank.top]; decide) last.step) last.mem (last.rip.trans p.bank.top),
    singleKept last.keep,last.rsp,last.mem⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll.Trace
