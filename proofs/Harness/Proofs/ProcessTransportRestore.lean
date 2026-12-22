import Harness.Proofs.ProcessTransportCertSave

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 800000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu
local notation "Fr" => Launch.Machine.Frame

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t u root : X86.State σ}
    {i j k n depth : Nat} {vs : List Word}

variable [StackModel σ]

theorem pushRestore (p : Fr s 0xdd3 n
    (gpr root 3 :: gpr root 12 :: gpr root 14 :: gpr root 15 :: gpr root 5 :: pcAt j :: vs))
    (unchanged : gpr s 13 = gpr root 13) (limit : (pcAt j).toNat < 0x100100000)
    (safe : SafeReturn (pcAt j)) :
    ∃ t, Fr t j 0 vs ∧ CertWalk s t ∧ Kept root t ∧
      stackPtr t = stackPtr s + 48 ∧ gpr t 0 = gpr s 0 ∧ t.external = s.external := by
  have h0 : At s 0xdd3 := ⟨p.mapped,p.ready,p.wide,p.rip⟩
  obtain ⟨s0,r0,ip0,e0⟩ := (h0.site (pinneddd3 p.wide)).popReg p.bank.used.1
    0xdd4 3 1 (opdd3 p.wide).step (opdd3 p.wide).writes rfl rfl rfl
  have q0 := p.pop r0 ip0 e0.mem e0.rsp
  have c0 := CertStep.ofStep h0 (opdd3 p.wide) ⟨h0.ip,p.bank.used.1⟩ (pinneddd3 p.wide)
    (by decide) (by rw [ip0]; decide) e0.step
  have h1 : At s0 0xdd4 := ⟨q0.mapped,q0.ready,p.wide,q0.rip⟩
  obtain ⟨s1,r1,ip1,e1⟩ := (h1.site (pinneddd4 p.wide)).popReg q0.bank.used.1
    0xdd6 12 2 (opdd4 p.wide).step (opdd4 p.wide).writes rfl rfl rfl
  have q1 := q0.pop r1 ip1 e1.mem e1.rsp
  have c1 := CertStep.ofStep h1 (opdd4 p.wide) ⟨h1.ip,q0.bank.used.1⟩ (pinneddd4 p.wide)
    (by decide) (by rw [ip1]; decide) e1.step
  have h2 : At s1 0xdd6 := ⟨q1.mapped,q1.ready,p.wide,q1.rip⟩
  obtain ⟨s2,r2,ip2,e2⟩ := (h2.site (pinneddd6 p.wide)).popReg q1.bank.used.1
    0xdd8 14 2 (opdd6 p.wide).step (opdd6 p.wide).writes rfl rfl rfl
  have q2 := q1.pop r2 ip2 e2.mem e2.rsp
  have c2 := CertStep.ofStep h2 (opdd6 p.wide) ⟨h2.ip,q1.bank.used.1⟩ (pinneddd6 p.wide)
    (by decide) (by rw [ip2]; decide) e2.step
  have h3 : At s2 0xdd8 := ⟨q2.mapped,q2.ready,p.wide,q2.rip⟩
  obtain ⟨s3,r3,ip3,e3⟩ := (h3.site (pinneddd8 p.wide)).popReg q2.bank.used.1
    0xdda 15 2 (opdd8 p.wide).step (opdd8 p.wide).writes rfl rfl rfl
  have q3 := q2.pop r3 ip3 e3.mem e3.rsp
  have c3 := CertStep.ofStep h3 (opdd8 p.wide) ⟨h3.ip,q2.bank.used.1⟩ (pinneddd8 p.wide)
    (by decide) (by rw [ip3]; decide) e3.step
  have h4 : At s3 0xdda := ⟨q3.mapped,q3.ready,p.wide,q3.rip⟩
  obtain ⟨s4,r4,ip4,e4⟩ := (h4.site (pinneddda p.wide)).popReg q3.bank.used.1
    0xddb 5 1 (opdda p.wide).step (opdda p.wide).writes rfl rfl rfl
  have q4 := q3.pop r4 ip4 e4.mem e4.rsp
  have c4 := CertStep.ofStep h4 (opdda p.wide) ⟨h4.ip,q3.bank.used.1⟩ (pinneddda p.wide)
    (by decide) (by rw [ip4]; decide) e4.step
  have h : At s4 0xddb := ⟨q4.mapped,q4.ready,p.wide,q4.rip⟩
  have target : (stackTop s4).toNat < memoryLimit σ := by
    rw [q4.bank.top]
    exact Nat.lt_of_lt_of_le limit p.wide
  obtain ⟨t,retired⟩ := ret (h.site (pinnedddb p.wide)) q4.bank.used.1 target rfl rfl
  have last := CertStep.ofStep h (opddb p.wide) ⟨⟨h.ip,q4.bank.used.1⟩,target⟩
    (pinnedddb p.wide) (by decide) (by rw [retired.rip,q4.bank.top]; exact safe.edge _) retired.step
  refine ⟨t,q4.pop retired.ready (retired.rip.trans q4.bank.top) retired.mem retired.rsp,
    .cons c0 (.cons c1 (.cons c2 (.cons c3 (.cons c4 (.one last))))),?_,?_,?_,?_⟩
  · intro x hx
    simp only [preserved,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
    · rw [retired.keep 3 (by decide),e4.keep 3 (by decide),e3.keep 3 (by decide),
        e2.keep 3 (by decide),e1.keep 3 (by decide),e0.set,
        p.bank.top]
    · rw [retired.keep 5 (by decide),e4.set,q3.bank.top]
    · rw [retired.keep 12 (by decide),e4.keep 12 (by decide),e3.keep 12 (by decide),
        e2.keep 12 (by decide),e1.set,q0.bank.top]
    · rw [retired.keep 13 (by decide),e4.keep 13 (by decide),e3.keep 13 (by decide),
        e2.keep 13 (by decide),e1.keep 13 (by decide),e0.keep 13 (by decide),
        unchanged]
    · rw [retired.keep 14 (by decide),e4.keep 14 (by decide),e3.keep 14 (by decide),
        e2.set,q1.bank.top]
    · rw [retired.keep 15 (by decide),e4.keep 15 (by decide),e3.set,
        q2.bank.top]
  · rw [retired.rsp,e4.rsp,e3.rsp,e2.rsp,e1.rsp,e0.rsp]
    simp only [BitVec.add_assoc]
    rfl
  · rw [retired.keep 0 (by decide),e4.keep 0 (by decide),e3.keep 0 (by decide),
        e2.keep 0 (by decide),e1.keep 0 (by decide),e0.keep 0 (by decide)]
  · rw [retired.mem,e4.mem,e3.mem,e2.mem,e1.mem,e0.mem]

theorem sendRestore (p : Fr s 0x73a n
    (gpr root 3 :: gpr root 12 :: gpr root 13 :: gpr root 14 :: gpr root 15 :: gpr root 5 :: pcAt j :: vs))
    (limit : (pcAt j).toNat < 0x100100000)
    (safe : SafeReturn (pcAt j)) :
    ∃ t, Fr t j 0 vs ∧ CertWalk s t ∧ Kept root t ∧
      stackPtr t = stackPtr s + 56 ∧ gpr t 0 = gpr s 0 ∧ t.external = s.external := by
  have h0 : At s 0x73a := ⟨p.mapped,p.ready,p.wide,p.rip⟩
  obtain ⟨s0,r0,ip0,e0⟩ := (h0.site (pinned73a p.wide)).popReg p.bank.used.1
    0x73b 3 1 (op73a p.wide).step (op73a p.wide).writes rfl rfl rfl
  have q0 := p.pop r0 ip0 e0.mem e0.rsp
  have c0 := CertStep.ofStep h0 (op73a p.wide) ⟨h0.ip,p.bank.used.1⟩ (pinned73a p.wide)
    (by decide) (by rw [ip0]; decide) e0.step
  have h1 : At s0 0x73b := ⟨q0.mapped,q0.ready,p.wide,q0.rip⟩
  obtain ⟨s1,r1,ip1,e1⟩ := (h1.site (pinned73b p.wide)).popReg q0.bank.used.1
    0x73d 12 2 (op73b p.wide).step (op73b p.wide).writes rfl rfl rfl
  have q1 := q0.pop r1 ip1 e1.mem e1.rsp
  have c1 := CertStep.ofStep h1 (op73b p.wide) ⟨h1.ip,q0.bank.used.1⟩ (pinned73b p.wide)
    (by decide) (by rw [ip1]; decide) e1.step
  have h2 : At s1 0x73d := ⟨q1.mapped,q1.ready,p.wide,q1.rip⟩
  obtain ⟨s2,r2,ip2,e2⟩ := (h2.site (pinned73d p.wide)).popReg q1.bank.used.1
    0x73f 13 2 (op73d p.wide).step (op73d p.wide).writes rfl rfl rfl
  have q2 := q1.pop r2 ip2 e2.mem e2.rsp
  have c2 := CertStep.ofStep h2 (op73d p.wide) ⟨h2.ip,q1.bank.used.1⟩ (pinned73d p.wide)
    (by decide) (by rw [ip2]; decide) e2.step
  have h3 : At s2 0x73f := ⟨q2.mapped,q2.ready,p.wide,q2.rip⟩
  obtain ⟨s3,r3,ip3,e3⟩ := (h3.site (pinned73f p.wide)).popReg q2.bank.used.1
    0x741 14 2 (op73f p.wide).step (op73f p.wide).writes rfl rfl rfl
  have q3 := q2.pop r3 ip3 e3.mem e3.rsp
  have c3 := CertStep.ofStep h3 (op73f p.wide) ⟨h3.ip,q2.bank.used.1⟩ (pinned73f p.wide)
    (by decide) (by rw [ip3]; decide) e3.step
  have h4 : At s3 0x741 := ⟨q3.mapped,q3.ready,p.wide,q3.rip⟩
  obtain ⟨s4,r4,ip4,e4⟩ := (h4.site (pinned741 p.wide)).popReg q3.bank.used.1
    0x743 15 2 (op741 p.wide).step (op741 p.wide).writes rfl rfl rfl
  have q4 := q3.pop r4 ip4 e4.mem e4.rsp
  have c4 := CertStep.ofStep h4 (op741 p.wide) ⟨h4.ip,q3.bank.used.1⟩ (pinned741 p.wide)
    (by decide) (by rw [ip4]; decide) e4.step
  have h5 : At s4 0x743 := ⟨q4.mapped,q4.ready,p.wide,q4.rip⟩
  obtain ⟨s5,r5,ip5,e5⟩ := (h5.site (pinned743 p.wide)).popReg q4.bank.used.1
    0x744 5 1 (op743 p.wide).step (op743 p.wide).writes rfl rfl rfl
  have q5 := q4.pop r5 ip5 e5.mem e5.rsp
  have c5 := CertStep.ofStep h5 (op743 p.wide) ⟨h5.ip,q4.bank.used.1⟩ (pinned743 p.wide)
    (by decide) (by rw [ip5]; decide) e5.step
  have h : At s5 0x744 := ⟨q5.mapped,q5.ready,p.wide,q5.rip⟩
  have target : (stackTop s5).toNat < memoryLimit σ := by
    rw [q5.bank.top]
    exact Nat.lt_of_lt_of_le limit p.wide
  obtain ⟨t,retired⟩ := ret (h.site (pinned744 p.wide)) q5.bank.used.1 target rfl rfl
  have last := CertStep.ofStep h (op744 p.wide) ⟨⟨h.ip,q5.bank.used.1⟩,target⟩
    (pinned744 p.wide) (by decide) (by rw [retired.rip,q5.bank.top]; exact safe.edge _) retired.step
  refine ⟨t,q5.pop retired.ready (retired.rip.trans q5.bank.top) retired.mem retired.rsp,
    .cons c0 (.cons c1 (.cons c2 (.cons c3 (.cons c4 (.cons c5 (.one last)))))),?_,?_,?_,?_⟩
  · intro x hx
    simp only [preserved,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
    · rw [retired.keep 3 (by decide),e5.keep 3 (by decide),e4.keep 3 (by decide),
        e3.keep 3 (by decide),e2.keep 3 (by decide),e1.keep 3 (by decide),
        e0.set,p.bank.top]
    · rw [retired.keep 5 (by decide),e5.set,q4.bank.top]
    · rw [retired.keep 12 (by decide),e5.keep 12 (by decide),e4.keep 12 (by decide),
        e3.keep 12 (by decide),e2.keep 12 (by decide),e1.set,
        q0.bank.top]
    · rw [retired.keep 13 (by decide),e5.keep 13 (by decide),e4.keep 13 (by decide),
        e3.keep 13 (by decide),e2.set,q1.bank.top]
    · rw [retired.keep 14 (by decide),e5.keep 14 (by decide),e4.keep 14 (by decide),
        e3.set,q2.bank.top]
    · rw [retired.keep 15 (by decide),e5.keep 15 (by decide),e4.set,
        q3.bank.top]
  · rw [retired.rsp,e5.rsp,e4.rsp,e3.rsp,e2.rsp,e1.rsp,e0.rsp]
    simp only [BitVec.add_assoc]
    rfl
  · rw [retired.keep 0 (by decide),e5.keep 0 (by decide),e4.keep 0 (by decide),
        e3.keep 0 (by decide),e2.keep 0 (by decide),e1.keep 0 (by decide),
        e0.keep 0 (by decide)]
  · rw [retired.mem,e5.mem,e4.mem,e3.mem,e2.mem,e1.mem,e0.mem]

end JobChannel.HTTPS.Agent.ServiceElf.Transport
