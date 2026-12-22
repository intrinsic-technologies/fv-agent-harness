import Harness.Proofs.ProcessScrubCleanWalk
import Harness.Proofs.HighMainCertStablePath
import Harness.Proofs.ProcessTransportPollTailInterface
import Harness.Proofs.HighMainBootProtectCall
import Harness.Proofs.ProcessScrubWrite

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu
local notation "Fr" => Launch.Machine.Frame

attribute [local instance] SiteScope.noFill

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t u root : X86.State σ} {i j n : Nat} {vs : List Word}

private theorem dropProtectedScratch (h : Here root s i n vs) (p : CertPath s t j)
    (sp : stackPtr t = stackPtr s + 24) :
    Fr t j 0 (saves root vs) ∧ stackPtr t + 48 = stackPtr root := by
  obtain ⟨_,_,_,f⟩ := h.frame
  have depth := h.depth
  have high := f.bank.free.low
  have small := (stackPtr root).isLt
  have val : (stackPtr t).toNat = (stackPtr s).toNat + 24 := by
    rw [sp,BitVec.toNat_add_of_lt] <;> simp only [show (24 : Word).toNat = 24 by rfl] <;> omega
  refine ⟨⟨p.mapped,p.wide,p.ready,p.ip,?_,?_⟩,?_⟩
  · change floor ≤ (stackPtr t).toNat
    omega
  · rw [sp,show stackPtr s + 24 = stackPtr s + 8 + 8 + 8 by simp only [BitVec.add_assoc]; rfl]
    exact f.bank.used.2.2.2.2.2.2.move (Binary.Change.still (lo := 0) (hi := 0) p.mem)
      (Nat.zero_le _)
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add_of_lt] <;> simp only [show (48 : Word).toNat = 48 by rfl] <;> omega

variable [StackModel σ]

private theorem returnProtectedError (p : Fr s 0xb24 n
    (saves root (pcAt j :: vs)))
    (limit : (pcAt j).toNat < 0x100100000)
    (safe : SafeReturn (pcAt j)) (ordinary : ProtectedOffset j) :
    ∃ t, Fr t j 0 vs ∧ ProtectedWalk s t ∧ StableWalk 0 s t ∧ Kept root t ∧
      stackPtr t = stackPtr s + 56 ∧ gpr t 0 = gpr s 0 ∧ t.external = s.external := by
  unfold saves at p
  have h0 : At s 0xb24 := ⟨p.mapped,p.ready,p.wide,p.rip⟩
  obtain ⟨s0,r0,ip0,e0⟩ := (h0.site (pinnedb24 p.wide)).popReg p.bank.used.1
    0xb25 3 1 (opb24 p.wide).step (opb24 p.wide).writes rfl rfl rfl
  have q0 := p.pop r0 ip0 e0.mem e0.rsp
  have c0 := CertStep.ofStep h0 (opb24 p.wide) ⟨h0.ip,p.bank.used.1⟩ (pinnedb24 p.wide)
    (by decide) (by rw [ip0]; decide) e0.step
  have h1 : At s0 0xb25 := ⟨q0.mapped,q0.ready,p.wide,q0.rip⟩
  obtain ⟨s1,r1,ip1,e1⟩ := (h1.site (pinnedb25 p.wide)).popReg q0.bank.used.1
    0xb27 12 2 (opb25 p.wide).step (opb25 p.wide).writes rfl rfl rfl
  have q1 := q0.pop r1 ip1 e1.mem e1.rsp
  have c1 := CertStep.ofStep h1 (opb25 p.wide) ⟨h1.ip,q0.bank.used.1⟩ (pinnedb25 p.wide)
    (by decide) (by rw [ip1]; decide) e1.step
  have h2 : At s1 0xb27 := ⟨q1.mapped,q1.ready,p.wide,q1.rip⟩
  obtain ⟨s2,r2,ip2,e2⟩ := (h2.site (pinnedb27 p.wide)).popReg q1.bank.used.1
    0xb29 13 2 (opb27 p.wide).step (opb27 p.wide).writes rfl rfl rfl
  have q2 := q1.pop r2 ip2 e2.mem e2.rsp
  have c2 := CertStep.ofStep h2 (opb27 p.wide) ⟨h2.ip,q1.bank.used.1⟩ (pinnedb27 p.wide)
    (by decide) (by rw [ip2]; decide) e2.step
  have h3 : At s2 0xb29 := ⟨q2.mapped,q2.ready,p.wide,q2.rip⟩
  obtain ⟨s3,r3,ip3,e3⟩ := (h3.site (pinnedb29 p.wide)).popReg q2.bank.used.1
    0xb2b 14 2 (opb29 p.wide).step (opb29 p.wide).writes rfl rfl rfl
  have q3 := q2.pop r3 ip3 e3.mem e3.rsp
  have c3 := CertStep.ofStep h3 (opb29 p.wide) ⟨h3.ip,q2.bank.used.1⟩ (pinnedb29 p.wide)
    (by decide) (by rw [ip3]; decide) e3.step
  have h4 : At s3 0xb2b := ⟨q3.mapped,q3.ready,p.wide,q3.rip⟩
  obtain ⟨s4,r4,ip4,e4⟩ := (h4.site (pinnedb2b p.wide)).popReg q3.bank.used.1
    0xb2d 15 2 (opb2b p.wide).step (opb2b p.wide).writes rfl rfl rfl
  have q4 := q3.pop r4 ip4 e4.mem e4.rsp
  have c4 := CertStep.ofStep h4 (opb2b p.wide) ⟨h4.ip,q3.bank.used.1⟩ (pinnedb2b p.wide)
    (by decide) (by rw [ip4]; decide) e4.step
  have h5 : At s4 0xb2d := ⟨q4.mapped,q4.ready,p.wide,q4.rip⟩
  obtain ⟨s5,r5,ip5,e5⟩ := (h5.site (pinnedb2d p.wide)).popReg q4.bank.used.1
    0xb2e 5 1 (opb2d p.wide).step (opb2d p.wide).writes rfl rfl rfl
  have q5 := q4.pop r5 ip5 e5.mem e5.rsp
  have c5 := CertStep.ofStep h5 (opb2d p.wide) ⟨h5.ip,q4.bank.used.1⟩ (pinnedb2d p.wide)
    (by decide) (by rw [ip5]; decide) e5.step
  have h : At s5 0xb2e := ⟨q5.mapped,q5.ready,p.wide,q5.rip⟩
  have target : (stackTop s5).toNat < memoryLimit σ := by
    rw [q5.bank.top]
    exact Nat.lt_of_lt_of_le limit p.wide
  obtain ⟨t,retired⟩ := ret (h.site (pinnedb2e p.wide)) q5.bank.used.1 target rfl rfl
  have last := CertStep.ofStep h (opb2e p.wide) ⟨⟨h.ip,q5.bank.used.1⟩,target⟩
    (pinnedb2e p.wide) (by decide) (by rw [retired.rip,q5.bank.top]; exact safe.edge _) retired.step
  have dest := HighMain.BootTime.target (retired.rip.trans q5.bank.top) ordinary
  have pops : StableWalk 0 s s5 :=
    (StableWalk.still e0.step e0.mem).join ((StableWalk.still e1.step e1.mem).join
      ((StableWalk.still e2.step e2.mem).join ((StableWalk.still e3.step e3.mem).join
      ((StableWalk.still e4.step e4.mem).join (.still e5.step e5.mem)))))
  refine ⟨t,q5.pop retired.ready (retired.rip.trans q5.bank.top) retired.mem retired.rsp,
    .cons c0 (.still e0.mem) (HighMain.BootTime.target ip0)
      (.cons c1 (.still e1.mem) (HighMain.BootTime.target ip1)
      (.cons c2 (.still e2.mem) (HighMain.BootTime.target ip2)
      (.cons c3 (.still e3.mem) (HighMain.BootTime.target ip3)
      (.cons c4 (.still e4.mem) (HighMain.BootTime.target ip4)
      (.cons c5 (.still e5.mem) (HighMain.BootTime.target ip5)
      (.one last (.still retired.mem) dest)))))),
    pops.join (.still retired.step retired.mem),?_,?_,?_,?_⟩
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

private theorem jumpProtectedPush (p : Fr s 0xb7f n (saves root vs)) :
    ∃ t, Fr t 0xceb 0 vs ∧ ProtectedWalk s t ∧ StableWalk 0 s t ∧ Kept root t ∧
      stackPtr t = stackPtr s + 48 ∧ t.external = s.external := by
  unfold saves at p
  have h0 : At s 0xb7f := ⟨p.mapped,p.ready,p.wide,p.rip⟩
  obtain ⟨s0,r0,ip0,e0⟩ := (h0.site (pinnedb7f p.wide)).popReg p.bank.used.1
    0xb80 3 1 (opb7f p.wide).step (opb7f p.wide).writes rfl rfl rfl
  have q0 := p.pop r0 ip0 e0.mem e0.rsp
  have c0 := CertStep.ofStep h0 (opb7f p.wide) ⟨h0.ip,p.bank.used.1⟩ (pinnedb7f p.wide)
    (by decide) (by rw [ip0]; decide) e0.step
  have h1 : At s0 0xb80 := ⟨q0.mapped,q0.ready,p.wide,q0.rip⟩
  obtain ⟨s1,r1,ip1,e1⟩ := (h1.site (pinnedb80 p.wide)).popReg q0.bank.used.1
    0xb82 12 2 (opb80 p.wide).step (opb80 p.wide).writes rfl rfl rfl
  have q1 := q0.pop r1 ip1 e1.mem e1.rsp
  have c1 := CertStep.ofStep h1 (opb80 p.wide) ⟨h1.ip,q0.bank.used.1⟩ (pinnedb80 p.wide)
    (by decide) (by rw [ip1]; decide) e1.step
  have h2 : At s1 0xb82 := ⟨q1.mapped,q1.ready,p.wide,q1.rip⟩
  obtain ⟨s2,r2,ip2,e2⟩ := (h2.site (pinnedb82 p.wide)).popReg q1.bank.used.1
    0xb84 13 2 (opb82 p.wide).step (opb82 p.wide).writes rfl rfl rfl
  have q2 := q1.pop r2 ip2 e2.mem e2.rsp
  have c2 := CertStep.ofStep h2 (opb82 p.wide) ⟨h2.ip,q1.bank.used.1⟩ (pinnedb82 p.wide)
    (by decide) (by rw [ip2]; decide) e2.step
  have h3 : At s2 0xb84 := ⟨q2.mapped,q2.ready,p.wide,q2.rip⟩
  obtain ⟨s3,r3,ip3,e3⟩ := (h3.site (pinnedb84 p.wide)).popReg q2.bank.used.1
    0xb86 14 2 (opb84 p.wide).step (opb84 p.wide).writes rfl rfl rfl
  have q3 := q2.pop r3 ip3 e3.mem e3.rsp
  have c3 := CertStep.ofStep h3 (opb84 p.wide) ⟨h3.ip,q2.bank.used.1⟩ (pinnedb84 p.wide)
    (by decide) (by rw [ip3]; decide) e3.step
  have h4 : At s3 0xb86 := ⟨q3.mapped,q3.ready,p.wide,q3.rip⟩
  obtain ⟨s4,r4,ip4,e4⟩ := (h4.site (pinnedb86 p.wide)).popReg q3.bank.used.1
    0xb88 15 2 (opb86 p.wide).step (opb86 p.wide).writes rfl rfl rfl
  have q4 := q3.pop r4 ip4 e4.mem e4.rsp
  have c4 := CertStep.ofStep h4 (opb86 p.wide) ⟨h4.ip,q3.bank.used.1⟩ (pinnedb86 p.wide)
    (by decide) (by rw [ip4]; decide) e4.step
  have h5 : At s4 0xb88 := ⟨q4.mapped,q4.ready,p.wide,q4.rip⟩
  obtain ⟨s5,r5,ip5,e5⟩ := (h5.site (pinnedb88 p.wide)).popReg q4.bank.used.1
    0xb89 5 1 (opb88 p.wide).step (opb88 p.wide).writes rfl rfl rfl
  have q5 := q4.pop r5 ip5 e5.mem e5.rsp
  have c5 := CertStep.ofStep h5 (opb88 p.wide) ⟨h5.ip,q4.bank.used.1⟩ (pinnedb88 p.wide)
    (by decide) (by rw [ip5]; decide) e5.step
  have h : At s5 0xb89 := ⟨q5.mapped,q5.ready,p.wide,q5.rip⟩
  obtain ⟨t,pt,gt,_⟩ := (StablePath.start (top := 0) h).plain (op := opb89 p.wide) 0xceb
    (pinnedb89 p.wide) h.ip rfl rfl
  have sp : stackPtr t = stackPtr s5 := congrFun gt 4
  have pops : StableWalk 0 s s5 :=
    (StableWalk.still e0.step e0.mem).join ((StableWalk.still e1.step e1.mem).join
      ((StableWalk.still e2.step e2.mem).join ((StableWalk.still e3.step e3.mem).join
      ((StableWalk.still e4.step e4.mem).join (.still e5.step e5.mem)))))
  refine ⟨t,⟨pt.mapped,p.wide,pt.ready,pt.ip,q5.bank.same sp pt.mem⟩,
    .cons c0 (.still e0.mem) (HighMain.BootTime.target ip0)
      (.cons c1 (.still e1.mem) (HighMain.BootTime.target ip1)
      (.cons c2 (.still e2.mem) (HighMain.BootTime.target ip2)
      (.cons c3 (.still e3.mem) (HighMain.BootTime.target ip3)
      (.cons c4 (.still e4.mem) (HighMain.BootTime.target ip4)
      (.cons c5 (.still e5.mem) (HighMain.BootTime.target ip5) pt.safe))))),
    pops.join pt.stable,?_,?_,?_⟩
  · intro x hx
    rw [gt]
    simp only [preserved,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
    · rw [e5.keep 3 (by decide),e4.keep 3 (by decide),
        e3.keep 3 (by decide),e2.keep 3 (by decide),e1.keep 3 (by decide),
        e0.set,p.bank.top]
    · rw [e5.set,q4.bank.top]
    · rw [e5.keep 12 (by decide),e4.keep 12 (by decide),
        e3.keep 12 (by decide),e2.keep 12 (by decide),e1.set,
        q0.bank.top]
    · rw [e5.keep 13 (by decide),e4.keep 13 (by decide),
        e3.keep 13 (by decide),e2.set,q1.bank.top]
    · rw [e5.keep 14 (by decide),e4.keep 14 (by decide),
        e3.set,q2.bank.top]
    · rw [e5.keep 15 (by decide),e4.set,
        q3.bank.top]
  · rw [sp,e5.rsp,e4.rsp,e3.rsp,e2.rsp,e1.rsp,e0.rsp]
    simp only [BitVec.add_assoc]
    rfl
  · rw [pt.mem,e5.mem,e4.mem,e3.mem,e2.mem,e1.mem,e0.mem]

theorem Here.traceErrorExit (h : Here root s 0xb1b n (pcAt j :: vs))
    (limit : (pcAt j).toNat < 0x100100000) (safe : SafeReturn (pcAt j)) (ordinary : ProtectedOffset j) :
    ∃ t, Fr t j 0 vs ∧ ProtectedWalk s t ∧ StableWalk 0 s t ∧ Kept root t ∧ stackPtr t = stackPtr root + 8 ∧
      gpr t 0 = 0xffffffff ∧ t.external = s.external := by
  obtain ⟨_,_,_,f⟩ := h.frame
  have pos : At s 0xb1b := ⟨f.mapped,f.ready,f.wide,f.rip⟩
  obtain ⟨a,pa,ga⟩ := (StablePath.start (top := 0) pos).edit (op := opb1b f.wide) 0xb20 0 0xffffffff
    (pinnedb1b f.wide) pos.ip rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := opb20 f.wide) 0xb24 4 (gpr a 4 + 24)
    (pinnedb20 f.wide) pa.ip rfl rfl
  obtain ⟨fr,depth⟩ := dropProtectedScratch h pb.toCertPath (by change gpr b 4 = _; rw [gb,ga]; rfl)
  obtain ⟨t,ft,path,stable,saved,sp,value,mem⟩ := returnProtectedError fr limit safe ordinary
  exact ⟨t,ft,pb.safe.join path,pb.stable.join stable,saved,
    by rw [sp,show (56 : Word) = 48 + 8 by decide,← BitVec.add_assoc,depth],
    by rw [value,gb,ga]; rfl,mem.trans pb.mem⟩

theorem Here.tracePushExit (h : Here root s 0xb7b n vs) :
    ∃ t, Fr t 0xceb 0 vs ∧ ProtectedWalk s t ∧ StableWalk 0 s t ∧ Kept root t ∧ stackPtr t = stackPtr root ∧
      t.external = s.external := by
  obtain ⟨_,_,_,f⟩ := h.frame
  have pos : At s 0xb7b := ⟨f.mapped,f.ready,f.wide,f.rip⟩
  obtain ⟨a,pa,ga⟩ := (StablePath.start (top := 0) pos).edit (op := opb7b f.wide) 0xb7f 4
    (gpr s 4 + 24) (pinnedb7b f.wide) pos.ip rfl rfl
  obtain ⟨fr,depth⟩ := dropProtectedScratch h pa.toCertPath (by change gpr a 4 = _; rw [ga]; rfl)
  obtain ⟨t,ft,path,stable,saved,sp,mem⟩ := jumpProtectedPush fr
  exact ⟨t,ft,pa.safe.join path,pa.stable.join stable,saved,sp.trans depth,mem.trans pa.mem⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll
