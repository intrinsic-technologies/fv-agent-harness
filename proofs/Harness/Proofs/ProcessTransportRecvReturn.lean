import Harness.Proofs.ProcessTransportRecvStart

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Recv
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu
local notation "Fr" => Launch.Machine.Frame

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t : X86.State σ} {n : Nat} {vs : List Word}

variable [StackModel σ] {root : X86.State σ} {k : Nat}

omit [StackModel σ] in
theorem atFrame {i : Nat} (p : Fr s i n vs) : At s i := ⟨p.mapped,p.ready,p.wide,p.rip⟩

theorem afterUpdate (p : Fr s 0xed6 n vs) :
    ∃ t, CertPath s t 0xeda ∧ Fr t 0xeda n vs ∧ gpr t = gpr s := by
  have h : At s 0xed6 := ⟨p.mapped,p.ready,p.wide,p.rip⟩
  obtain ⟨t,pt,gt,_⟩ := (CertPath.start h).plain (op := oped6 p.wide) 0xeda
    (pinneded6 p.wide) h.ip rfl rfl
  exact ⟨t,pt,⟨pt.mapped,p.wide,pt.ready,pt.ip,p.bank.same (congrFun gt 4) pt.mem⟩,gt⟩

theorem finish (p : Fr s 0xeda n (savedWords root (pcAt k::vs)))
    (limit : (pcAt k).toNat < memoryLimit σ) (safe : SafeReturn (pcAt k))
    (depth : (stackPtr s).toNat + 40 = (stackPtr root).toNat)
    (r13 : gpr s 13 = gpr root 13) :
    ∃ t, CertWalk s t ∧ Fr t k 0 vs ∧ stackPtr t = stackPtr root + 8 ∧
      t.external = s.external ∧ gpr t 0 = gpr s 3 ∧ Kept root t := by
  have h : At s 0xeda := ⟨p.mapped,p.ready,p.wide,p.rip⟩
  obtain ⟨a,pa,ga⟩ := (CertPath.start h).edit (op := opeda p.wide) 0xedd 0 (gpr s 3)
    (pinnededa p.wide) h.ip rfl rfl
  have sp : stackPtr a = stackPtr s := by change gpr a 4 = _; rw [ga]; rfl
  have fa : Fr a 0xedd n (savedWords root (pcAt k::vs)) :=
    ⟨pa.mapped,p.wide,pa.ready,pa.ip,p.bank.same sp pa.mem⟩
  unfold savedWords at fa
  obtain ⟨b,fb,sb⟩ := Launch.Machine.popFrame fa
    (c := ⟨0xedd,[0x5b]⟩) (pinnededd p.wide)
    0xede 3 1 (opedd p.wide).step (opedd p.wide).writes rfl rfl rfl
  obtain ⟨c,fc,sc⟩ := Launch.Machine.popFrame fb
    (c := ⟨0xede,[0x41,0x5c]⟩) (pinnedede p.wide)
    0xee0 12 2 (opede p.wide).step (opede p.wide).writes rfl rfl rfl
  obtain ⟨d,fd,sd⟩ := Launch.Machine.popFrame fc
    (c := ⟨0xee0,[0x41,0x5e]⟩) (pinnedee0 p.wide)
    0xee2 14 2 (opee0 p.wide).step (opee0 p.wide).writes rfl rfl rfl
  obtain ⟨e,fe,se⟩ := Launch.Machine.popFrame fd
    (c := ⟨0xee2,[0x41,0x5f]⟩) (pinnedee2 p.wide)
    0xee4 15 2 (opee2 p.wide).step (opee2 p.wide).writes rfl rfl rfl
  obtain ⟨f,ff,sf⟩ := Launch.Machine.popFrame fe
    (c := ⟨0xee4,[0x5d]⟩) (pinnedee4 p.wide)
    0xee5 5 1 (opee4 p.wide).step (opee4 p.wide).writes rfl rfl rfl
  obtain ⟨t,last⟩ := ret (ff.site (c := ⟨0xee5,[0xc3]⟩) (pinnedee5 p.wide)) ff.bank.used.1
    (by rw [ff.bank.top]; exact limit) rfl rfl
  have up := (((sb.toAscent.add sc.toAscent).add sd.toAscent).add se.toAscent).add sf.toAscent
  have base : stackPtr f = stackPtr root := by
    rw [up.rsp,sp,← BitVec.toNat_inj,BitVec.toNat_add_of_lt]
    · exact depth
    · change (stackPtr s).toNat + 40 < 2^64
      rw [depth]
      exact (stackPtr root).isLt
  have edgeedd := CertStep.ofStep (atFrame fa) (opedd p.wide)
    ⟨fa.rip,fa.bank.used.1⟩ (pinnededd p.wide) (by decide)
    (by rw [fb.rip]; decide) sb.step
  have edgeede := CertStep.ofStep (atFrame fb) (opede p.wide)
    ⟨fb.rip,fb.bank.used.1⟩ (pinnedede p.wide) (by decide)
    (by rw [fc.rip]; decide) sc.step
  have edgeee0 := CertStep.ofStep (atFrame fc) (opee0 p.wide)
    ⟨fc.rip,fc.bank.used.1⟩ (pinnedee0 p.wide) (by decide)
    (by rw [fd.rip]; decide) sd.step
  have edgeee2 := CertStep.ofStep (atFrame fd) (opee2 p.wide)
    ⟨fd.rip,fd.bank.used.1⟩ (pinnedee2 p.wide) (by decide)
    (by rw [fe.rip]; decide) se.step
  have edgeee4 := CertStep.ofStep (atFrame fe) (opee4 p.wide)
    ⟨fe.rip,fe.bank.used.1⟩ (pinnedee4 p.wide) (by decide)
    (by rw [ff.rip]; decide) sf.step
  have done := CertStep.ofStep (atFrame ff) (opee5 p.wide)
    ⟨⟨ff.rip,ff.bank.used.1⟩,by rw [ff.bank.top]; exact limit⟩ (pinnedee5 p.wide)
    (by decide) (by rw [last.rip,ff.bank.top]; exact safe.edge 0xee5) last.step
  refine ⟨t,pa.walk.join (.cons edgeedd (.cons edgeede (.cons edgeee0 (.cons edgeee2 (.cons edgeee4 (.one done)))))),
    ff.pop last.ready (last.rip.trans ff.bank.top) last.mem last.rsp,
    by rw [last.rsp,base],last.mem.trans (up.mem.trans pa.mem),?_,?_⟩
  · rw [last.keep 0 (by decide),sf.keep 0 (by decide),se.keep 0 (by decide),
      sd.keep 0 (by decide),sc.keep 0 (by decide),sb.keep 0 (by decide),ga]
    rfl
  intro j free
  simp only [preserved,List.mem_cons,List.not_mem_nil,or_false] at free
  rcases free with rfl|rfl|rfl|rfl|rfl|rfl
  · rw [last.keep 3 (by decide),sf.keep 3 (by decide),se.keep 3 (by decide),
      sd.keep 3 (by decide),sc.keep 3 (by decide),sb.set]
  · rw [last.keep 5 (by decide),sf.set]
  · rw [last.keep 12 (by decide),sf.keep 12 (by decide),se.keep 12 (by decide),
      sd.keep 12 (by decide),sc.set]
  · rw [last.keep 13 (by decide),sf.keep 13 (by decide),se.keep 13 (by decide),
      sd.keep 13 (by decide),sc.keep 13 (by decide),sb.keep 13 (by decide),ga]
    exact r13
  · rw [last.keep 14 (by decide),sf.keep 14 (by decide),se.keep 14 (by decide),sd.set]
  · rw [last.keep 15 (by decide),sf.keep 15 (by decide),se.set]

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Recv
