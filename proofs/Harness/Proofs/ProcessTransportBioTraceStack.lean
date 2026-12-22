import Harness.Proofs.ProcessTransportBioTraceChecks
import Harness.Proofs.ProcessScrubCleanWalk
import Harness.Proofs.ProcessTransportBioWork
import Harness.Proofs.ProcessTransportProtectedStableSpec
import Harness.Proofs.ProcessScrubWrite

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Bio
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu
attribute [local instance] SiteScope.noFill
local notation "Fr" => Launch.Machine.Frame

section
variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] [StackModel σ]
    {s root : X86.State σ} {n j : Nat} {vs : List Word}

theorem protectXenter [Separate σ] (p : Fr s 0xc3b (n+7) vs)
    (push : StablePush) (room : Launch.Machine.srcEnd + 56 ≤ (stackPtr s).toNat) :
    ∃ t, Saves s t 0xc49 n 56 (xsave s vs) ∧ SenderWalk (stackPtr s).toNat s t := by
  have entry : At s 0xc3b := ⟨p.mapped,p.ready,p.wide,p.rip⟩
  obtain ⟨a,ea⟩ := (entry.site (pinnedc3b p.wide)).pushReg p.bank.room 0xc3c 5 1
    (opc3b p.wide).step (opc3b p.wide).writes rfl rfl rfl
  obtain ⟨qa,_,_⟩ := Clock.pushedFrame p ea
  have atA : At a 0xc3c := ⟨qa.mapped,qa.ready,p.wide,qa.rip⟩
  obtain ⟨b,pb,gb⟩ := (StablePath.start (top := 0) atA).edit (op := opc3c p.wide) 0xc3f 5 (gpr a 4)
    (pinnedc3c p.wide) atA.ip rfl rfl
  have hb := startSaves p ea pb.forget gb
  obtain ⟨c,ec⟩ := (hb.here.site (pinnedc3f p.wide)).pushReg hb.frame.bank.room 0xc41 15 2
    (opc3f p.wide).step (opc3f p.wide).writes rfl rfl rfl
  have hc := hb.more 15 (by decide) ec
  obtain ⟨d,ed⟩ := (hc.here.site (pinnedc41 p.wide)).pushReg hc.frame.bank.room 0xc43 14 2
    (opc41 p.wide).step (opc41 p.wide).writes rfl rfl rfl
  have hd := hc.more 14 (by decide) ed
  obtain ⟨e,ee⟩ := (hd.here.site (pinnedc43 p.wide)).pushReg hd.frame.bank.room 0xc45 13 2
    (opc43 p.wide).step (opc43 p.wide).writes rfl rfl rfl
  have he := hd.more 13 (by decide) ee
  obtain ⟨f,ef⟩ := (he.here.site (pinnedc45 p.wide)).pushReg he.frame.bank.room 0xc47 12 2
    (opc45 p.wide).step (opc45 p.wide).writes rfl rfl rfl
  have hf := he.more 12 (by decide) ef
  obtain ⟨g,eg⟩ := (hf.here.site (pinnedc47 p.wide)).pushReg hf.frame.bank.room 0xc48 3 1
    (opc47 p.wide).step (opc47 p.wide).writes rfl rfl rfl
  have hg := hf.more 3 (by decide) eg
  obtain ⟨h,eh⟩ := (hg.here.site (pinnedc48 p.wide)).pushReg hg.frame.bank.room 0xc49 0 1
    (opc48 p.wide).step (opc48 p.wide).writes rfl rfl rfl
  have ca := CertStep.ofStep entry (opc3b p.wide) ⟨entry.ip,p.bank.room⟩
    (pinnedc3b p.wide) (by decide) (by rw [ea.rip]; decide) ea.step
  have cc := CertStep.ofStep hb.here (opc3f p.wide) ⟨hb.here.ip,hb.frame.bank.room⟩
    (pinnedc3f p.wide) (by decide) (by rw [ec.rip]; decide) ec.step
  have cd := CertStep.ofStep hc.here (opc41 p.wide) ⟨hc.here.ip,hc.frame.bank.room⟩
    (pinnedc41 p.wide) (by decide) (by rw [ed.rip]; decide) ed.step
  have ce := CertStep.ofStep hd.here (opc43 p.wide) ⟨hd.here.ip,hd.frame.bank.room⟩
    (pinnedc43 p.wide) (by decide) (by rw [ee.rip]; decide) ee.step
  have cf := CertStep.ofStep he.here (opc45 p.wide) ⟨he.here.ip,he.frame.bank.room⟩
    (pinnedc45 p.wide) (by decide) (by rw [ef.rip]; decide) ef.step
  have cg := CertStep.ofStep hf.here (opc47 p.wide) ⟨hf.here.ip,hf.frame.bank.room⟩
    (pinnedc47 p.wide) (by decide) (by rw [eg.rip]; decide) eg.step
  have ch := CertStep.ofStep hg.here (opc48 p.wide) ⟨hg.here.ip,hg.frame.bank.room⟩
    (pinnedc48 p.wide) (by decide) (by rw [eh.rip]; decide) eh.step
  obtain ⟨wa,xa⟩ := push ca ea (by omega) (by decide)
  obtain ⟨wc,xc⟩ := push cc ec (by have := hb.sp; omega) (by decide)
  obtain ⟨wd,xd⟩ := push cd ed (by have := hc.sp; omega) (by decide)
  obtain ⟨we,xe⟩ := push ce ee (by have := hd.sp; omega) (by decide)
  obtain ⟨wf,xf⟩ := push cf ef (by have := he.sp; omega) (by decide)
  obtain ⟨wg,xg⟩ := push cg eg (by have := hf.sp; omega) (by decide)
  obtain ⟨wh,xh⟩ := push ch eh (by have := hg.sp; omega) (by decide)
  have stable := xa.join (pb.stable.mono (Nat.zero_le _))
  have stable := stable.join (xc.mono (by have := hb.sp; omega))
  have stable := stable.join (xd.mono (by have := hc.sp; omega))
  have stable := stable.join (xe.mono (by have := hd.sp; omega))
  have stable := stable.join (xf.mono (by have := he.sp; omega))
  have stable := stable.join (xg.mono (by have := hf.sp; omega))
  have stable := stable.join (xh.mono (by have := hg.sp; omega))
  exact ⟨h,hg.more 0 (by decide) eh,wa.join (pb.safe.join
    (wc.join (wd.join (we.join (wf.join (wg.join wh)))))),stable⟩

theorem protectXret (p : Fr s 0xcea n (pcAt j :: vs)) (limit : (pcAt j).toNat < memoryLimit σ)
    (safe : SafeReturn (pcAt j)) (ordinary : ProtectedOffset j) :
    ∃ t, Fr t j 0 vs ∧ SenderWalk 0 s t ∧ stackPtr t = stackPtr s + 8 ∧
      t.external = s.external ∧ Keep s t [4] := by
  obtain ⟨t,last⟩ := ret (p.site (c := ⟨0xcea,[0xc3]⟩) (pinnedcea p.wide)) p.bank.used.1
    (by rw [p.bank.top]; exact limit) rfl rfl
  have a : At s 0xcea := ⟨p.mapped,p.ready,p.wide,p.rip⟩
  have cert := CertStep.ofStep a (opcea p.wide)
    ⟨⟨p.rip,p.bank.used.1⟩,by rw [p.bank.top]; exact limit⟩ (pinnedcea p.wide)
    (by decide) (by rw [last.rip,p.bank.top]; exact safe.edge 0xcea) last.step
  exact ⟨t,p.pop last.ready (last.rip.trans p.bank.top) last.mem last.rsp,
    ⟨ProtectedWalk.one (zone := SiteScope.noFill) cert (.still last.mem) (by
      unfold ProtectedTarget
      rw [last.rip,p.bank.top]
      exact ⟨ordinary.1,ordinary.2.1,fun eq => (ordinary.2.2 eq).elim⟩),
      .still last.step last.mem⟩,last.rsp,last.mem,last.keep⟩

theorem protectXleave (p : Fr s 0xcdc n (xsave root (pcAt j :: vs)))
    (limit : (pcAt j).toNat < memoryLimit σ)
    (safe : SafeReturn (pcAt j)) (ordinary : ProtectedOffset j) :
    ∃ t, Fr t j 0 vs ∧ SenderWalk 0 s t ∧
      stackPtr t = stackPtr s + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 ∧
      t.external = s.external ∧ gpr t 0 = gpr s 0 ∧ Kept root t := by
  have a : At s 0xcdc := ⟨p.mapped,p.ready,p.wide,p.rip⟩
  obtain ⟨b,hb,gb⟩ := (StablePath.start (top := 0) a).edit (op := opcdc p.wide) 0xce0 4
    (gpr s 4 + 8) (pinnedcdc p.wide) p.rip rfl rfl
  have sp : stackPtr b = stackPtr s + 8 := by change gpr b 4 = _; rw [gb]; rfl
  unfold xsave at p
  have q := p.pop hb.ready hb.ip hb.mem sp
  obtain ⟨a0,p0,s0⟩ := Launch.Machine.popFrame q
    (c := ⟨0xce0,[0x5b]⟩) (pinnedce0 p.wide)
    0xce1 3 1 (opce0 p.wide).step (opce0 p.wide).writes rfl rfl rfl
  obtain ⟨a1,p1,s1⟩ := Launch.Machine.popFrame p0
    (c := ⟨0xce1,[0x41,0x5c]⟩) (pinnedce1 p.wide)
    0xce3 12 2 (opce1 p.wide).step (opce1 p.wide).writes rfl rfl rfl
  obtain ⟨a2,p2,s2⟩ := Launch.Machine.popFrame p1
    (c := ⟨0xce3,[0x41,0x5d]⟩) (pinnedce3 p.wide)
    0xce5 13 2 (opce3 p.wide).step (opce3 p.wide).writes rfl rfl rfl
  obtain ⟨a3,p3,s3⟩ := Launch.Machine.popFrame p2
    (c := ⟨0xce5,[0x41,0x5e]⟩) (pinnedce5 p.wide)
    0xce7 14 2 (opce5 p.wide).step (opce5 p.wide).writes rfl rfl rfl
  obtain ⟨a4,p4,s4⟩ := Launch.Machine.popFrame p3
    (c := ⟨0xce7,[0x41,0x5f]⟩) (pinnedce7 p.wide)
    0xce9 15 2 (opce7 p.wide).step (opce7 p.wide).writes rfl rfl rfl
  obtain ⟨a5,p5,s5⟩ := Launch.Machine.popFrame p4
    (c := ⟨0xce9,[0x5d]⟩) (pinnedce9 p.wide)
    0xcea 5 1 (opce9 p.wide).step (opce9 p.wide).writes rfl rfl rfl
  have w0 := CertStep.ofStep (s := b) (i := 0xce0)
    ⟨q.mapped,q.ready,p.wide,q.rip⟩ (opce0 p.wide) ⟨q.rip,q.bank.used.1⟩
    (pinnedce0 p.wide) (by decide) (by rw [p0.rip]; decide) s0.step
  have w1 := CertStep.ofStep (s := a0) (i := 0xce1)
    ⟨p0.mapped,p0.ready,p.wide,p0.rip⟩ (opce1 p.wide) ⟨p0.rip,p0.bank.used.1⟩
    (pinnedce1 p.wide) (by decide) (by rw [p1.rip]; decide) s1.step
  have w2 := CertStep.ofStep (s := a1) (i := 0xce3)
    ⟨p1.mapped,p1.ready,p.wide,p1.rip⟩ (opce3 p.wide) ⟨p1.rip,p1.bank.used.1⟩
    (pinnedce3 p.wide) (by decide) (by rw [p2.rip]; decide) s2.step
  have w3 := CertStep.ofStep (s := a2) (i := 0xce5)
    ⟨p2.mapped,p2.ready,p.wide,p2.rip⟩ (opce5 p.wide) ⟨p2.rip,p2.bank.used.1⟩
    (pinnedce5 p.wide) (by decide) (by rw [p3.rip]; decide) s3.step
  have w4 := CertStep.ofStep (s := a3) (i := 0xce7)
    ⟨p3.mapped,p3.ready,p.wide,p3.rip⟩ (opce7 p.wide) ⟨p3.rip,p3.bank.used.1⟩
    (pinnedce7 p.wide) (by decide) (by rw [p4.rip]; decide) s4.step
  have w5 := CertStep.ofStep (s := a4) (i := 0xce9)
    ⟨p4.mapped,p4.ready,p.wide,p4.rip⟩ (opce9 p.wide) ⟨p4.rip,p4.bank.used.1⟩
    (pinnedce9 p.wide) (by decide) (by rw [p5.rip]; decide) s5.step
  obtain ⟨t,pt,wt,st,mem,keep⟩ := protectXret p5 limit safe ordinary
  have w := wt.path
  have w := ProtectedWalk.cons w5 (.still s5.mem) (by
    unfold ProtectedTarget; rw [p5.rip]; exact ⟨by decide,by decide,fun eq => absurd eq (by decide)⟩) w
  have w := ProtectedWalk.cons w4 (.still s4.mem) (by
    unfold ProtectedTarget; rw [p4.rip]; exact ⟨by decide,by decide,fun eq => absurd eq (by decide)⟩) w
  have w := ProtectedWalk.cons w3 (.still s3.mem) (by
    unfold ProtectedTarget; rw [p3.rip]; exact ⟨by decide,by decide,fun eq => absurd eq (by decide)⟩) w
  have w := ProtectedWalk.cons w2 (.still s2.mem) (by
    unfold ProtectedTarget; rw [p2.rip]; exact ⟨by decide,by decide,fun eq => absurd eq (by decide)⟩) w
  have w := ProtectedWalk.cons w1 (.still s1.mem) (by
    unfold ProtectedTarget; rw [p1.rip]; exact ⟨by decide,by decide,fun eq => absurd eq (by decide)⟩) w
  have w := ProtectedWalk.cons w0 (.still s0.mem) (by
    unfold ProtectedTarget; rw [p0.rip]; exact ⟨by decide,by decide,fun eq => absurd eq (by decide)⟩) w
  have stable := hb.stable.join (.still s0.step s0.mem)
  have stable := stable.join (.still s1.step s1.mem)
  have stable := stable.join (.still s2.step s2.mem)
  have stable := stable.join (.still s3.step s3.mem)
  have stable := stable.join (.still s4.step s4.mem)
  have stable := stable.join (.still s5.step s5.mem)
  refine ⟨t,pt,⟨hb.safe.join w,stable.join wt.stable⟩,
    by rw [st,s5.rsp,s4.rsp,s3.rsp,s2.rsp,s1.rsp,s0.rsp,sp]; rfl,
    (((((((mem.trans s5.mem).trans s4.mem).trans s3.mem).trans s2.mem).trans s1.mem).trans s0.mem).trans hb.mem),
    by rw [keep 0 (by decide),s5.keep 0 (by decide),s4.keep 0 (by decide),s3.keep 0 (by decide),
      s2.keep 0 (by decide),s1.keep 0 (by decide),s0.keep 0 (by decide),gb]; rfl,?_⟩
  intro r hr
  simp only [preserved,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl
  · rw [keep 3 (by decide),s5.keep 3 (by decide),s4.keep 3 (by decide),s3.keep 3 (by decide),s2.keep 3 (by decide),s1.keep 3 (by decide),s0.set]
  · rw [keep 5 (by decide),s5.set]
  · rw [keep 12 (by decide),s5.keep 12 (by decide),s4.keep 12 (by decide),s3.keep 12 (by decide),s2.keep 12 (by decide),s1.set]
  · rw [keep 13 (by decide),s5.keep 13 (by decide),s4.keep 13 (by decide),s3.keep 13 (by decide),s2.set]
  · rw [keep 14 (by decide),s5.keep 14 (by decide),s4.keep 14 (by decide),s3.set]
  · rw [keep 15 (by decide),s5.keep 15 (by decide),s4.set]
end

section
variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
    {root s t a : X86.State σ} {i j k n : Nat} {vs : List Word} {val : Word}
variable [StackModel σ]

theorem Work.protectReturnCode (h : Work root s i n vs) (p : StablePath 0 s t 0xcdc)
    (r : gpr t = setReg (gpr s) 0 val) :
    ∃ u, SenderWalk 0 s u ∧ Binary.Returned root u Secure.dataStart ∧
      u.external = s.external ∧ gpr u 0 = val := by
  have sp : stackPtr t = stackPtr s := by change gpr t 4 = _; rw [r]; rfl
  obtain ⟨a,kept,f⟩ := (h.along (callbackPath p) sp).slots
  obtain ⟨u,pu,w,stack,m,ans,keep⟩ := protectXleave f
    (Nat.lt_of_lt_of_le (by decide) p.wide) (by decide) (by decide)
  have eq : stackPtr s + 56 = stackPtr root := by
    have e := congrArg (BitVec.ofNat 64) h.depth
    simp only [BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.setWidth_eq] at e
    exact e
  have mem := m.trans p.mem
  refine ⟨u,(readonly p).join w,⟨pu.ready,pu.rip.trans h.top.symm,?_,
    fun a ha => (keep a ha).trans (kept a ha),
    (h.writes.toChange.then (.still mem)).expand (Nat.le_refl _) h.high⟩,
    mem,by rw [ans,r]; rfl⟩
  rw [stack,sp,← eq]
  simp only [BitVec.add_assoc]
  rfl
end

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Bio
