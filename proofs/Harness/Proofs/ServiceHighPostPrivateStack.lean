import Harness.Proofs.ServiceHttpStack
import Harness.Proofs.ServiceHighPostPrivateStep

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPost.Private
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu
open Launch.Machine (pushFrameStep)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t u : X86.State σ} {i j n : Nat} {vs : List Word} {w : Word}

private theorem pushed [Separate σ] {v : Word} (h : Saved s i (n+1) vs)
    (p : Pushed s t j v) :
    Saved t j n (v :: vs) ∧ Descent s t 1 ∧
      Binary.Change s t (stackPtr t).toNat (stackPtr s).toNat := by
  obtain ⟨frame,go⟩ := pushFrameStep h p.step p.ready p.rip p.keep p.sp p.slot p.mem
  have ch := Binary.store p.mem (Nat.le_trans h.bank.room.low MemoryLayout.limit_le)
  have end_ : (stackPtr t).toNat + 8 = (stackPtr s).toNat := go.rsp
  rw [← p.sp] at ch
  exact ⟨frame,go,ch.expand (Nat.le_refl _) (Nat.le_of_eq end_)⟩

def Opening (s t : X86.State σ) : Prop :=
  ∃ a, Pushed s a 0x1a83 (gpr s 5) ∧ ProtectedWalk a t

omit [DataModel σ] in
theorem Opening.join (h : Opening s t) (path : ProtectedWalk t u) : Opening s u := by
  obtain ⟨a,step,rest⟩ := h
  exact ⟨a,step,rest.join path⟩

omit [DataModel σ] in
theorem Opening.forget (h : Opening s t) : Binary.Walk s t := by
  obtain ⟨a,step,rest⟩ := h
  exact (walk_one step.step).join rest.walk.forget

theorem prologue [StackModel σ] [Separate σ] (h : Saved s 0x1a82 6 [w])
    (high : Secure.globalEnd + 1496 + 272 ≤ (stackPtr s).toNat) :
    ∃ t, Entry s t w ∧ Opening s t := by
  obtain ⟨a,ea⟩ := ((savedAt h).site (pinned1a82 h.wide)).pushReg h.bank.room 0x1a83 5 1
    (op1a82 h.wide).step (op1a82 h.wide).writes rfl rfl rfl
  obtain ⟨pa,sa,ca⟩ := Private.pushed h ea
  obtain ⟨b,pb,gb⟩ := (ProtectedPath.start (savedAt pa)).edit (op := op1a83 h.wide) 0x1a86 5
    (gpr a 4) (pinned1a83 h.wide) pa.rip rfl rfl
  have sp : stackPtr b = stackPtr a := by change gpr b 4 = _; rw [gb]; rfl
  have fb : Saved b 0x1a86 5 [gpr s 5,w] :=
    ⟨pb.mapped,pb.wide,pb.ready,pb.ip,pa.bank.same sp pb.mem⟩
  obtain ⟨c,ec⟩ := ((savedAt fb).site (pinned1a86 h.wide)).pushReg fb.bank.room 0x1a88 15 2
    (op1a86 h.wide).step (op1a86 h.wide).writes rfl rfl rfl
  have wc := CertStep.ofStep (savedAt fb) (op1a86 h.wide) ⟨fb.rip,fb.bank.room⟩
    (pinned1a86 h.wide) (by decide) (by rw [ec.rip]; decide) ec.step
  obtain ⟨pc,sc,cc⟩ := Private.pushed fb ec
  obtain ⟨d,ed⟩ := ((savedAt pc).site (pinned1a88 h.wide)).pushReg pc.bank.room 0x1a8a 14 2
    (op1a88 h.wide).step (op1a88 h.wide).writes rfl rfl rfl
  have wd := CertStep.ofStep (savedAt pc) (op1a88 h.wide) ⟨pc.rip,pc.bank.room⟩
    (pinned1a88 h.wide) (by decide) (by rw [ed.rip]; decide) ed.step
  obtain ⟨pd,sd,cd⟩ := Private.pushed pc ed
  obtain ⟨e,ee⟩ := ((savedAt pd).site (pinned1a8a h.wide)).pushReg pd.bank.room 0x1a8c 13 2
    (op1a8a h.wide).step (op1a8a h.wide).writes rfl rfl rfl
  have we := CertStep.ofStep (savedAt pd) (op1a8a h.wide) ⟨pd.rip,pd.bank.room⟩
    (pinned1a8a h.wide) (by decide) (by rw [ee.rip]; decide) ee.step
  obtain ⟨pe,se,ce⟩ := Private.pushed pd ee
  obtain ⟨f,ef⟩ := ((savedAt pe).site (pinned1a8c h.wide)).pushReg pe.bank.room 0x1a8e 12 2
    (op1a8c h.wide).step (op1a8c h.wide).writes rfl rfl rfl
  have wf := CertStep.ofStep (savedAt pe) (op1a8c h.wide) ⟨pe.rip,pe.bank.room⟩
    (pinned1a8c h.wide) (by decide) (by rw [ef.rip]; decide) ef.step
  obtain ⟨pf,sf,cf⟩ := Private.pushed pe ef
  obtain ⟨g,eg⟩ := ((savedAt pf).site (pinned1a8e h.wide)).pushReg pf.bank.room 0x1a8f 3 1
    (op1a8e h.wide).step (op1a8e h.wide).writes rfl rfl rfl
  have wg := CertStep.ofStep (savedAt pf) (op1a8e h.wide) ⟨pf.rip,pf.bank.room⟩
    (pinned1a8e h.wide) (by decide) (by rw [eg.rip]; decide) eg.step
  obtain ⟨pg,sg,cg⟩ := Private.pushed pf eg
  obtain ⟨t,pt,gt⟩ := (ProtectedPath.start (savedAt pg)).edit (op := op1a8f h.wide) 0x1a96 4
    (gpr g 4 - 0x5a8) (pinned1a8f h.wide) pg.rip rfl rfl
  have saved : Keep s b [4,5] := by
    intro j off
    have n5 : j ≠ 5 := by simp at off; exact off.2
    rw [gb,setReg,ite_eq_right n5]
    exact sa.saved j (by simp at off ⊢; exact off.1)
  have rest := (((sc.add sd).add se).add sf).add sg
  have ptr : stackPtr t = stackPtr g - 0x5a8 := by
    change gpr t 4 = _; rw [gt]; rfl
  have gsp : stackPtr t + 0x5a8 = stackPtr g := by rw [ptr,BitVec.sub_add_cancel]
  have bp : gpr t 5 = stackPtr b := by
    have : gpr t 5 = gpr g 5 := by rw [gt]; rfl
    rw [this,rest.saved 5 (by decide),gb,sp]
    rfl
  have plus : stackPtr g + 40 = stackPtr b := by
    apply BitVec.eq_of_toNat_eq
    have size : (stackPtr g).toNat + 40 = (stackPtr b).toNat := rest.rsp
    have := (stackPtr b).isLt
    rw [BitVec.toNat_add_of_lt] <;> simp only [show (40 : Word).toNat = 40 by rfl] <;> omega
  have sfloor := pg.bank.free.low
  have upper := pg.bank.used
  rw [sf.saved 3 (by decide),se.saved 3 (by decide),sd.saved 3 (by decide),
    sc.saved 3 (by decide),saved 3 (by decide),
    se.saved 12 (by decide),sd.saved 12 (by decide),sc.saved 12 (by decide),saved 12 (by decide),
    sd.saved 13 (by decide),sc.saved 13 (by decide),saved 13 (by decide),
    sc.saved 14 (by decide),saved 14 (by decide),saved 15 (by decide)] at upper
  have a1 : (stackPtr a).toNat + 8 = (stackPtr s).toNat := sa.rsp
  have a2 : (stackPtr c).toNat + 8 = (stackPtr b).toNat := sc.rsp
  have a3 : (stackPtr d).toNat + 8 = (stackPtr c).toNat := sd.rsp
  have a4 : (stackPtr e).toNat + 8 = (stackPtr d).toNat := se.rsp
  have a5 : (stackPtr f).toNat + 8 = (stackPtr e).toNat := sf.rsp
  have a6 : (stackPtr g).toNat + 8 = (stackPtr f).toNat := sg.rsp
  rw [sp] at a2
  have w1 := localWrite wc cc (by omega) ec.rip
  have w2 := localWrite wd cd (by omega) ed.rip
  have w3 := localWrite we ce (by omega) ee.rip
  have w4 := localWrite wf cf (by omega) ef.rip
  have w5 := localWrite wg cg (by omega) eg.rip
  have path : Opening s t :=
    ⟨a,ea,pb.safe.join (w1.join (w2.join (w3.join (w4.join (w5.join pt.safe)))))⟩
  refine ⟨t,⟨path.forget,pt.toAt,?_,?_,?_,?_,?_,?_⟩,path⟩
  · rw [gsp]
    exact ⟨sfloor,upper.move (.still (lo := 0) pt.mem) (Nat.le_refl _)⟩
  · rw [gsp,show (48 : Word) = 40 + 8 by rfl,← BitVec.add_assoc,plus,sp,sa.one]
  · have sa' : (stackPtr a).toNat + 8 = (stackPtr s).toNat := sa.rsp
    have rest' : (stackPtr g).toNat + 40 = (stackPtr b).toNat := rest.rsp
    rw [sp] at rest'
    rw [gsp]
    omega
  · rw [stackBuf,bp,← plus,ptr,BitVec.sub_eq_add_neg,BitVec.add_assoc]
    rfl
  · intro j off
    have nz : j ≠ 4 := by simp at off; exact off.1
    rw [gt,setReg,ite_eq_right nz,rest.saved _ (by simpa using nz)]
    exact saved _ off
  · rw [gsp]
    exact (((((((ca.expand (by omega) (Nat.le_refl _)).then (.still pb.mem)).then
      (cc.expand (by omega) (by rw [sp]; omega))).then (cd.expand (by omega) (by omega))).then
      (ce.expand (by omega) (by omega))).then (cf.expand (by omega) (by omega))).then
      (cg.expand (Nat.le_refl _) (by omega))).then (.still pt.mem)

variable {root : X86.State σ}

theorem epilogue [StackModel σ] (h : At s 0x1b97)
    (ptr : stackPtr s + 0x5a8 + 48 = stackPtr root)
    (lo : floor ≤ (stackPtr s + 0x5a8).toNat)
    (frame : Upper s (stackPtr s + 0x5a8) (slots root (pcAt 0x4aed)))
    : ∃ u, Left root s u (pcAt 0x4aed) ∧ ProtectedWalk s u := by
  have target : (pcAt 0x4aed).toNat < memoryLimit σ := Nat.lt_of_lt_of_le (by decide) h.wide
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start h).edit (op := op1b97 h.wide) 0x1b99 0
    ((dword s 3).setWidth 64) (pinned1b97 h.wide) h.ip rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := op1b99 h.wide) 0x1ba0 4
    (gpr a 4 + 0x5a8) (pinned1b99 h.wide) pa.ip rfl rfl
  have sp : stackPtr b = stackPtr s + 0x5a8 := by change gpr b 4 = _; rw [gb,ga]; rfl
  have fb : Saved b 0x1ba0 0 (slots root (pcAt 0x4aed)) := by
    refine ⟨pb.mapped,pb.wide,pb.ready,pb.ip,?_,?_⟩
    · rw [sp]; exact lo
    · rw [sp]; exact frame.move (.still (lo := 0) pb.mem) (Nat.le_refl _)
  obtain ⟨c,pc,sc⟩ := restore fb 0x1ba1 3 1 (pinned1ba0 h.wide)
    (op1ba0 h.wide).step (op1ba0 h.wide).writes rfl
  obtain ⟨d,pd,sd⟩ := restore pc 0x1ba3 12 2 (pinned1ba1 h.wide)
    (op1ba1 h.wide).step (op1ba1 h.wide).writes rfl
  obtain ⟨e,pe,se⟩ := restore pd 0x1ba5 13 2 (pinned1ba3 h.wide)
    (op1ba3 h.wide).step (op1ba3 h.wide).writes rfl
  obtain ⟨f,pf,sf⟩ := restore pe 0x1ba7 14 2 (pinned1ba5 h.wide)
    (op1ba5 h.wide).step (op1ba5 h.wide).writes rfl
  obtain ⟨g,pg,sg⟩ := restore pf 0x1ba9 15 2 (pinned1ba7 h.wide)
    (op1ba7 h.wide).step (op1ba7 h.wide).writes rfl
  obtain ⟨z,pz,sz⟩ := restore pg 0x1baa 5 1 (pinned1ba9 h.wide)
    (op1ba9 h.wide).step (op1ba9 h.wide).writes rfl
  obtain ⟨u,last⟩ := done pz target (pinned1baa h.wide)
  have wc := CertStep.ofStep (savedAt fb) (op1ba0 h.wide) ⟨fb.rip,fb.bank.used.1⟩
    (pinned1ba0 h.wide) (by decide) (by rw [pc.rip]; decide) sc.step
  have wd := CertStep.ofStep (savedAt pc) (op1ba1 h.wide) ⟨pc.rip,pc.bank.used.1⟩
    (pinned1ba1 h.wide) (by decide) (by rw [pd.rip]; decide) sd.step
  have we := CertStep.ofStep (savedAt pd) (op1ba3 h.wide) ⟨pd.rip,pd.bank.used.1⟩
    (pinned1ba3 h.wide) (by decide) (by rw [pe.rip]; decide) se.step
  have wf := CertStep.ofStep (savedAt pe) (op1ba5 h.wide) ⟨pe.rip,pe.bank.used.1⟩
    (pinned1ba5 h.wide) (by decide) (by rw [pf.rip]; decide) sf.step
  have wg := CertStep.ofStep (savedAt pf) (op1ba7 h.wide) ⟨pf.rip,pf.bank.used.1⟩
    (pinned1ba7 h.wide) (by decide) (by rw [pg.rip]; decide) sg.step
  have wz := CertStep.ofStep (savedAt pg) (op1ba9 h.wide) ⟨pg.rip,pg.bank.used.1⟩
    (pinned1ba9 h.wide) (by decide) (by rw [pz.rip]; decide) sz.step
  have ret := CertStep.ofStep (savedAt pz) (op1baa h.wide)
    ⟨⟨pz.rip,pz.bank.used.1⟩,by rw [pz.bank.top]; exact target⟩
    (pinned1baa h.wide) (by decide) (by rw [last.rip,pz.bank.top]; decide) last.step
  have w1 := unchanged wc sc.mem pc.rip
  have w2 := unchanged wd sd.mem pd.rip
  have w3 := unchanged we se.mem pe.rip
  have w4 := unchanged wf sf.mem pf.rip
  have w5 := unchanged wg sg.mem pg.rip
  have w6 := unchanged wz sz.mem pz.rip
  have w7 := unchanged ret last.mem (last.rip.trans pz.bank.top)
  have path := pb.safe.join (w1.join (w2.join (w3.join (w4.join (w5.join (w6.join w7))))))
  have back := ((((sc.toAscent.add sd.toAscent).add se.toAscent).add sf.toAscent).add
    sg.toAscent).add sz.toAscent
  have pop : stackPtr z = stackPtr b + 48 := back.rsp
  refine ⟨u,⟨path.walk.forget,
    last.rip.trans pz.bank.top,last.ready,last.mem.trans (back.mem.trans pb.mem),
    by rw [last.rsp,pop,sp,ptr],?_,?_⟩,path⟩
  · intro j member
    rw [last.keep j (by simpa using untouchedSP member)]
    simp only [preserved,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with h|h|h|h|h|h <;> subst j
    · rw [sz.keep 3 (by decide),sg.keep 3 (by decide),sf.keep 3 (by decide),
        se.keep 3 (by decide),sd.keep 3 (by decide),sc.set]
    · exact sz.set
    · rw [sz.keep 12 (by decide),sg.keep 12 (by decide),sf.keep 12 (by decide),
        se.keep 12 (by decide),sd.set]
    · rw [sz.keep 13 (by decide),sg.keep 13 (by decide),sf.keep 13 (by decide),se.set]
    · rw [sz.keep 14 (by decide),sg.keep 14 (by decide),sf.set]
    · rw [sz.keep 15 (by decide),sg.set]
  · rw [last.keep 0 (by decide),sz.keep 0 (by decide),sg.keep 0 (by decide),
      sf.keep 0 (by decide),se.keep 0 (by decide),sd.keep 0 (by decide),
      sc.keep 0 (by decide),gb,ga]
    rfl

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPost.Private
