import Harness.Proofs.ProcessScrubCleanWalk
import Harness.Proofs.HighLinesGuard
import Harness.Proofs.ServiceHttpResponseStack
import Harness.Proofs.ProcessTransportCursorWalk

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighHttp
attribute [local instance] SiteScope.noFill
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu
open Secure (globalEnd)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] [StackModel σ] {s t u : X86.State σ} {w : Word}

theorem enterFrame [Separate σ] (h : Saved s 0x1bda 6 [w])
    (height : globalEnd + 8*33 ≤ (stackPtr s).toNat) : ∃ t, ProtectedWalk s t ∧ ResponseStack s t w := by
  obtain ⟨a,pa,sa,ca⟩ := save h 0x1bdb 5 1 (pinned1bda h.wide)
    (op1bda h.wide).step (op1bda h.wide).writes rfl
  obtain ⟨b,pb,gb⟩ := (ProtectedPath.start (savedAt pa)).edit (op := op1bdb h.wide) 0x1bde 5
    (gpr a 4) (pinned1bdb h.wide) pa.rip rfl rfl
  have sp : stackPtr b = stackPtr a := by change gpr b 4 = _; rw [gb]; rfl
  have fb : Saved b 0x1bde 5 [gpr s 5,w] :=
    ⟨pb.mapped,pb.wide,pb.ready,pb.ip,pa.bank.same sp pb.mem⟩
  obtain ⟨c,pc,sc,cc⟩ := save fb 0x1be0 15 2 (pinned1bde h.wide)
    (op1bde h.wide).step (op1bde h.wide).writes rfl
  obtain ⟨d,pd,sd,cd⟩ := save pc 0x1be2 14 2 (pinned1be0 h.wide)
    (op1be0 h.wide).step (op1be0 h.wide).writes rfl
  obtain ⟨e,pe,se,ce⟩ := save pd 0x1be4 13 2 (pinned1be2 h.wide)
    (op1be2 h.wide).step (op1be2 h.wide).writes rfl
  obtain ⟨f,pf,sf,cf⟩ := save pe 0x1be6 12 2 (pinned1be4 h.wide)
    (op1be4 h.wide).step (op1be4 h.wide).writes rfl
  obtain ⟨g,pg,sg,cg⟩ := save pf 0x1be7 3 1 (pinned1be6 h.wide)
    (op1be6 h.wide).step (op1be6 h.wide).writes rfl
  obtain ⟨t,pt,gt⟩ := (ProtectedPath.start (savedAt pg)).edit (op := op1be7 h.wide) 0x1beb 4
    (gpr g 4 - 56) (pinned1be7 h.wide) pg.rip rfl rfl
  have saved : Keep s b [4,5] := by
    intro j off
    have n5 : j ≠ 5 := by simp at off; exact off.2
    rw [gb,setReg,ite_eq_right n5]
    exact sa.saved j (by simp at off ⊢; exact off.1)
  have rest := (((sc.add sd).add se).add sf).add sg
  have ptr : stackPtr t = stackPtr g - 56 := by
    change gpr t 4 = _; rw [gt]; rfl
  have gsp : stackPtr t + 56 = stackPtr g := by rw [ptr,BitVec.sub_add_cancel]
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
  have step1bda := CertStep.ofStep (savedAt h) (op1bda h.wide)
    ⟨h.rip,h.bank.room⟩ (pinned1bda h.wide) (by decide) (by rw [pa.rip]; decide) sa.single
  have step1bde := CertStep.ofStep (savedAt fb) (op1bde h.wide)
    ⟨fb.rip,fb.bank.room⟩ (pinned1bde h.wide) (by decide) (by rw [pc.rip]; decide) sc.single
  have step1be0 := CertStep.ofStep (savedAt pc) (op1be0 h.wide)
    ⟨pc.rip,pc.bank.room⟩ (pinned1be0 h.wide) (by decide) (by rw [pd.rip]; decide) sd.single
  have step1be2 := CertStep.ofStep (savedAt pd) (op1be2 h.wide)
    ⟨pd.rip,pd.bank.room⟩ (pinned1be2 h.wide) (by decide) (by rw [pe.rip]; decide) se.single
  have step1be4 := CertStep.ofStep (savedAt pe) (op1be4 h.wide)
    ⟨pe.rip,pe.bank.room⟩ (pinned1be4 h.wide) (by decide) (by rw [pf.rip]; decide) sf.single
  have step1be6 := CertStep.ofStep (savedAt pf) (op1be6 h.wide)
    ⟨pf.rip,pf.bank.room⟩ (pinned1be6 h.wide) (by decide) (by rw [pg.rip]; decide) sg.single
  have a1 := sa.rsp
  have a2 := sc.rsp
  have a3 := sd.rsp
  have a4 := se.rsp
  have a5 := sf.rsp
  have a6 := sg.rsp
  rw [sp] at a2
  change Launch.Machine.srcEnd + 264 ≤ (stackPtr s).toNat at height
  have walk := (((((((HighLines.stackStep step1bda pa.rip ca (by omega)).join pb.safe).join
    (HighLines.stackStep step1bde pc.rip cc (by omega))).join
    (HighLines.stackStep step1be0 pd.rip cd (by omega))).join
    (HighLines.stackStep step1be2 pe.rip ce (by omega))).join
    (HighLines.stackStep step1be4 pf.rip cf (by omega))).join
    (HighLines.stackStep step1be6 pg.rip cg (by omega))).join pt.safe
  refine ⟨t,walk,walk.walk.forget,pt.toAt,?_,?_,?_,?_,?_,?_⟩
  · rw [gsp]
    exact ⟨sfloor,upper.move (.still (lo := 0) pt.mem) (Nat.le_refl _)⟩
  · rw [gsp,show (48 : Word) = 40 + 8 by rfl,← BitVec.add_assoc,plus,sp,sa.one]
  · have sa' : (stackPtr a).toNat + 8 = (stackPtr s).toNat := sa.rsp
    have rest' : (stackPtr g).toNat + 40 = (stackPtr b).toNat := rest.rsp
    rw [sp] at rest'
    rw [gsp]
    omega
  · rw [bp,← plus,ptr,BitVec.sub_eq_add_neg,BitVec.add_assoc]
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

theorem leaveFrame (h : At s 0x2164)
    (ptr : stackPtr s + 56 + 48 = stackPtr root)
    (lo : floor ≤ (stackPtr s + 56).toNat)
    (frame : Upper s (stackPtr s + 56) (slots root w))
    (target : w.toNat < memoryLimit σ)
    (safe : SafeReturn w) (away : HighLines.SafePC w) : ∃ u, ProtectedWalk s u ∧ ResponseLeft root s u w := by
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start h).edit (op := op2164 h.wide) 0x2167 0
    ((dword s 13).setWidth 64) (pinned2164 h.wide) h.ip rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := op2167 h.wide) 0x216b 4
    (gpr a 4 + 56) (pinned2167 h.wide) pa.ip rfl rfl
  have sp : stackPtr b = stackPtr s + 56 := by change gpr b 4 = _; rw [gb,ga]; rfl
  have fb : Saved b 0x216b 0 (slots root w) := by
    refine ⟨pb.mapped,pb.wide,pb.ready,pb.ip,?_,?_⟩
    · rw [sp]; exact lo
    · rw [sp]; exact frame.move (.still (lo := 0) pb.mem) (Nat.le_refl _)
  obtain ⟨c,pc,sc⟩ := restore fb 0x216c 3 1 (pinned216b h.wide)
    (op216b h.wide).step (op216b h.wide).writes rfl
  obtain ⟨d,pd,sd⟩ := restore pc 0x216e 12 2 (pinned216c h.wide)
    (op216c h.wide).step (op216c h.wide).writes rfl
  obtain ⟨e,pe,se⟩ := restore pd 0x2170 13 2 (pinned216e h.wide)
    (op216e h.wide).step (op216e h.wide).writes rfl
  obtain ⟨f,pf,sf⟩ := restore pe 0x2172 14 2 (pinned2170 h.wide)
    (op2170 h.wide).step (op2170 h.wide).writes rfl
  obtain ⟨g,pg,sg⟩ := restore pf 0x2174 15 2 (pinned2172 h.wide)
    (op2172 h.wide).step (op2172 h.wide).writes rfl
  obtain ⟨z,pz,sz⟩ := restore pg 0x2175 5 1 (pinned2174 h.wide)
    (op2174 h.wide).step (op2174 h.wide).writes rfl
  obtain ⟨u,last⟩ := done pz target (pinned2175 h.wide)
  have back := ((((sc.toAscent.add sd.toAscent).add se.toAscent).add sf.toAscent).add
    sg.toAscent).add sz.toAscent
  have pop : stackPtr z = stackPtr b + 48 := back.rsp
  have step216b := CertStep.ofStep (savedAt fb) (op216b h.wide)
    ⟨fb.rip,fb.bank.used.1⟩ (pinned216b h.wide) (by decide) (by rw [pc.rip]; decide) sc.step
  have step216c := CertStep.ofStep (savedAt pc) (op216c h.wide)
    ⟨pc.rip,pc.bank.used.1⟩ (pinned216c h.wide) (by decide) (by rw [pd.rip]; decide) sd.step
  have step216e := CertStep.ofStep (savedAt pd) (op216e h.wide)
    ⟨pd.rip,pd.bank.used.1⟩ (pinned216e h.wide) (by decide) (by rw [pe.rip]; decide) se.step
  have step2170 := CertStep.ofStep (savedAt pe) (op2170 h.wide)
    ⟨pe.rip,pe.bank.used.1⟩ (pinned2170 h.wide) (by decide) (by rw [pf.rip]; decide) sf.step
  have step2172 := CertStep.ofStep (savedAt pf) (op2172 h.wide)
    ⟨pf.rip,pf.bank.used.1⟩ (pinned2172 h.wide) (by decide) (by rw [pg.rip]; decide) sg.step
  have step2174 := CertStep.ofStep (savedAt pg) (op2174 h.wide)
    ⟨pg.rip,pg.bank.used.1⟩ (pinned2174 h.wide) (by decide) (by rw [pz.rip]; decide) sz.step
  have ret := CertStep.ofStep (savedAt pz) (op2175 h.wide)
    ⟨⟨pz.rip,pz.bank.used.1⟩,by rw [pz.bank.top]; exact target⟩ (pinned2175 h.wide)
    (by decide) (by rw [last.rip,pz.bank.top]; exact safe.edge 0x2175) last.step
  have popPath := (((((pb.safe.join (HighLines.fixedStep step216b pc.rip sc.mem)).join
    (HighLines.fixedStep step216c pd.rip sd.mem)).join
    (HighLines.fixedStep step216e pe.rip se.mem)).join
    (HighLines.fixedStep step2170 pf.rip sf.mem)).join
    (HighLines.fixedStep step2172 pg.rip sg.mem)).join
    (HighLines.fixedStep step2174 pz.rip sz.mem)
  have tail := (HighLines.returnStep ret last.mem).guarded
    (by rw [last.rip,pz.bank.top]; exact away)
  have walk := popPath.join tail
  refine ⟨u,walk,walk.walk.forget,
    last.rip.trans pz.bank.top,last.ready,last.mem.trans (back.mem.trans pb.mem),
    by rw [last.rsp,pop,sp,ptr],?_,?_⟩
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

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighHttp
