import Harness.Proofs.HighMainFrameSpec
import Harness.Proofs.HighMainFrameProtectedSpec
import Harness.Proofs.HighMainCertPath
import Harness.Proofs.ProcessScrubWrite
import Harness.Proofs.ProcessTransportColdGuard

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Http.Cpu
open ServiceElf.Ops
open Launch.Machine (srcEnd)

private theorem ordinaryTarget {σ : Type} [PhysicalMemory σ] {t : X86.State σ} {j : Nat}
    (ip : t.RIP = pcAt j)
    (ok : ProtectedOffset j := by decide) :
    ProtectedTarget t :=
  ⟨fun eq => ok.1 (ip.symm.trans eq),fun eq => ok.2.1 (ip.symm.trans eq),
    fun eq => False.elim (ok.2.2 (ip.symm.trans eq))⟩

section
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t : X86.State σ} {i j : Nat}

private theorem protectStore [DataModel σ] [Separate σ] {n : Nat} {v : BitVec n} {x : Word}
    (h : At s i) (st : PutBlock s t j x v) (cert : CertWalk s t) (above : srcEnd ≤ x.toNat)
    (diff : pcAt i ≠ pcAt j := by decide)
    (ok : ProtectedOffset j := by decide) :
    ProtectedWalk s t := by
  have single : CertStep s t := by
    cases cert with
    | nil => exact False.elim (diff (h.ip.symm.trans st.rip))
    | cons step _ =>
      cases CoreTransfer.deterministic st.next step.next
      exact step
  exact .one single (.stack st.change above) (ordinaryTarget st.rip ok)

private theorem initialStores (p : ProtectedWalk (zone := SiteScope.beforePage) s t) :
    PageStores s t := by
  induction p with
  | nil => exact .nil _
  | cons step write _ _ ih => exact .cons (BeforePage.step step) write.store ih

end

section
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  [DataModel σ] [StackModel σ] {root s o : X86.State σ} {w ra : Word}

section
attribute [local instance] SiteScope.beforePage

private theorem enterMain [Separate σ] (h : Saved s 0x4991 6 [w]) :
    ∃ t, Code.MainEntry s t w ∧ BeforePage s t ∧ PageStores s t := by
  obtain ⟨a,pa,sa,ca⟩ := save h 0x4992 5 1 (pinned4991 h.wide)
    (op4991 h.wide).step (op4991 h.wide).writes rfl
  obtain ⟨b,pb,gb⟩ := (ProtectedPath.start (savedAt pa)).edit (op := op4992 h.wide) 0x4995 5
    (gpr a 4) (pinned4992 h.wide) pa.rip rfl rfl
  have sp : stackPtr b = stackPtr a := by change gpr b 4 = _; rw [gb]; rfl
  have fb : Saved b 0x4995 5 [gpr s 5,w] :=
    ⟨pb.mapped,pb.wide,pb.ready,pb.ip,pa.bank.same sp pb.mem⟩
  obtain ⟨c,pc,sc,cc⟩ := save fb 0x4997 15 2 (pinned4995 h.wide)
    (op4995 h.wide).step (op4995 h.wide).writes rfl
  obtain ⟨d,pd,sd,cd⟩ := save pc 0x4999 14 2 (pinned4997 h.wide)
    (op4997 h.wide).step (op4997 h.wide).writes rfl
  obtain ⟨e,pe,se,ce⟩ := save pd 0x499b 13 2 (pinned4999 h.wide)
    (op4999 h.wide).step (op4999 h.wide).writes rfl
  obtain ⟨f,pf,sf,cf⟩ := save pe 0x499d 12 2 (pinned499b h.wide)
    (op499b h.wide).step (op499b h.wide).writes rfl
  obtain ⟨g,pg,sg,cg⟩ := save pf 0x499e 3 1 (pinned499d h.wide)
    (op499d h.wide).step (op499d h.wide).writes rfl
  obtain ⟨t,pt,gt⟩ := (ProtectedPath.start (savedAt pg)).edit (op := op499e h.wide) 0x49a2 4
    (gpr g 4 - 40) (pinned499e h.wide) pg.rip rfl rfl
  have wa := CertStep.ofStep (savedAt h) (op4991 h.wide) ⟨h.rip,h.bank.room⟩
    (pinned4991 h.wide) (by decide) (by rw [pa.rip]; decide) sa.single
  have wc := CertStep.ofStep (savedAt fb) (op4995 h.wide) ⟨fb.rip,fb.bank.room⟩
    (pinned4995 h.wide) (by decide) (by rw [pc.rip]; decide) sc.single
  have wd := CertStep.ofStep (savedAt pc) (op4997 h.wide) ⟨pc.rip,pc.bank.room⟩
    (pinned4997 h.wide) (by decide) (by rw [pd.rip]; decide) sd.single
  have we := CertStep.ofStep (savedAt pd) (op4999 h.wide) ⟨pd.rip,pd.bank.room⟩
    (pinned4999 h.wide) (by decide) (by rw [pe.rip]; decide) se.single
  have wf := CertStep.ofStep (savedAt pe) (op499b h.wide) ⟨pe.rip,pe.bank.room⟩
    (pinned499b h.wide) (by decide) (by rw [pf.rip]; decide) sf.single
  have wg := CertStep.ofStep (savedAt pf) (op499d h.wide) ⟨pf.rip,pf.bank.room⟩
    (pinned499d h.wide) (by decide) (by rw [pg.rip]; decide) sg.single
  have steps : CertWalk s t := .cons wa (pb.walk.join
    (.cons wc (.cons wd (.cons we (.cons wf (.cons wg pt.walk))))))
  have stores : PageStores s t := by
    have low : 0x100160390 ≤ floor := by decide
    refine .cons (BeforePage.step wa) (.above ca (Nat.le_trans low pa.bank.free.low)) ?_
    apply (initialStores pb.safe).join
    refine .cons (BeforePage.step wc) (.above cc (Nat.le_trans low pc.bank.free.low)) ?_
    refine .cons (BeforePage.step wd) (.above cd (Nat.le_trans low pd.bank.free.low)) ?_
    refine .cons (BeforePage.step we) (.above ce (Nat.le_trans low pe.bank.free.low)) ?_
    refine .cons (BeforePage.step wf) (.above cf (Nat.le_trans low pf.bank.free.low)) ?_
    exact .cons (BeforePage.step wg) (.above cg (Nat.le_trans low pg.bank.free.low))
      (initialStores pt.safe)
  have saved : Keep s b [4,5] := by
    intro j off
    have n5 : j ≠ 5 := by simp at off; exact off.2
    rw [gb,setReg,ite_eq_right n5]
    exact sa.saved j (by simp at off ⊢; exact off.1)
  have rest := (((sc.add sd).add se).add sf).add sg
  have ptr : stackPtr t = stackPtr g - 40 := by
    change gpr t 4 = _; rw [gt]; rfl
  have gsp : stackPtr t + 40 = stackPtr g := by rw [ptr,BitVec.sub_add_cancel]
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
  refine ⟨t,⟨steps.forget,pt.toAt,?_,?_,?_,?_,?_,?_⟩,steps,stores⟩
  · rw [gsp]
    exact ⟨sfloor,upper.move (.still (lo := 0) pt.mem) (Nat.le_refl _)⟩
  · rw [gsp,show (48 : Word) = 40 + 8 by rfl,← BitVec.add_assoc,plus,sp,sa.one]
  · have sa' : (stackPtr a).toNat + 8 = (stackPtr s).toNat := sa.rsp
    have rest' : (stackPtr g).toNat + 40 = (stackPtr b).toNat := rest.rsp
    rw [sp] at rest'
    rw [gsp]
    omega
  · rw [Code.locals,bp,← plus,ptr,BitVec.sub_eq_add_neg,BitVec.add_assoc]
    rfl
  · intro j off
    have nz : j ≠ 4 := by simp at off; exact off.1
    rw [gt,setReg,ite_eq_right nz,rest.saved _ (by simpa using nz)]
    exact saved _ off
  · rw [gsp]
    have a1 := sa.rsp
    have a2 := sc.rsp
    have a3 := sd.rsp
    have a4 := se.rsp
    have a5 := sf.rsp
    have a6 := sg.rsp
    rw [sp] at a2
    exact (((((((ca.expand (by omega) (Nat.le_refl _)).then (.still pb.mem)).then
      (cc.expand (by omega) (by rw [sp]; omega))).then (cd.expand (by omega) (by omega))).then
      (ce.expand (by omega) (by omega))).then (cf.expand (by omega) (by omega))).then
      (cg.expand (Nat.le_refl _) (by omega))).then (.still pt.mem)

end

private theorem leaveMain (h : At s 0x4be4)
    (ptr : stackPtr s + 40 + 48 = stackPtr root)
    (lo : floor ≤ (stackPtr s + 40).toNat)
    (frame : Upper s (stackPtr s + 40) (slots root (pcAt 0x13)))
    (target : (pcAt 0x13).toNat < memoryLimit σ) :
    ∃ u, Code.MainLeft root s u (pcAt 0x13) ∧ ProtectedWalk s u := by
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start h).edit (op := op4be4 h.wide) 0x4be7 0
    ((dword s 13).setWidth 64) (pinned4be4 h.wide) h.ip rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := op4be7 h.wide) 0x4beb 4
    (gpr a 4 + 40) (pinned4be7 h.wide) pa.ip rfl rfl
  have sp : stackPtr b = stackPtr s + 40 := by change gpr b 4 = _; rw [gb,ga]; rfl
  have fb : Saved b 0x4beb 0 (slots root (pcAt 0x13)) := by
    refine ⟨pb.mapped,pb.wide,pb.ready,pb.ip,?_,?_⟩
    · rw [sp]; exact lo
    · rw [sp]; exact frame.move (.still (lo := 0) pb.mem) (Nat.le_refl _)
  obtain ⟨c,pc,sc⟩ := restore fb 0x4bec 3 1 (pinned4beb h.wide)
    (op4beb h.wide).step (op4beb h.wide).writes rfl
  obtain ⟨d,pd,sd⟩ := restore pc 0x4bee 12 2 (pinned4bec h.wide)
    (op4bec h.wide).step (op4bec h.wide).writes rfl
  obtain ⟨e,pe,se⟩ := restore pd 0x4bf0 13 2 (pinned4bee h.wide)
    (op4bee h.wide).step (op4bee h.wide).writes rfl
  obtain ⟨f,pf,sf⟩ := restore pe 0x4bf2 14 2 (pinned4bf0 h.wide)
    (op4bf0 h.wide).step (op4bf0 h.wide).writes rfl
  obtain ⟨g,pg,sg⟩ := restore pf 0x4bf4 15 2 (pinned4bf2 h.wide)
    (op4bf2 h.wide).step (op4bf2 h.wide).writes rfl
  obtain ⟨z,pz,sz⟩ := restore pg 0x4bf5 5 1 (pinned4bf4 h.wide)
    (op4bf4 h.wide).step (op4bf4 h.wide).writes rfl
  obtain ⟨u,last⟩ := done pz target (pinned4bf5 h.wide)
  have wc := CertStep.ofStep (savedAt fb) (op4beb h.wide) ⟨fb.rip,fb.bank.used.1⟩
    (pinned4beb h.wide) (by decide) (by rw [pc.rip]; decide) sc.step
  have wd := CertStep.ofStep (savedAt pc) (op4bec h.wide) ⟨pc.rip,pc.bank.used.1⟩
    (pinned4bec h.wide) (by decide) (by rw [pd.rip]; decide) sd.step
  have we := CertStep.ofStep (savedAt pd) (op4bee h.wide) ⟨pd.rip,pd.bank.used.1⟩
    (pinned4bee h.wide) (by decide) (by rw [pe.rip]; decide) se.step
  have wf := CertStep.ofStep (savedAt pe) (op4bf0 h.wide) ⟨pe.rip,pe.bank.used.1⟩
    (pinned4bf0 h.wide) (by decide) (by rw [pf.rip]; decide) sf.step
  have wg := CertStep.ofStep (savedAt pf) (op4bf2 h.wide) ⟨pf.rip,pf.bank.used.1⟩
    (pinned4bf2 h.wide) (by decide) (by rw [pg.rip]; decide) sg.step
  have wz := CertStep.ofStep (savedAt pg) (op4bf4 h.wide) ⟨pg.rip,pg.bank.used.1⟩
    (pinned4bf4 h.wide) (by decide) (by rw [pz.rip]; decide) sz.step
  have retStep := CertStep.ofStep (savedAt pz) (op4bf5 h.wide)
    ⟨⟨pz.rip,pz.bank.used.1⟩,by rw [pz.bank.top]; exact target⟩ (pinned4bf5 h.wide)
    (by decide) (by rw [last.rip,pz.bank.top]; decide) last.step
  have steps : ProtectedWalk s u := by
    apply pb.safe.join
    refine .cons wc (.still sc.mem) (ordinaryTarget pc.rip) ?_
    refine .cons wd (.still sd.mem) (ordinaryTarget pd.rip) ?_
    refine .cons we (.still se.mem) (ordinaryTarget pe.rip) ?_
    refine .cons wf (.still sf.mem) (ordinaryTarget pf.rip) ?_
    refine .cons wg (.still sg.mem) (ordinaryTarget pg.rip) ?_
    refine .cons wz (.still sz.mem) (ordinaryTarget pz.rip) ?_
    exact .one retStep (.still last.mem) (ordinaryTarget (last.rip.trans pz.bank.top))
  have back := ((((sc.toAscent.add sd.toAscent).add se.toAscent).add sf.toAscent).add
    sg.toAscent).add sz.toAscent
  have pop : stackPtr z = stackPtr b + 48 := back.rsp
  refine ⟨u,⟨steps.walk.forget,
    last.rip.trans pz.bank.top,last.ready,last.mem.trans (back.mem.trans pb.mem),
    by rw [last.rsp,pop,sp,ptr],?_,?_⟩,steps⟩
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

private theorem enterFailure [Separate σ] (h : Saved s 0x4c0f 5 [ra])
    (above : Code.access.toNat + Code.accessSize + 32 ≤ (pushAddr s).toNat) :
    ∃ t, (srcEnd ≤ (pushAddr s).toNat → ProtectedWalk s t) ∧ CertWalk s t ∧
      CleanFrame t 0x4c17 ∧ Code.Failure.Stack s t ra ∧
      Binary.Change s t (pushAddr s).toNat (stackPtr s).toNat := by
  obtain ⟨a,pa,d,ch⟩ := save h 0x4c10 5 1 (pinned4c0f h.wide)
    (op4c0f h.wide).step (op4c0f h.wide).writes rfl
  obtain ⟨b,pb,gb⟩ := (ProtectedPath.start (savedAt pa)).edit (op := op4c10 h.wide) 0x4c13 5
    (gpr a 4) (pinned4c10 h.wide) pa.rip rfl rfl
  obtain ⟨t,pt,gt⟩ := pb.edit (op := op4c13 h.wide) 0x4c17 4 (gpr b 4 - 16)
    (pinned4c13 h.wide) pb.ip rfl rfl
  have addr : stackPtr a = pushAddr s := by
    rw [pushAddr,←d.one,BitVec.add_sub_cancel]
  have sp : stackPtr t = stackPtr a - 16 := by change gpr t 4 = _; rw [gt,gb]; rfl
  have size : (stackPtr t).toNat + 16 = (pushAddr s).toNat := by
    rw [sp,addr,BitVec.toNat_sub_of_le]
    · change (pushAddr s).toNat - 16 + 16 = _; omega
    · change 16 ≤ (pushAddr s).toNat; omega
  have bank : Bank t 2 [] := by
    refine ⟨?_,True.intro⟩
    rw [sp,show (16 : Word) = 8 + 8 by rfl,←BitVec.sub_sub]
    exact pa.bank.free.2.2.2.2.2.2.move (.still (lo := 0) (hi := 0) pt.mem)
  rw [addr] at ch
  have wa := CertStep.ofStep (savedAt h) (op4c0f h.wide) ⟨h.rip,h.bank.room⟩
    (pinned4c0f h.wide) (by decide) (by rw [pa.rip]; decide) d.single
  have protectedPush (high : srcEnd ≤ (pushAddr s).toNat) : ProtectedWalk s t :=
    .cons wa (.stack ch high) (ordinaryTarget pa.rip) pt.safe
  refine ⟨t,protectedPush,.cons wa pt.walk,⟨pt.mapped,pt.wide,pt.ready,pt.ip,bank⟩,
    ⟨?_,above,by rw [sp,BitVec.sub_add_cancel,addr],size,?_,?_⟩,
    ch.then (.still pt.mem)⟩
  · rw [←addr]; exact pa.bank.used.move (.still (lo := 0) pt.mem) (Nat.le_refl _)
  · rw [gt,gb]; exact addr
  · intro i hi ne
    have off := untouchedSP hi
    rw [gt,gb,setReg,ite_eq_right off,setReg,ite_eq_right ne]
    exact d.saved _ (by simpa using off)

private theorem leaveFailure (h : At s 0x4c68) (p : Code.Failure.Stack o s ra)
    (target : ra.toNat < memoryLimit σ) (safe : SafeReturn ra) :
    ∃ t, ((ra = pcAt 0x4bfb ∨ ra = pcAt 0x4c02) → ProtectedWalk s t) ∧
      CertWalk s t ∧ t.RIP = ra ∧ ReadyToStep t ∧ stackPtr t = stackPtr o + 8 ∧
      Kept o t ∧ t.external = s.external := by
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start h).edit (op := op4c68 h.wide) 0x4c6c 4 (gpr s 4 + 16)
    (pinned4c68 h.wide) h.ip rfl rfl
  have sp : stackPtr a = pushAddr o := by change gpr a 4 = _; rw [ga]; exact p.sp
  have frame : Saved a 0x4c6c 0 [gpr o 5,ra] := by
    refine ⟨pa.mapped,h.wide,pa.ready,pa.ip,?_,?_⟩
    · rw [sp]
      have hi := p.above
      change floor ≤ (pushAddr o).toNat
      exact Nat.le_trans (by decide) hi
    · rw [sp]; exact p.frame.move (.still (lo := 0) pa.mem) (Nat.le_refl _)
  obtain ⟨b,pb,back⟩ := restore frame 0x4c6d 5 1 (pinned4c6c h.wide)
    (op4c6c h.wide).step (op4c6c h.wide).writes rfl
  obtain ⟨t,last⟩ := done pb target (pinned4c6d h.wide)
  have wb := CertStep.ofStep (savedAt frame) (op4c6c h.wide) ⟨frame.rip,frame.bank.used.1⟩
    (pinned4c6c h.wide) (by decide) (by rw [pb.rip]; decide) back.step
  have retStep := CertStep.ofStep (savedAt pb) (op4c6d h.wide)
    ⟨⟨pb.rip,pb.bank.used.1⟩,by rw [pb.bank.top]; exact target⟩ (pinned4c6d h.wide)
    (by decide) (by rw [last.rip,pb.bank.top]; exact safe.edge _) last.step
  have protectedReturn (dest : ra = pcAt 0x4bfb ∨ ra = pcAt 0x4c02) : ProtectedWalk s t := by
    apply pa.safe.join
    refine .cons wb (.still back.mem) (ordinaryTarget pb.rip) ?_
    refine .one retStep (.still last.mem) ?_
    have ip := last.rip.trans pb.bank.top
    rcases dest with l | r
    · exact ordinaryTarget (ip.trans l)
    · exact ordinaryTarget (ip.trans r)
  refine ⟨t,protectedReturn,pa.walk.join (.cons wb (.one retStep)),last.rip.trans pb.bank.top,
    last.ready,?_,?_,last.mem.trans (back.mem.trans pa.mem)⟩
  · rw [last.rsp,back.rsp,sp,pushAddr,show BitVec.ofNat 64 (8*1) = 8 by rfl,BitVec.sub_add_cancel]
  · intro i hi
    have off := untouchedSP hi
    rw [last.keep _ (by simpa using off)]
    by_cases eq : i = 5
    · subst i; exact back.set
    · rw [back.keep _ (by simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]; exact ⟨off,eq⟩),
        ga,setReg,ite_eq_right off]
      exact p.saved i hi eq

end

theorem frame : Frame := by
  constructor
  · intro σ _ _ _ _ _ _ _ _ s h
    exact enterMain h
  · intro σ _ _ _ _ _ _ _ root s h ptr lo saved target
    obtain ⟨t,ret,path⟩ := leaveMain h ptr lo saved target
    exact ⟨t,ret,path.walk⟩
  · intro σ _ _ _ _ _ _ _ _ s ra h above
    obtain ⟨t,_,rest⟩ := enterFailure h above
    exact ⟨t,rest⟩
  · intro σ _ _ _ _ _ _ _ o s ra h saved target safe
    obtain ⟨t,_,rest⟩ := leaveFailure h saved target safe
    exact ⟨t,rest⟩
  · intro σ _ _ _ _ _ _ _ s h w lo
    obtain ⟨t,atT,st⟩ := Code.saveBudget h w lo
    exact ⟨t,atT,st,.one (.ofStep h (op4a20 h.wide) ⟨h.ip,w⟩ (pinned4a20 h.wide)
      (by decide) (by rw [st.rip]; decide) st.next)⟩
  · intro σ _ _ _ _ _ _ _ s h w lo
    obtain ⟨t,atT,st⟩ := Code.saveFlag h w lo
    exact ⟨t,atT,st,.one (.ofStep h (op4a48 h.wide) ⟨h.ip,w⟩ (pinned4a48 h.wide)
      (by decide) (by rw [st.rip]; decide) st.next)⟩
  · intro σ _ _ _ _ _ _ _ s h w lo
    obtain ⟨t,atT,st⟩ := Code.saveTurns h w lo
    exact ⟨t,atT,st,.one (.ofStep h (op4a88 h.wide) ⟨h.ip,w⟩ (pinned4a88 h.wide)
      (by decide) (by rw [st.rip]; decide) st.next)⟩
  · intro σ _ _ _ _ _ _ _ s h w lo
    obtain ⟨t,atT,st⟩ := Code.saveBegan h w lo
    exact ⟨t,atT,st,.one (.ofStep h (op4a8c h.wide) ⟨h.ip,w⟩ (pinned4a8c h.wide)
      (by decide) (by rw [st.rip]; decide) st.next)⟩
  · intro σ _ _ _ _ _ _ _ s h w lo
    obtain ⟨t,atT,st⟩ := Code.storeReplyTag h w lo
    exact ⟨t,atT,st,.one (.ofStep h (op4b16 h.wide) ⟨h.ip,w⟩ (pinned4b16 h.wide)
      (by decide) (by rw [st.rip]; decide) st.next)⟩
  · intro σ _ _ _ _ _ _ _ s h w lo
    obtain ⟨t,atT,st⟩ := Code.storeLengthByte h w lo
    exact ⟨t,atT,st,.one (.ofStep h (op4b25 h.wide) ⟨h.ip,w⟩ (pinned4b25 h.wide)
      (by decide) (by rw [st.rip]; decide) st.next)⟩
  · intro σ _ _ _ _ _ _ _ s h w lo
    obtain ⟨t,atT,st⟩ := Code.failureLast h w lo
    exact ⟨t,atT,st,.one (.ofStep h (op4c17 h.wide) ⟨h.ip,w⟩ (pinned4c17 h.wide)
      (by decide) (by rw [st.rip]; decide) st.next)⟩
  · intro σ _ _ _ _ _ _ _ s h w lo
    obtain ⟨t,atT,st⟩ := Code.failureTag h w lo
    exact ⟨t,atT,st,.one (.ofStep h (op4c1b h.wide) ⟨h.ip,w⟩ (pinned4c1b h.wide)
      (by decide) (by rw [st.rip]; decide) st.next)⟩

theorem protectedFrame : ProtectedFrame := by
  constructor
  · intro σ _ _ _ _ _ _ _ root s h ptr lo saved target
    exact leaveMain h ptr lo saved target
  · intro σ _ _ _ _ _ _ _ _ s ra h above high
    obtain ⟨t,guard,_,rest⟩ := enterFailure h above
    exact ⟨t,guard high,rest⟩
  · intro σ _ _ _ _ _ _ _ o s ra h saved target safe dest
    obtain ⟨t,guard,_,rest⟩ := leaveFailure h saved target safe
    exact ⟨t,guard dest,rest⟩
  · intro σ _ _ _ _ _ _ _ s h w high
    obtain ⟨t,atT,st,cert⟩ := frame.saveBudget h w (Nat.le_trans (by decide) high)
    exact ⟨t,atT,st,protectStore h st cert high⟩
  · intro σ _ _ _ _ _ _ _ s h w high
    obtain ⟨t,atT,st,cert⟩ := frame.saveFlag h w (Nat.le_trans (by decide) high)
    exact ⟨t,atT,st,protectStore h st cert high⟩
  · intro σ _ _ _ _ _ _ _ s h w high
    obtain ⟨t,atT,st,cert⟩ := frame.saveTurns h w (Nat.le_trans (by decide) high)
    exact ⟨t,atT,st,protectStore h st cert high⟩
  · intro σ _ _ _ _ _ _ _ s h w high
    obtain ⟨t,atT,st,cert⟩ := frame.saveBegan h w (Nat.le_trans (by decide) high)
    exact ⟨t,atT,st,protectStore h st cert high⟩
  · intro σ _ _ _ _ _ _ _ s h w high
    obtain ⟨t,atT,st,cert⟩ := frame.storeReplyTag h w (Nat.le_trans (by decide) high)
    exact ⟨t,atT,st,protectStore h st cert high⟩
  · intro σ _ _ _ _ _ _ _ s h w high
    obtain ⟨t,atT,st,cert⟩ := frame.storeLengthByte h w (Nat.le_trans (by decide) high)
    exact ⟨t,atT,st,protectStore h st cert high⟩
  · intro σ _ _ _ _ _ _ _ s h w high
    obtain ⟨t,atT,st,cert⟩ := frame.failureLast h w (Nat.le_trans (by decide) high)
    exact ⟨t,atT,st,protectStore h st cert high⟩
  · intro σ _ _ _ _ _ _ _ s h w high
    obtain ⟨t,atT,st,cert⟩ := frame.failureTag h w (Nat.le_trans (by decide) high)
    exact ⟨t,atT,st,protectStore h st cert high⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain
