import Harness.Proofs.ProcessWorkRunDiagText
import Harness.Proofs.ProcessWorkRunDiagSign

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2600000

namespace Harness.Proofs.ProcessWorkRun.Diagnostic
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open JobChannel.HTTPS.Agent ToolsShared ToolsEffects
open ProcessResults (Route)
variable {s t origin : CPU} {sp : Word} {n : Nat}

private def numberCode : Region := ⟨0x1330,
  [0x55,0x48,0x89,0xe5,0x53,0x48,0x83,0xec,0x18,0x48,0xb9,0x00,0x00,0x00,0x00,0x01,
   0x00,0x00,0x00,0x48,0x85,0xf6,0x0f,0x88,0x9d,0x00,0x00,0x00]⟩

private def endCode : Region := ⟨0x14e5,[0x48,0x83,0xc4,0x18,0x5b,0x5d,0xc3]⟩

private theorem numberFound : numberCode.found ToolsElf.image := ToolsElf.sectionAt (by decide +kernel)
private theorem endFound : endCode.found ToolsElf.image := ToolsElf.sectionAt (by decide +kernel)

private theorem x1331 (h : ToolsTrace.Cursor numberCode origin s 0x1331) :
    ∃ t, ToolsTrace.Cursor numberCode origin t 0x1334 ∧ gpr t = setReg (gpr s) 5 (gpr s 4) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1334
    (mov_r64_r64_effect_step 0x100001331 0x48 0xe5 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001331 0x48 0xe5 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact written (t := t) (s := s) (d := 5) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 5,.rip]; simp; exact ne) rfl)

private theorem x1335 (h : ToolsTrace.Cursor numberCode origin s 0x1335) :
    ∃ t, ToolsTrace.Cursor numberCode origin t 0x1339 ∧ gpr t = setReg (gpr s) 4 (gpr s 4 - 24) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1339
    (sub_r64_imm8_effect_step 0x100001335 0x48 0xec 24 (by decide) (by decide) (by decide))
    (sub_r64_imm8_effect_exact 0x100001335 0x48 0xec 24 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact written (t := t) (s := s) (d := 4) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 4,.flags,.rip]; simp; exact ne) rfl)

private theorem x14e5 (h : ToolsTrace.Cursor endCode origin s 0x14e5) :
    ∃ t, ToolsTrace.Cursor endCode origin t 0x14e9 ∧ gpr t = setReg (gpr s) 4 (gpr s 4 + 24) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x14e9
    (add_r64_imm8_effect_step 0x1000014e5 0x48 0xc4 24 (by decide) (by decide) (by decide))
    (add_r64_imm8_effect_exact 0x1000014e5 0x48 0xc4 24 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact written (t := t) (s := s) (d := 4) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 4,.flags,.rip]; simp; exact ne) rfl)

private theorem x1339 (h : ToolsTrace.Cursor numberCode origin s 0x1339) :
    ∃ t, ToolsTrace.Cursor numberCode origin t 0x1343 ∧ gpr t = setReg (gpr s) 1 (0x100000000) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1343
    (mov_r64_imm64_effect_step 0x100001339 0x48 0xb9 (by decide) (by decide) 0x100000000)
    (mov_r64_imm64_effect_exact 0x100001339 0x48 0xb9 (by decide) (by decide) 0x100000000)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact written (t := t) (s := s) (d := 1) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl)

private theorem x1343 (h : ToolsTrace.Cursor numberCode origin s 0x1343) :
    ∃ t, ToolsTrace.Cursor numberCode origin t 0x1346 ∧ gpr t = gpr s ∧ cond t 8 = (gpr s 6).msb := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1346
    (test_r64_r64_effect_step 0x100001343 0x48 0xf6 (by decide) (by decide))
    (test_r64_r64_effect_exact 0x100001343 0x48 0xf6 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl,?_⟩
  have z : (JobChannel.CoreTransfer.status t).SF = (gpr s 6 &&& gpr s 6).msb := e.flags.2.2.2.2.1
  rw [JobChannel.CoreTransfer.cond,condHolds_8,z,BitVec.and_self]

private theorem x1346 (h : ToolsTrace.Cursor numberCode origin s 0x1346) :
    ∃ t, ToolsTrace.Cursor numberCode origin t (if cond s 8 then 0x13e9 else 0x134c) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 8 then 0x13e9 else 0x134c)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001346)
      (jcc_rel32_effect_step 0x100001346 8 0x9d) (fun _ ip => ⟨ip,fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001346)
      (jcc_rel32_effect_exact 0x100001346 8 0x9d) (fun _ ip => ⟨ip,fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    h.rip rfl rfl rfl (by change (if cond s 8 then pcAt 0x13e9 else pcAt 0x134c) = _
                          cases cond s 8 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

private theorem x1444 (h : ToolsTrace.Cursor signCode origin s 0x1444) :
    ∃ t, ToolsTrace.Cursor signCode origin t 0x1447 ∧ gpr t = setReg (gpr s) 6 (-(gpr s 6)) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1447
    (neg_r64_effect_step 0x100001444 0x48 0xde (by decide) (by decide) (by decide))
    (neg_r64_effect_exact 0x100001444 0x48 0xde (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact written (t := t) (s := s) (d := 6) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.flags,.rip]; simp; exact ne) rfl)

private theorem x1447 (h : ToolsTrace.Cursor signCode origin s 0x1447) :
    ∃ t, ToolsTrace.Cursor signCode origin t 0x144b ∧ gpr t = setReg (gpr s) 9 (gpr s 5 + (-11#64)) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x144b
    (lea_r64_effect_step 0x100001447 0x4c (by decide) 1 (.base 5 (.d8 0xf5)) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001447 0x4c (by decide) 1 (.base 5 (.d8 0xf5)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact written (t := t) (s := s) (d := 9) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 9,.rip]; simp; exact ne) rfl)

private theorem x144b (h : ToolsTrace.Cursor signCode origin s 0x144b) :
    ∃ t, ToolsTrace.Cursor signCode origin t 0x144e ∧ gpr t = setReg (gpr s) 10 (((dword s 10) ^^^ (dword s 10)).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x144e
    (xor_r32_r32_rex_effect_step 0x10000144b 0x45 0xd2 (by decide) (by decide))
    (xor_r32_r32_rex_effect_exact 0x10000144b 0x45 0xd2 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact written (t := t) (s := s) (d := 10) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 10,.flags,.rip]; simp; exact ne) rfl)

private theorem x144e (h : ToolsTrace.Cursor signCode origin s 0x144e) :
    ∃ t, ToolsTrace.Cursor signCode origin t 0x1458 ∧ gpr t = setReg (gpr s) 11 (0xcccccccccccccccd) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1458
    (mov_r64_imm64_effect_step 0x10000144e 0x49 0xbb (by decide) (by decide) 0xcccccccccccccccd)
    (mov_r64_imm64_effect_exact 0x10000144e 0x49 0xbb (by decide) (by decide) 0xcccccccccccccccd)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact written (t := t) (s := s) (d := 11) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 11,.rip]; simp; exact ne) rfl)

private theorem x1458 (h : ToolsTrace.Cursor signCode origin s 0x1458) :
    ∃ t, ToolsTrace.Cursor signCode origin t 0x1460 ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1460
    (nop_m_effect_step 0x100001458 [] (by decide) (by decide) (.sib 0 (some 0) 0 (.d32 0)) (by decide) (by decide) (by decide))
    (nop_m_effect_exact 0x100001458 [] (by decide) (by decide) (.sib 0 (some 0) 0 (.d32 0)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

structure NumberFrame (sp : Word) (s : CPU) : Prop where
  rsp : stackPtr s = sp - 8 - 8 - 8 - 24
  desc : gpr s 14 = descriptor sp
  saved : memLoad s.external (sp-8-8) 64 = sp + 0xc0
  resume : memLoad s.external (sp-8) 64 = pcAt 0x2192

private theorem below (stack : Stack sp) :
    (sp-8).toNat + 8 = sp.toNat ∧ (sp-8-8).toNat + 16 = sp.toNat ∧
    (sp-8-8-8).toNat + 24 = sp.toNat := by
  have lo := stack.low
  have step (x : Word) (low : 8 ≤ x.toNat) : (x-8).toNat + 8 = x.toNat := by
    rw [sub_nat (v := (8 : Word)) (by change 8 ≤ _; exact low)]
    change x.toNat - 8 + 8 = _
    omega
  have a := step sp (by omega)
  have b := step (sp-8) (by omega)
  have c := step (sp-8-8) (by omega)
  exact ⟨a,by omega,by omega⟩

theorem NumberFrame.keep (frame : NumberFrame sp s) (room : Stack sp)
    (delta : Changed s.external t.external (scratch sp))
    (rsp : gpr t 4 = gpr s 4) (desc : gpr t 14 = gpr s 14) : NumberFrame sp t := by
  have hi := room.high
  obtain ⟨a,b,_⟩ := below room
  refine ⟨rsp.trans frame.rsp,desc.trans frame.desc,?_,?_⟩
  · rw [delta.load _ _ (by omega) (by unfold scratch; intros; omega),frame.saved]
  · rw [delta.load _ _ (by omega) (by unfold scratch; intros; omega),frame.resume]

private theorem numberOpen (site : Binary.Site body209a s 0x218d) (buf : Buffer sp s 15)
    (rsp : stackPtr s = sp) (bp : gpr s 5 = sp + 0xc0)
    (arg : gpr s 7 = descriptor sp) (temp : gpr s 14 = descriptor sp)
    (neg : (gpr s 6).toInt < 0) :
    ∃ t, Route s t ∧ Binary.Site signCode t 0x13e9 ∧ Buffer sp t 15 ∧ NumberFrame sp t ∧
      gpr t 7 = descriptor sp ∧ gpr t 5 = sp-8-8 ∧ gpr t 1 = 0x100000000 := by
  have lo := buf.stack.low
  have hi := buf.stack.high
  obtain ⟨l1,l2,l3⟩ := below buf.stack
  obtain ⟨a,call⟩ := call218d site (buf.pushRoom rsp)
  have ha := buf.pushed rsp call
  have start : Binary.Site numberCode a 0x1330 :=
    ⟨call.ready,call.rip,wide,ha.image.code numberFound⟩
  have pos : pushAddr s = sp-8 := by rw [pushAddr,rsp]
  have loc : pushAddr a = sp-8-8 := by rw [pushAddr,call.sp,pos]
  obtain ⟨b,push⟩ := ToolsTrace.pushReg start (ha.image.write (.inr (by rw [loc]; omega)))
    0x1331 5 1 (push_r64_effect_step_data 0x100001330 0x55 (by decide))
    (push_r64_effect_exact_data 0x100001330 0x55 (by decide)) rfl rfl rfl
  have cb : Changed a.external b.external (SpanAt (sp-8-8) 8) := by
    rw [push.mem,loc]
    exact change _ _ _ (by omega)
  have hb := ha.keep cb (by unfold SpanAt; intros; omega)
  have move : Binary.Site numberCode b 0x1331 :=
    ⟨push.ready,push.rip,wide,hb.image.code numberFound⟩
  obtain ⟨c,pc,gc⟩ := x1331 move.tracked
  have hc : Buffer sp c 15 := hb.same pc.mem
  have sc : stackPtr c = pushAddr a := by change gpr c 4 = _; rw [gc]; exact push.sp
  have base : gpr c 5 = pushAddr a := by rw [gc]; exact push.sp
  have spot : pushAddr c = sp-8-8-8 := by rw [pushAddr,sc,loc]
  obtain ⟨d,spill⟩ := ToolsTrace.pushReg pc.toSite (hc.image.write (.inr (by rw [spot]; omega)))
    0x1335 3 1 (push_r64_effect_step_data 0x100001334 0x53 (by decide))
    (push_r64_effect_exact_data 0x100001334 0x53 (by decide)) rfl rfl rfl
  have cd : Changed c.external d.external (SpanAt (sp-8-8-8) 8) := by
    rw [spill.mem,spot]
    exact change _ _ _ (by omega)
  have hd := hc.keep cd (by unfold SpanAt; intros; omega)
  have sub : Binary.Site numberCode d 0x1335 :=
    ⟨spill.ready,spill.rip,wide,hd.image.code numberFound⟩
  obtain ⟨e,pe,ge⟩ := x1335 sub.tracked
  obtain ⟨f,pf,gf⟩ := x1339 pe
  obtain ⟨g,pg,gg,test⟩ := x1343 pf
  obtain ⟨t,pt,gt⟩ := x1346 pg
  have sign : (gpr s 6).msb = true := by rw [BitVec.msb_eq_toInt,decide_eq_true neg]
  have yes : cond g 8 = true := by
    rw [test,gf,ge]
    change (gpr d 6).msb = true
    rw [spill.keep 6 (by decide),gc]
    change (gpr b 6).msb = true
    rw [push.keep 6 (by decide),call.keep 6 (by decide),sign]
  rw [yes] at pt
  have bt : Buffer sp t 15 := hd.same pt.mem
  have path := (Route.one call.trace).join (((Route.one push.trace).append pc.route).join
    ((Route.one spill.trace).append pt.route))
  have stable (r : Reg) (one : r ≠ 1) (four : r ≠ 4) (five : r ≠ 5) : gpr t r = gpr s r := by
    have free : r ∉ ([4] : List Reg) := by simpa using four
    rw [gt,gg,gf,setReg,ite_eq_right one,ge,setReg,ite_eq_right four,spill.keep r free,
      gc,setReg,ite_eq_right five,push.keep r free,call.keep r free]
  refine ⟨t,path,⟨pt.ready,pt.rip,wide,bt.image.code signFound⟩,bt,
    ⟨?_,(stable 14 (by decide) (by decide) (by decide)).trans temp,?_,?_⟩,
    (stable 7 (by decide) (by decide) (by decide)).trans arg,?_,?_⟩
  · change gpr t 4 = _
    rw [gt,gg,gf,ge]
    change stackPtr d - 24 = _
    rw [spill.sp,spot]
  · rw [pt.mem,cd.load _ _ (by omega) (by unfold SpanAt; intros; omega),pc.mem,
      ← loc,push.slot,call.keep 5 (by decide),bp]
  · rw [pt.mem,cd.load _ _ (by omega) (by unfold SpanAt; intros; omega),pc.mem,
      cb.load _ _ (by omega) (by unfold SpanAt; intros; omega),← pos,call.slot]
  · rw [gt,gg,gf,ge]
    exact (spill.keep 5 (by decide)).trans (base.trans loc)
  · rw [gt,gg,gf] <;> rfl

theorem numberStart (site : Binary.Site body209a s 0x218d) (buf : Buffer sp s 15)
    (rsp : stackPtr s = sp) (bp : gpr s 5 = sp + 0xc0)
    (arg : gpr s 7 = descriptor sp) (temp : gpr s 14 = descriptor sp)
    (neg : (gpr s 6).toInt < 0) :
    ∃ t, Route s t ∧ ReadyToStep t ∧ t.RIP = pcAt 0x1460 ∧ Buffer sp t 16 ∧
      NumberFrame sp t ∧ gpr t 7 = descriptor sp ∧ gpr t 8 = 16 ∧
      gpr t 1 = 0x100000000 ∧ gpr t 10 = 0 ∧ gpr t 11 = 0xcccccccccccccccd ∧
      (gpr t 9).toNat + 27 = sp.toNat := by
  obtain ⟨a,path,start,ha,frame,ptr,base,stride⟩ := numberOpen site buf rsp bp arg temp neg
  obtain ⟨b,sign,body,hb,delta,kept,count,_,one⟩ := minusSign start ha ptr
  have fb : NumberFrame sp b := frame.keep buf.stack delta
    (kept 4 (by unfold changedRegs; decide)) (kept 14 (by unfold changedRegs; decide))
  obtain ⟨c,pc,gc⟩ := x1444 body.tracked
  obtain ⟨d,pd,gd⟩ := x1447 pc
  obtain ⟨e,pe,ge⟩ := x144b pd
  obtain ⟨f,pf,gf⟩ := x144e pe
  obtain ⟨t,pt,gt⟩ := x1458 pf
  have ft : NumberFrame sp t := fb.keep buf.stack (by rw [pt.mem]; exact Changed.refl)
    (by rw [gt,gf,ge,gd,gc]; rfl) (by rw [gt,gf,ge,gd,gc]; rfl)
  refine ⟨t,(path.append sign).append pt.route,pt.ready,pt.rip,hb.same pt.mem,ft,?_,?_,?_,?_,?_,?_⟩
  · rw [gt,gf,ge,gd,gc]
    exact (kept 7 (by unfold changedRegs; decide)).trans ptr
  · rw [gt,gf,ge,gd,gc]; exact count
  · rw [gt,gf,ge,gd,gc]; exact one.trans stride
  · rw [gt,gf,ge,gd,gc,BitVec.xor_self]; rfl
  · rw [gt,gf]; rfl
  · rw [gt,gf,ge,gd,gc]
    change (gpr b 5 + (-11#64)).toNat + 27 = _
    have lo := buf.stack.low
    have loc := (below buf.stack).2.1
    rw [kept 5 (by unfold changedRegs; decide),base,← BitVec.sub_eq_add_neg,
      sub_nat (by change 11 ≤ _; omega)]
    change (sp-8-8).toNat - 11 + 27 = _
    omega

theorem numberFinish (ready : ReadyToStep s) (ip : s.RIP = pcAt 0x14e5)
    (buf : Buffer sp s n) (frame : NumberFrame sp s) :
    ∃ t, Route s t ∧ Binary.Site body209a t 0x2192 ∧ Buffer sp t n ∧
      stackPtr t = sp ∧ gpr t 5 = sp + 0xc0 ∧ gpr t 14 = descriptor sp := by
  have lo := buf.stack.low
  have hi := buf.stack.high
  obtain ⟨l1,l2,l3⟩ := below buf.stack
  have finish : Binary.Site endCode s 0x14e5 := ⟨ready,ip,wide,buf.image.code endFound⟩
  obtain ⟨v,pv,gv⟩ := x14e5 finish.tracked
  have pos : stackPtr v = sp-8-8-8 := by
    change gpr v 4 = _
    rw [gv]
    change stackPtr s + 24 = _
    rw [frame.rsp,BitVec.sub_add_cancel]
  have hv : Buffer sp v n := buf.same pv.mem
  obtain ⟨u,ru,iu,restore⟩ := ToolsTrace.popReg pv.toSite
    (hv.image.read (.inr (by rw [pos]; omega))) 0x14ea 3 1
    (pop_r64_effect_step_data 0x1000014e9 0x5b (by decide) (by decide))
    (pop_r64_effect_exact_data 0x1000014e9 0x5b (by decide)) rfl rfl rfl
  have hu : Buffer sp u n := hv.same restore.mem
  have last : Binary.Site endCode u 0x14ea := ⟨ru,iu,wide,hu.image.code endFound⟩
  have pos' : stackPtr u = sp-8-8 := by
    rw [restore.rsp,pos]; exact BitVec.sub_add_cancel _ _
  have top : stackTop u = sp + 0xc0 := by
    change memLoad u.external (stackPtr u) 64 = _
    rw [pos',restore.mem,pv.mem,frame.saved]
  obtain ⟨q,rq,iq,pop⟩ := ToolsTrace.popReg last
    (hu.image.read (.inr (by rw [pos']; omega))) 0x14eb 5 1
    (pop_r64_effect_step_data 0x1000014ea 0x5d (by decide) (by decide))
    (pop_r64_effect_exact_data 0x1000014ea 0x5d (by decide)) rfl rfl rfl
  have hq : Buffer sp q n := hu.same pop.mem
  have back : Binary.Site endCode q 0x14eb := ⟨rq,iq,wide,hq.image.code endFound⟩
  have here : stackPtr q = sp-8 := by rw [pop.rsp,pos']; exact BitVec.sub_add_cancel _ _
  have ra : stackTop q = pcAt 0x2192 := by
    change memLoad q.external (stackPtr q) 64 = _
    rw [here,pop.mem,restore.mem,pv.mem,frame.resume]
  obtain ⟨t,out⟩ := ToolsTrace.ret back
    (hq.image.read (.inr (by rw [here]; omega)))
    (by rw [ra]; exact Nat.lt_of_lt_of_le (by decide) wide) rfl rfl
  have resumed := out.rip.trans ra
  have exit := out.trace (by rw [resumed]; kernel_rfl)
  have ht : Buffer sp t n := hq.same out.mem
  refine ⟨t,(Route.ofLocal pv.route).join (.cons restore.trace (.cons pop.trace (.one exit))),
    ⟨out.ready,resumed,wide,ht.image.code body209aFound⟩,ht,?_,?_,?_⟩
  · rw [out.rsp,here,BitVec.sub_add_cancel]
  · rw [out.keep 5 (by decide),pop.set,top]
  · rw [out.keep 14 (by decide),pop.keep 14 (by decide),restore.keep 14 (by decide),gv]
    exact frame.desc

end Harness.Proofs.ProcessWorkRun.Diagnostic
