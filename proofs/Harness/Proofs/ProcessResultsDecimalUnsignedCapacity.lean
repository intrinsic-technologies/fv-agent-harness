import Harness.Proofs.ProcessResultsDecimalCapacity
import Harness.Proofs.ProcessResultsDecimalDigits

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

namespace JobChannel.HTTPS.Agent.ProcessResults.Decimal
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared
open Controller (word natWord)
open ServiceElf.Buffer.Decimal (amount)
variable {s t origin : CPU} {xs bs : Bytes}

private theorem x12cd (h : ToolsTrace.Cursor unsignedCode origin s 0x12cd) :
    ∃ t, ToolsTrace.Cursor unsignedCode origin t 0x12d1 ∧ gpr t = setReg (gpr s) 8 ((gpr s 8).sshiftRight 32) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x12d1
    (sar_r64_imm8_effect_step 0x1000012cd 0x49 0xf8 0x20 (by decide) (by decide) (by decide))
    (sar_r64_imm8_effect_exact 0x1000012cd 0x49 0xf8 0x20 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact written (t := t) (s := s) (d := 8) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.flags,.rip]; simp; exact ne) rfl)

private theorem x12d1 (h : ToolsTrace.Cursor unsignedCode origin s 0x12d1)
    (read : DataReadable s (gpr s 7 + 8) 8) :
    ∃ t, ToolsTrace.Cursor unsignedCode origin t 0x12d5 ∧ gpr t = setReg (gpr s) 0 (memLoad s.external (gpr s 7 + 8) 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x12d5
    (mov_r64_m64_effect_step_data 0x1000012d1 0x48 (by decide) 0 (.base 7 (.d8 8)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x1000012d1 0x48 (by decide) 0 (.base 7 (.d8 8)) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact written (t := t) (s := s) (d := 0) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)

private theorem x12d5 (h : ToolsTrace.Cursor unsignedCode origin s 0x12d5)
    (read : DataReadable s (gpr s 7 + 16) 8) :
    ∃ t, ToolsTrace.Cursor unsignedCode origin t 0x12d9 ∧ gpr t = setReg (gpr s) 6 (memLoad s.external (gpr s 7 + 16) 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x12d9
    (mov_r64_m64_effect_step_data 0x1000012d5 0x48 (by decide) 6 (.base 7 (.d8 16)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x1000012d5 0x48 (by decide) 6 (.base 7 (.d8 16)) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact written (t := t) (s := s) (d := 6) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl)

private theorem x12d9 (h : ToolsTrace.Cursor unsignedCode origin s 0x12d9) :
    ∃ t, ToolsTrace.Cursor unsignedCode origin t 0x12dd ∧ gpr t = setReg (gpr s) 9 (gpr s 0 + 1) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x12dd
    (lea_r64_effect_step 0x1000012d9 0x4c (by decide) 1 (.base 0 (.d8 0x1)) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000012d9 0x4c (by decide) 1 (.base 0 (.d8 0x1)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact written (t := t) (s := s) (d := 9) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 9,.rip]; simp; exact ne) rfl)

private theorem x12dd (h : ToolsTrace.Cursor unsignedCode origin s 0x12dd) :
    ∃ t, ToolsTrace.Cursor unsignedCode origin t 0x12e0 ∧ gpr t = setReg (gpr s) 10 (gpr s 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x12e0
    (mov_r64_r64_effect_step 0x1000012dd 0x49 0xc2 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000012dd 0x49 0xc2 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact written (t := t) (s := s) (d := 10) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 10,.rip]; simp; exact ne) rfl)

private theorem x12e0 (h : ToolsTrace.Cursor unsignedCode origin s 0x12e0) :
    ∃ t, ToolsTrace.Cursor unsignedCode origin t 0x12e3 ∧ gpr t = setReg (gpr s) 10 (~~~(gpr s 10)) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x12e3
    (not_r64_effect_step 0x1000012e0 0x49 0xd2 (by decide) (by decide) (by decide))
    (not_r64_effect_exact 0x1000012e0 0x49 0xd2 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact written (t := t) (s := s) (d := 10) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 10,.rip]; simp; exact ne) rfl)

private theorem x12e3 (h : ToolsTrace.Cursor unsignedCode origin s 0x12e3) :
    ∃ t, ToolsTrace.Cursor unsignedCode origin t 0x12e6 ∧ gpr t = setReg (gpr s) 10 (gpr s 10 + gpr s 6) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x12e6
    (add_r64_r64_effect_step 0x1000012e3 0x49 0xf2 (by decide) (by decide))
    (add_r64_r64_effect_exact 0x1000012e3 0x49 0xf2 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact written (t := t) (s := s) (d := 10) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 10,.flags,.rip]; simp; exact ne) rfl)

private theorem x12e6 (h : ToolsTrace.Cursor unsignedCode origin s 0x12e6) :
    ∃ t, ToolsTrace.Cursor unsignedCode origin t 0x12e8 ∧ gpr t = setReg (gpr s) 2 (((dword s 2) ^^^ (dword s 2)).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x12e8
    (xor_r32_r32_effect_step 0x1000012e6 0xd2 (by decide))
    (xor_r32_r32_effect_exact 0x1000012e6 0xd2 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact written (t := t) (s := s) (d := 2) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl)

private theorem x12e8 (h : ToolsTrace.Cursor unsignedCode origin s 0x12e8) :
    ∃ t, ToolsTrace.Cursor unsignedCode origin t 0x12eb ∧ gpr t = gpr s ∧
      cond t 7 = !decide ((gpr s 6).toNat ≤ (gpr s 9).toNat) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x12eb
    (cmp_r64_r64_effect_step 0x1000012e8 0x4c 0xce (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x1000012e8 0x4c 0xce (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl,?_⟩
  have f : CoreTransfer.status t = cmpSpec (gpr s 6) (gpr s 9) := sameFlags e.flags
  rw [CoreTransfer.cond,condHolds_7,f,Refine.cmpSpec_CF,cmpSpec_ZF,Refine.toNat_lt_or_beq]

private theorem x12eb (h : ToolsTrace.Cursor unsignedCode origin s 0x12eb) :
    ∃ t, ToolsTrace.Cursor unsignedCode origin t 0x12ef ∧ gpr t = setReg (gpr s) 2 (if cond s 7 then gpr s 10 else gpr s 2) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x12ef
    (X86Proofs.Lift.StepEffect.atFlags fun c => (cmov_r64_r64_effect_step 0x1000012eb 7 0x49 (by decide) 0xd2 (by decide) c))
    (X86Proofs.Lift.StepExact.atFlags fun c => (cmov_r64_r64_effect_exact 0x1000012eb 7 0x49 (by decide) 0xd2 (by decide) c))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact written (t := t) (s := s) (d := 2) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl)

private theorem available (h : Binary.Site unsignedCode s 0x12d1) (old : Accum s xs)
    (ptr : gpr s 7 = 0x10000c000) :
    ∃ t, ToolsTrace.Cursor unsignedCode s t 0x12ef ∧
      gpr t 2 = word (16384 - used xs) ∧ gpr t 0 = word (used xs) ∧
      gpr t 8 = gpr s 8 ∧ gpr t 1 = gpr s 1 ∧ Keep s t work := by
  have live := old.descriptor.image
  obtain ⟨a,pa,ea⟩ := x12d1 h.tracked (live.read (by rw [ptr]; unfold Area; decide))
  have pa7 : gpr a 7 = 0x10000c000 := by rw [ea]; exact ptr
  have la : Loaded a.external := pa.mem.symm ▸ live
  obtain ⟨b,pb,eb⟩ := x12d5 pa (la.read (by rw [pa7]; unfold Area; decide))
  have off : gpr a 0 = word (used xs) := by rw [ea,ptr]; exact current old
  have cap : gpr b 6 = 0x4001 := by rw [eb,pa.mem,pa7]; exact old.descriptor.cap
  have start : gpr b 0 = word (used xs) := by rw [eb]; exact off
  obtain ⟨c,pc,ec⟩ := x12d9 pb
  obtain ⟨u,pu,ed⟩ := x12dd pc
  obtain ⟨e,pe,ee⟩ := x12e0 pu
  obtain ⟨f,pf,ef⟩ := x12e3 pe
  obtain ⟨g,pg,eg⟩ := x12e6 pf
  obtain ⟨i,pi,ei,big⟩ := x12e8 pg
  obtain ⟨t,pt,et⟩ := x12eb pi
  have gc : gpr g 6 = 0x4001 := by rw [eg,ef,ee,ed,ec]; exact cap
  have plus : gpr g 9 = word (used xs) + 1 := by rw [eg,ef,ee,ed,ec,start]; rfl
  have space : gpr g 10 = ~~~(word (used xs)) + 0x4001 := by
    rw [eg,ef,ee,ed,ec]
    change ~~~(gpr b 0) + gpr b 6 = _
    rw [start,cap]
  have none : gpr g 2 = 0 := by rw [eg,BitVec.xor_self]; rfl
  refine ⟨t,pt,?_,?_,?_,?_,?_⟩
  · rw [et,ei,big,gc,plus,space,none]
    exact remaining (maxUsed xs)
  · rw [et,ei,eg,ef,ee,ed,ec]; exact start
  · rw [et,ei,eg,ef,ee,ed,ec,eb,ea]; rfl
  · rw [et,ei,eg,ef,ee,ed,ec,eb,ea]; rfl
  · intro j ne
    simp only [work,List.mem_cons,List.not_mem_nil,or_false,not_or] at ne
    rw [et,ei,eg,ef,ee,ed,ec,eb,ea]
    simp only [setReg,ne.1,ne.2.2.1,ne.2.2.2.1,ne.2.2.2.2.2.1,ne.2.2.2.2.2.2.1,ite_false]

private theorem x12ef (h : ToolsTrace.Cursor unsignedCode origin s 0x12ef) :
    ∃ t, ToolsTrace.Cursor unsignedCode origin t 0x12f2 ∧ gpr t = gpr s ∧
      cond t 3 = !decide ((gpr s 2).toNat < (gpr s 8).toNat) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x12f2
    (cmp_r64_r64_effect_step 0x1000012ef 0x4c 0xc2 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x1000012ef 0x4c 0xc2 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl,?_⟩
  have f : CoreTransfer.status t = cmpSpec (gpr s 2) (gpr s 8) := sameFlags e.flags
  rw [CoreTransfer.cond,condHolds_3,f,Refine.cmpSpec_CF]

private theorem x12f2 (h : ToolsTrace.Cursor unsignedCode origin s 0x12f2) :
    ∃ t, ToolsTrace.Cursor unsignedCode origin t (if cond s 3 then 0x12fe else 0x12f4) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 3 then 0x12fe else 0x12f4)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000012f2)
      (jcc_rel8_effect_step 0x1000012f2 3 0xa) (fun _ ip => ⟨ip,fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000012f2)
      (jcc_rel8_effect_exact 0x1000012f2 3 0xa) (fun _ ip => ⟨ip,fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    h.rip rfl rfl rfl (by change (if cond s 3 then pcAt 0x12fe else pcAt 0x12f4) = _
                          cases cond s 3 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

private theorem x12f4 (h : Binary.Site unsignedCode s 0x12f4)
    (w : DataWritable s (gpr s 7 + 24) 4) :
    ∃ t, ToolsTrace.PutBlock s t 0x12fb (gpr s 7 + 24) (1#32) := by
  refine ToolsTrace.putBlock (n := 32) h 0x12fb w (1#32)
    (mov_m32_imm32_effect_step_data 0x1000012f4 (.base 7 (.d8 24)) (by decide) (by decide) (by decide) 1)
    (mov_m32_imm32_effect_exact_data 0x1000012f4 (.base 7 (.d8 24)) (by decide) (by decide) (by decide) 1)
    ⟨h.rip,w⟩ rfl rfl (by rw [movM32Imm32Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM32Imm32Effect]) rfl)

private theorem x12fb (h : ToolsTrace.Cursor unsignedCode origin s 0x12fb) :
    ∃ t, ToolsTrace.Cursor unsignedCode origin t 0x12fe ∧ gpr t = setReg (gpr s) 8 (gpr s 2) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x12fe
    (mov_r64_r64_effect_step 0x1000012fb 0x49 0xd0 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000012fb 0x49 0xd0 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact written (t := t) (s := s) (d := 8) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.rip]; simp; exact ne) rfl)

private theorem choose (h : Binary.Site unsignedCode s 0x12cd) (old : Accum s xs)
    (arg : gpr s 7 = 0x10000c000)
    (count : gpr s 8 = amount bs.length) (pos : 0 < bs.length) (size : bs.length ≤ 20) :
    ∃ t, ToolsTrace.LocalPath unsignedCode s t ∧ Binary.Site unsignedCode t 0x12fe ∧
      Marked s t xs bs ∧ gpr t 8 = word (clipped xs bs).length ∧
      gpr t 0 = word (used xs) ∧ gpr t 1 = gpr s 1 ∧ Keep s t work := by
  obtain ⟨a,pa,ga⟩ := x12cd h.tracked
  have q : gpr a 8 = word bs.length := by
    rw [ga]
    change (gpr s 8).sshiftRight 32 = _
    rw [count,shifted _ size]; rfl
  obtain ⟨b,pb,space,base,len,src,keep⟩ := available pa.toSite (old.same pa.mem)
    (by rw [ga]; exact arg)
  obtain ⟨u,pu,gu,test⟩ := x12ef pb
  obtain ⟨v,pv,gv⟩ := x12f2 pu
  rw [test,space,len,q,capacity (xs := xs) pos size] at pv
  have path := pa.join pv
  have kv : Keep s v work := by
    intro j hj
    have ne : j ≠ 8 := fun eq => hj (eq.symm ▸ (by unfold work; decide : (8 : Reg) ∈ work))
    rw [gv,gu,keep j hj,ga,setReg,ite_eq_right ne]
  by_cases fit : xs.length + bs.length ≤ 16384
  · rw [decide_eq_true fit] at path
    refine ⟨v,path.route,path.toSite,.clear path.mem fit,?_,?_,?_,kv⟩
    · rw [gv,gu,len,q,fits fit]
    · rw [gv,gu,base]
    · rw [gv,gu,src,ga]; rfl
  · rw [decide_eq_false fit] at path
    have ptr : gpr v 7 = 0x10000c000 := (kv 7 (by unfold work; decide)).trans arg
    have mem : Loaded v.external := path.mem.symm ▸ old.descriptor.image
    obtain ⟨w,st⟩ := x12f4 path.toSite (mem.write (by rw [ptr]; unfold Area; decide))
    have wm : w.external = memStore s.external 0x10000c018 (1#32) := by
      rw [st.mem,ptr,path.mem]; rfl
    have marked : Marked s w xs bs := .set old.descriptor.image wm (by omega)
    have site : Binary.Site unsignedCode w 0x12fb :=
      ⟨st.ready,st.rip,wide,(marked.frame.live old.descriptor.image).code unsignedFound⟩
    obtain ⟨t,pt,gt⟩ := x12fb site.tracked
    refine ⟨t,(st.path path).join pt.route,pt.toSite,marked.same pt.mem,?_,?_,?_,?_⟩
    · rw [gt,st.regs,gv,gu,space,over (by omega : 16384 < xs.length + bs.length)]; rfl
    · rw [gt,st.regs,gv,gu]; exact base
    · rw [gt,st.regs,gv,gu]
      change gpr b 1 = _
      rw [src,ga]; rfl
    · intro j hj
      have ne : j ≠ 8 := fun eq => hj (eq.symm ▸ (by unfold work; decide : (8 : Reg) ∈ work))
      rw [gt,st.regs,setReg,ite_eq_right ne,kv j hj]

private theorem x12fe (h : ToolsTrace.Cursor unsignedCode origin s 0x12fe) :
    ∃ t, ToolsTrace.Cursor unsignedCode origin t 0x1301 ∧ gpr t = gpr s ∧ cond t 4 = (gpr s 8 == 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1301
    (test_r64_r64_effect_step 0x1000012fe 0x4d 0xc0 (by decide) (by decide))
    (test_r64_r64_effect_exact 0x1000012fe 0x4d 0xc0 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl,?_⟩
  have z : (CoreTransfer.status t).ZF = ((gpr s 8 &&& gpr s 8) == 0) := e.flags.2.2.2.1
  rw [CoreTransfer.cond,condHolds_4,z,BitVec.and_self]

private theorem x1301 (h : ToolsTrace.Cursor unsignedCode origin s 0x1301) :
    ∃ t, ToolsTrace.Cursor unsignedCode origin t (if cond s 4 then 0x1320 else 0x1303) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 4 then 0x1320 else 0x1303)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001301)
      (jcc_rel8_effect_step 0x100001301 4 0x1d) (fun _ ip => ⟨ip,fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001301)
      (jcc_rel8_effect_exact 0x100001301 4 0x1d) (fun _ ip => ⟨ip,fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x1320 else pcAt 0x1303) = _
                          cases cond s 4 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

private theorem x1303 (h : ToolsTrace.Cursor unsignedCode origin s 0x1303)
    (read : DataReadable s (gpr s 7 + 0) 8) :
    ∃ t, ToolsTrace.Cursor unsignedCode origin t 0x1306 ∧ gpr t = setReg (gpr s) 0 (gpr s 0 + memLoad s.external (gpr s 7 + 0) 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1306
    (add_r64_m64_effect_step_data 0x100001303 0x48 (by decide) 0 (.base 7 .none) (by decide) (by decide) (by decide))
    (add_r64_m64_effect_exact_data 0x100001303 0x48 (by decide) 0 (.base 7 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact written (t := t) (s := s) (d := 0) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl)

private theorem x1306 (h : ToolsTrace.Cursor unsignedCode origin s 0x1306) :
    ∃ t, ToolsTrace.Cursor unsignedCode origin t 0x1308 ∧ gpr t = setReg (gpr s) 2 (((dword s 2) ^^^ (dword s 2)).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1308
    (xor_r32_r32_effect_step 0x100001306 0xd2 (by decide))
    (xor_r32_r32_effect_exact 0x100001306 0xd2 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact written (t := t) (s := s) (d := 2) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl)

private theorem x1308 (h : ToolsTrace.Cursor unsignedCode origin s 0x1308) :
    ∃ t, ToolsTrace.Cursor unsignedCode origin t 0x1310 ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1310
    (nop_m_effect_step 0x100001308 [] (by decide) (by decide) (.sib 0 (some 0) 0 (.d32 0)) (by decide) (by decide) (by decide))
    (nop_m_effect_exact 0x100001308 [] (by decide) (by decide) (.sib 0 (some 0) 0 (.d32 0)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

theorem unsignedStart (h : Binary.Site unsignedCode s 0x12cd) (old : Accum s xs)
    (arg : gpr s 7 = 0x10000c000)
    (count : gpr s 8 = amount bs.length) (pos : 0 < bs.length) (size : bs.length ≤ 20) :
    ∃ t, Start unsignedCopy s t xs bs := by
  obtain ⟨a,route,ha,mark,n,base,src,ka⟩ := choose h old arg count pos size
  obtain ⟨b,pb,gb,z⟩ := x12fe ha.tracked
  obtain ⟨u,pu,gu⟩ := x1301 pb
  simp only [z,n,beq_iff_eq,zero] at pu
  by_cases empty : (clipped xs bs).length = 0
  · rw [ite_eq_left empty] at pu
    refine ⟨u,route.join pu.route,mark.same pu.mem,?_,?_,?_,?_⟩
    · rw [ite_eq_left empty]; exact pu.toSite
    · rw [gu,gb]; exact n
    · intro j hj; rw [gu,gb,ka j hj]
    · intro; omega
  · rw [ite_eq_right empty] at pu
    have up : gpr u 7 = 0x10000c000 := by rw [gu,gb,ka 7 (by unfold work; decide),arg]
    have mem := mark.frame.live old.descriptor.image
    obtain ⟨v,pv,gv⟩ := x1303 pu
      ((mem.read (x := gpr u 7 + 0) (n := 8) (by rw [up]; unfold Area; decide)).of_external_eq pu.mem)
    obtain ⟨w,pw,gw⟩ := x1306 pv
    obtain ⟨t,pt,gt⟩ := x1308 pw
    refine ⟨t,route.join pt.route,mark.same pt.mem,?_,?_,?_,?_⟩
    · rw [ite_eq_right empty]; exact pt.toSite
    · rw [gt,gw,gv,gu,gb]; exact n
    · intro j hj
      have ix : j ≠ 2 := fun eq => hj (eq.symm ▸ (by unfold work; decide : (2 : Reg) ∈ work))
      have dst : j ≠ 0 := fun eq => hj (eq.symm ▸ (by unfold work; decide : (0 : Reg) ∈ work))
      rw [gt,gw,gv,gu,gb,setReg,ite_eq_right ix,setReg,ite_eq_right dst,ka j hj]
    · intro _
      refine ⟨?_,?_,?_⟩
      · rw [gt,gw,gv,gu,gb]; exact src
      · rw [gt,gw,gv,up,pu.mem,gu,gb]
        change gpr a 0 + memLoad a.external 0x10000c000 64 = _
        rw [base,mark.base old,BitVec.add_comm]; rfl
      · rw [gt,gw,BitVec.xor_self]; rfl

end JobChannel.HTTPS.Agent.ProcessResults.Decimal
