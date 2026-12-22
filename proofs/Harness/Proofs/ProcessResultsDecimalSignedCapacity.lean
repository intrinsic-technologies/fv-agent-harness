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

private theorem x138d (h : ToolsTrace.Cursor signedCode origin s 0x138d) :
    ∃ t, ToolsTrace.Cursor signedCode origin t 0x1391 ∧ gpr t = setReg (gpr s) 9 ((gpr s 9).sshiftRight 32) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1391
    (sar_r64_imm8_effect_step 0x10000138d 0x49 0xf9 0x20 (by decide) (by decide) (by decide))
    (sar_r64_imm8_effect_exact 0x10000138d 0x49 0xf9 0x20 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact written (t := t) (s := s) (d := 9) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 9,.flags,.rip]; simp; exact ne) rfl)

private theorem x1391 (h : ToolsTrace.Cursor signedCode origin s 0x1391)
    (read : DataReadable s (gpr s 7 + 8) 8) :
    ∃ t, ToolsTrace.Cursor signedCode origin t 0x1395 ∧ gpr t = setReg (gpr s) 0 (memLoad s.external (gpr s 7 + 8) 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1395
    (mov_r64_m64_effect_step_data 0x100001391 0x48 (by decide) 0 (.base 7 (.d8 8)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x100001391 0x48 (by decide) 0 (.base 7 (.d8 8)) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact written (t := t) (s := s) (d := 0) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)

private theorem x1395 (h : ToolsTrace.Cursor signedCode origin s 0x1395)
    (read : DataReadable s (gpr s 7 + 16) 8) :
    ∃ t, ToolsTrace.Cursor signedCode origin t 0x1399 ∧ gpr t = setReg (gpr s) 2 (memLoad s.external (gpr s 7 + 16) 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1399
    (mov_r64_m64_effect_step_data 0x100001395 0x48 (by decide) 2 (.base 7 (.d8 16)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x100001395 0x48 (by decide) 2 (.base 7 (.d8 16)) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact written (t := t) (s := s) (d := 2) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl)

private theorem x1399 (h : ToolsTrace.Cursor signedCode origin s 0x1399) :
    ∃ t, ToolsTrace.Cursor signedCode origin t 0x139d ∧ gpr t = setReg (gpr s) 6 (gpr s 0 + 1) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x139d
    (lea_r64_effect_step 0x100001399 0x48 (by decide) 6 (.base 0 (.d8 0x1)) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001399 0x48 (by decide) 6 (.base 0 (.d8 0x1)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact written (t := t) (s := s) (d := 6) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl)

private theorem x139d (h : ToolsTrace.Cursor signedCode origin s 0x139d) :
    ∃ t, ToolsTrace.Cursor signedCode origin t 0x13a0 ∧ gpr t = setReg (gpr s) 10 (gpr s 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x13a0
    (mov_r64_r64_effect_step 0x10000139d 0x49 0xc2 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x10000139d 0x49 0xc2 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact written (t := t) (s := s) (d := 10) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 10,.rip]; simp; exact ne) rfl)

private theorem x13a0 (h : ToolsTrace.Cursor signedCode origin s 0x13a0) :
    ∃ t, ToolsTrace.Cursor signedCode origin t 0x13a3 ∧ gpr t = setReg (gpr s) 10 (~~~(gpr s 10)) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x13a3
    (not_r64_effect_step 0x1000013a0 0x49 0xd2 (by decide) (by decide) (by decide))
    (not_r64_effect_exact 0x1000013a0 0x49 0xd2 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact written (t := t) (s := s) (d := 10) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 10,.rip]; simp; exact ne) rfl)

private theorem x13a3 (h : ToolsTrace.Cursor signedCode origin s 0x13a3) :
    ∃ t, ToolsTrace.Cursor signedCode origin t 0x13a6 ∧ gpr t = setReg (gpr s) 10 (gpr s 10 + gpr s 2) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x13a6
    (add_r64_r64_effect_step 0x1000013a3 0x49 0xd2 (by decide) (by decide))
    (add_r64_r64_effect_exact 0x1000013a3 0x49 0xd2 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact written (t := t) (s := s) (d := 10) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 10,.flags,.rip]; simp; exact ne) rfl)

private theorem x13a6 (h : ToolsTrace.Cursor signedCode origin s 0x13a6) :
    ∃ t, ToolsTrace.Cursor signedCode origin t 0x13a8 ∧ gpr t = setReg (gpr s) 1 (((dword s 1) ^^^ (dword s 1)).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x13a8
    (xor_r32_r32_effect_step 0x1000013a6 0xc9 (by decide))
    (xor_r32_r32_effect_exact 0x1000013a6 0xc9 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact written (t := t) (s := s) (d := 1) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl)

private theorem x13a8 (h : ToolsTrace.Cursor signedCode origin s 0x13a8) :
    ∃ t, ToolsTrace.Cursor signedCode origin t 0x13ab ∧ gpr t = gpr s ∧
      cond t 7 = !decide ((gpr s 2).toNat ≤ (gpr s 6).toNat) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x13ab
    (cmp_r64_r64_effect_step 0x1000013a8 0x48 0xf2 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x1000013a8 0x48 0xf2 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl,?_⟩
  have f : CoreTransfer.status t = cmpSpec (gpr s 2) (gpr s 6) := sameFlags e.flags
  rw [CoreTransfer.cond,condHolds_7,f,Refine.cmpSpec_CF,cmpSpec_ZF,Refine.toNat_lt_or_beq]

private theorem x13ab (h : ToolsTrace.Cursor signedCode origin s 0x13ab) :
    ∃ t, ToolsTrace.Cursor signedCode origin t 0x13af ∧ gpr t = setReg (gpr s) 1 (if cond s 7 then gpr s 10 else gpr s 1) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x13af
    (X86Proofs.Lift.StepEffect.atFlags fun c => (cmov_r64_r64_effect_step 0x1000013ab 7 0x49 (by decide) 0xca (by decide) c))
    (X86Proofs.Lift.StepExact.atFlags fun c => (cmov_r64_r64_effect_exact 0x1000013ab 7 0x49 (by decide) 0xca (by decide) c))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact written (t := t) (s := s) (d := 1) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl)

private theorem available (h : Binary.Site signedCode s 0x1391) (old : Accum s xs)
    (ptr : gpr s 7 = 0x10000c000) :
    ∃ t, ToolsTrace.Cursor signedCode s t 0x13af ∧
      gpr t 1 = word (16384 - used xs) ∧ gpr t 0 = word (used xs) ∧
      gpr t 9 = gpr s 9 ∧ gpr t 8 = gpr s 8 ∧ Keep s t work := by
  have live := old.descriptor.image
  obtain ⟨a,pa,ea⟩ := x1391 h.tracked (live.read (by rw [ptr]; unfold Area; decide))
  have pa7 : gpr a 7 = 0x10000c000 := by rw [ea]; exact ptr
  have la : Loaded a.external := pa.mem.symm ▸ live
  obtain ⟨b,pb,eb⟩ := x1395 pa (la.read (by rw [pa7]; unfold Area; decide))
  have off : gpr a 0 = word (used xs) := by rw [ea,ptr]; exact current old
  have cap : gpr b 2 = 0x4001 := by rw [eb,pa.mem,pa7]; exact old.descriptor.cap
  have start : gpr b 0 = word (used xs) := by rw [eb]; exact off
  obtain ⟨c,pc,ec⟩ := x1399 pb
  obtain ⟨u,pu,ed⟩ := x139d pc
  obtain ⟨e,pe,ee⟩ := x13a0 pu
  obtain ⟨f,pf,ef⟩ := x13a3 pe
  obtain ⟨g,pg,eg⟩ := x13a6 pf
  obtain ⟨i,pi,ei,big⟩ := x13a8 pg
  obtain ⟨t,pt,et⟩ := x13ab pi
  have gc : gpr g 2 = 0x4001 := by rw [eg,ef,ee,ed,ec]; exact cap
  have plus : gpr g 6 = word (used xs) + 1 := by rw [eg,ef,ee,ed,ec,start]; rfl
  have space : gpr g 10 = ~~~(word (used xs)) + 0x4001 := by
    rw [eg,ef,ee,ed,ec]
    change ~~~(gpr b 0) + gpr b 2 = _
    rw [start,cap]
  have none : gpr g 1 = 0 := by rw [eg,BitVec.xor_self]; rfl
  refine ⟨t,pt,?_,?_,?_,?_,?_⟩
  · rw [et,ei,big,gc,plus,space,none]
    exact remaining (maxUsed xs)
  · rw [et,ei,eg,ef,ee,ed,ec]; exact start
  · rw [et,ei,eg,ef,ee,ed,ec,eb,ea]; rfl
  · rw [et,ei,eg,ef,ee,ed,ec,eb,ea]; rfl
  · intro j ne
    simp only [work,List.mem_cons,List.not_mem_nil,or_false,not_or] at ne
    rw [et,ei,eg,ef,ee,ed,ec,eb,ea]
    simp only [setReg,ne.1,ne.2.1,ne.2.2.1,ne.2.2.2.1,ne.2.2.2.2.2.2.1,ite_false]

private theorem x13af (h : ToolsTrace.Cursor signedCode origin s 0x13af) :
    ∃ t, ToolsTrace.Cursor signedCode origin t 0x13b2 ∧ gpr t = gpr s ∧
      cond t 3 = !decide ((gpr s 1).toNat < (gpr s 9).toNat) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x13b2
    (cmp_r64_r64_effect_step 0x1000013af 0x4c 0xc9 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x1000013af 0x4c 0xc9 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl,?_⟩
  have f : CoreTransfer.status t = cmpSpec (gpr s 1) (gpr s 9) := sameFlags e.flags
  rw [CoreTransfer.cond,condHolds_3,f,Refine.cmpSpec_CF]

private theorem x13b2 (h : ToolsTrace.Cursor signedCode origin s 0x13b2) :
    ∃ t, ToolsTrace.Cursor signedCode origin t (if cond s 3 then 0x13be else 0x13b4) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 3 then 0x13be else 0x13b4)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000013b2)
      (jcc_rel8_effect_step 0x1000013b2 3 0xa) (fun _ ip => ⟨ip,fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000013b2)
      (jcc_rel8_effect_exact 0x1000013b2 3 0xa) (fun _ ip => ⟨ip,fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    h.rip rfl rfl rfl (by change (if cond s 3 then pcAt 0x13be else pcAt 0x13b4) = _
                          cases cond s 3 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

private theorem x13b4 (h : Binary.Site signedCode s 0x13b4)
    (w : DataWritable s (gpr s 7 + 24) 4) :
    ∃ t, ToolsTrace.PutBlock s t 0x13bb (gpr s 7 + 24) (1#32) := by
  refine ToolsTrace.putBlock (n := 32) h 0x13bb w (1#32)
    (mov_m32_imm32_effect_step_data 0x1000013b4 (.base 7 (.d8 24)) (by decide) (by decide) (by decide) 1)
    (mov_m32_imm32_effect_exact_data 0x1000013b4 (.base 7 (.d8 24)) (by decide) (by decide) (by decide) 1)
    ⟨h.rip,w⟩ rfl rfl (by rw [movM32Imm32Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM32Imm32Effect]) rfl)

private theorem x13bb (h : ToolsTrace.Cursor signedCode origin s 0x13bb) :
    ∃ t, ToolsTrace.Cursor signedCode origin t 0x13be ∧ gpr t = setReg (gpr s) 9 (gpr s 1) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x13be
    (mov_r64_r64_effect_step 0x1000013bb 0x49 0xc9 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000013bb 0x49 0xc9 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact written (t := t) (s := s) (d := 9) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 9,.rip]; simp; exact ne) rfl)

private theorem choose (h : Binary.Site signedCode s 0x138d) (old : Accum s xs)
    (arg : gpr s 7 = 0x10000c000)
    (count : gpr s 9 = amount bs.length) (pos : 0 < bs.length) (size : bs.length ≤ 20) :
    ∃ t, ToolsTrace.LocalPath signedCode s t ∧ Binary.Site signedCode t 0x13be ∧
      Marked s t xs bs ∧ gpr t 9 = word (clipped xs bs).length ∧
      gpr t 0 = word (used xs) ∧ gpr t 8 = gpr s 8 ∧ Keep s t work := by
  obtain ⟨a,pa,ga⟩ := x138d h.tracked
  have q : gpr a 9 = word bs.length := by
    rw [ga]
    change (gpr s 9).sshiftRight 32 = _
    rw [count,shifted _ size]; rfl
  obtain ⟨b,pb,space,base,len,src,keep⟩ := available pa.toSite (old.same pa.mem)
    (by rw [ga]; exact arg)
  obtain ⟨u,pu,gu,test⟩ := x13af pb
  obtain ⟨v,pv,gv⟩ := x13b2 pu
  rw [test,space,len,q,capacity (xs := xs) pos size] at pv
  have path := pa.join pv
  have kv : Keep s v work := by
    intro j hj
    have ne : j ≠ 9 := fun eq => hj (eq.symm ▸ (by unfold work; decide : (9 : Reg) ∈ work))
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
    obtain ⟨w,st⟩ := x13b4 path.toSite (mem.write (by rw [ptr]; unfold Area; decide))
    have wm : w.external = memStore s.external 0x10000c018 (1#32) := by
      rw [st.mem,ptr,path.mem]; rfl
    have marked : Marked s w xs bs := .set old.descriptor.image wm (by omega)
    have site : Binary.Site signedCode w 0x13bb :=
      ⟨st.ready,st.rip,wide,(marked.frame.live old.descriptor.image).code signedFound⟩
    obtain ⟨t,pt,gt⟩ := x13bb site.tracked
    refine ⟨t,(st.path path).join pt.route,pt.toSite,marked.same pt.mem,?_,?_,?_,?_⟩
    · rw [gt,st.regs,gv,gu,space,over (by omega : 16384 < xs.length + bs.length)]; rfl
    · rw [gt,st.regs,gv,gu]; exact base
    · rw [gt,st.regs,gv,gu]
      change gpr b 8 = _
      rw [src,ga]; rfl
    · intro j hj
      have ne : j ≠ 9 := fun eq => hj (eq.symm ▸ (by unfold work; decide : (9 : Reg) ∈ work))
      rw [gt,st.regs,setReg,ite_eq_right ne,kv j hj]

private theorem x13be (h : ToolsTrace.Cursor signedCode origin s 0x13be) :
    ∃ t, ToolsTrace.Cursor signedCode origin t 0x13c1 ∧ gpr t = gpr s ∧ cond t 4 = (gpr s 9 == 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x13c1
    (test_r64_r64_effect_step 0x1000013be 0x4d 0xc9 (by decide) (by decide))
    (test_r64_r64_effect_exact 0x1000013be 0x4d 0xc9 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl,?_⟩
  have z : (CoreTransfer.status t).ZF = ((gpr s 9 &&& gpr s 9) == 0) := e.flags.2.2.2.1
  rw [CoreTransfer.cond,condHolds_4,z,BitVec.and_self]

private theorem x13c1 (h : ToolsTrace.Cursor signedCode origin s 0x13c1) :
    ∃ t, ToolsTrace.Cursor signedCode origin t (if cond s 4 then 0x13e0 else 0x13c3) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 4 then 0x13e0 else 0x13c3)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000013c1)
      (jcc_rel8_effect_step 0x1000013c1 4 0x1d) (fun _ ip => ⟨ip,fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000013c1)
      (jcc_rel8_effect_exact 0x1000013c1 4 0x1d) (fun _ ip => ⟨ip,fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x13e0 else pcAt 0x13c3) = _
                          cases cond s 4 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

private theorem x13c3 (h : ToolsTrace.Cursor signedCode origin s 0x13c3)
    (read : DataReadable s (gpr s 7 + 0) 8) :
    ∃ t, ToolsTrace.Cursor signedCode origin t 0x13c6 ∧ gpr t = setReg (gpr s) 0 (gpr s 0 + memLoad s.external (gpr s 7 + 0) 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x13c6
    (add_r64_m64_effect_step_data 0x1000013c3 0x48 (by decide) 0 (.base 7 .none) (by decide) (by decide) (by decide))
    (add_r64_m64_effect_exact_data 0x1000013c3 0x48 (by decide) 0 (.base 7 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact written (t := t) (s := s) (d := 0) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl)

private theorem x13c6 (h : ToolsTrace.Cursor signedCode origin s 0x13c6) :
    ∃ t, ToolsTrace.Cursor signedCode origin t 0x13c8 ∧ gpr t = setReg (gpr s) 1 (((dword s 1) ^^^ (dword s 1)).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x13c8
    (xor_r32_r32_effect_step 0x1000013c6 0xc9 (by decide))
    (xor_r32_r32_effect_exact 0x1000013c6 0xc9 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact written (t := t) (s := s) (d := 1) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl)

private theorem x13c8 (h : ToolsTrace.Cursor signedCode origin s 0x13c8) :
    ∃ t, ToolsTrace.Cursor signedCode origin t 0x13d0 ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x13d0
    (nop_m_effect_step 0x1000013c8 [] (by decide) (by decide) (.sib 0 (some 0) 0 (.d32 0)) (by decide) (by decide) (by decide))
    (nop_m_effect_exact 0x1000013c8 [] (by decide) (by decide) (.sib 0 (some 0) 0 (.d32 0)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

theorem signedStart (h : Binary.Site signedCode s 0x138d) (old : Accum s xs)
    (arg : gpr s 7 = 0x10000c000)
    (count : gpr s 9 = amount bs.length) (pos : 0 < bs.length) (size : bs.length ≤ 20) :
    ∃ t, Start signedCopy s t xs bs := by
  obtain ⟨a,route,ha,mark,n,base,src,ka⟩ := choose h old arg count pos size
  obtain ⟨b,pb,gb,z⟩ := x13be ha.tracked
  obtain ⟨u,pu,gu⟩ := x13c1 pb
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
    obtain ⟨v,pv,gv⟩ := x13c3 pu
      ((mem.read (x := gpr u 7 + 0) (n := 8) (by rw [up]; unfold Area; decide)).of_external_eq pu.mem)
    obtain ⟨w,pw,gw⟩ := x13c6 pv
    obtain ⟨t,pt,gt⟩ := x13c8 pw
    refine ⟨t,route.join pt.route,mark.same pt.mem,?_,?_,?_,?_⟩
    · rw [ite_eq_right empty]; exact pt.toSite
    · rw [gt,gw,gv,gu,gb]; exact n
    · intro j hj
      have ix : j ≠ 1 := fun eq => hj (eq.symm ▸ (by unfold work; decide : (1 : Reg) ∈ work))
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
