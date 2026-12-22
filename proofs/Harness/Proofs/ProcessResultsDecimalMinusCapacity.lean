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

private theorem x148a (h : ToolsTrace.Cursor minusCode origin s 0x148a) :
    ∃ t, ToolsTrace.Cursor minusCode origin t 0x148e ∧ gpr t = setReg (gpr s) 10 ((gpr s 10).sshiftRight 32) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x148e
    (sar_r64_imm8_effect_step 0x10000148a 0x49 0xfa 0x20 (by decide) (by decide) (by decide))
    (sar_r64_imm8_effect_exact 0x10000148a 0x49 0xfa 0x20 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact written (t := t) (s := s) (d := 10) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 10,.flags,.rip]; simp; exact ne) rfl)

private theorem x148e (h : ToolsTrace.Cursor minusCode origin s 0x148e)
    (read : DataReadable s (gpr s 7 + 16) 8) :
    ∃ t, ToolsTrace.Cursor minusCode origin t 0x1492 ∧ gpr t = setReg (gpr s) 1 (memLoad s.external (gpr s 7 + 16) 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1492
    (mov_r64_m64_effect_step_data 0x10000148e 0x48 (by decide) 1 (.base 7 (.d8 16)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x10000148e 0x48 (by decide) 1 (.base 7 (.d8 16)) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact written (t := t) (s := s) (d := 1) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl)

private theorem x1492 (h : ToolsTrace.Cursor minusCode origin s 0x1492) :
    ∃ t, ToolsTrace.Cursor minusCode origin t 0x1496 ∧ gpr t = setReg (gpr s) 2 (gpr s 8 + 1) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1496
    (lea_r64_effect_step 0x100001492 0x49 (by decide) 2 (.base 8 (.d8 0x1)) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001492 0x49 (by decide) 2 (.base 8 (.d8 0x1)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact written (t := t) (s := s) (d := 2) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl)

private theorem x1496 (h : ToolsTrace.Cursor minusCode origin s 0x1496) :
    ∃ t, ToolsTrace.Cursor minusCode origin t 0x1499 ∧ gpr t = setReg (gpr s) 6 (gpr s 8) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1499
    (mov_r64_r64_effect_step 0x100001496 0x4c 0xc6 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001496 0x4c 0xc6 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact written (t := t) (s := s) (d := 6) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl)

private theorem x1499 (h : ToolsTrace.Cursor minusCode origin s 0x1499) :
    ∃ t, ToolsTrace.Cursor minusCode origin t 0x149c ∧ gpr t = setReg (gpr s) 6 (~~~(gpr s 6)) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x149c
    (not_r64_effect_step 0x100001499 0x48 0xd6 (by decide) (by decide) (by decide))
    (not_r64_effect_exact 0x100001499 0x48 0xd6 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact written (t := t) (s := s) (d := 6) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl)

private theorem x149c (h : ToolsTrace.Cursor minusCode origin s 0x149c) :
    ∃ t, ToolsTrace.Cursor minusCode origin t 0x149f ∧ gpr t = setReg (gpr s) 6 (gpr s 6 + gpr s 1) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x149f
    (add_r64_r64_effect_step 0x10000149c 0x48 0xce (by decide) (by decide))
    (add_r64_r64_effect_exact 0x10000149c 0x48 0xce (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact written (t := t) (s := s) (d := 6) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.flags,.rip]; simp; exact ne) rfl)

private theorem x149f (h : ToolsTrace.Cursor minusCode origin s 0x149f) :
    ∃ t, ToolsTrace.Cursor minusCode origin t 0x14a1 ∧ gpr t = setReg (gpr s) 0 (((dword s 0) ^^^ (dword s 0)).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x14a1
    (xor_r32_r32_effect_step 0x10000149f 0xc0 (by decide))
    (xor_r32_r32_effect_exact 0x10000149f 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact written (t := t) (s := s) (d := 0) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl)

private theorem x14a1 (h : ToolsTrace.Cursor minusCode origin s 0x14a1) :
    ∃ t, ToolsTrace.Cursor minusCode origin t 0x14a4 ∧ gpr t = gpr s ∧
      cond t 7 = !decide ((gpr s 1).toNat ≤ (gpr s 2).toNat) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x14a4
    (cmp_r64_r64_effect_step 0x1000014a1 0x48 0xd1 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x1000014a1 0x48 0xd1 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl,?_⟩
  have f : CoreTransfer.status t = cmpSpec (gpr s 1) (gpr s 2) := sameFlags e.flags
  rw [CoreTransfer.cond,condHolds_7,f,Refine.cmpSpec_CF,cmpSpec_ZF,Refine.toNat_lt_or_beq]

private theorem x14a4 (h : ToolsTrace.Cursor minusCode origin s 0x14a4) :
    ∃ t, ToolsTrace.Cursor minusCode origin t 0x14a8 ∧ gpr t = setReg (gpr s) 0 (if cond s 7 then gpr s 6 else gpr s 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x14a8
    (X86Proofs.Lift.StepEffect.atFlags fun c => (cmov_r64_r64_effect_step 0x1000014a4 7 0x48 (by decide) 0xc6 (by decide) c))
    (X86Proofs.Lift.StepExact.atFlags fun c => (cmov_r64_r64_effect_exact 0x1000014a4 7 0x48 (by decide) 0xc6 (by decide) c))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact written (t := t) (s := s) (d := 0) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)

private theorem available (h : Binary.Site minusCode s 0x148e) (old : Accum s xs)
    (ptr : gpr s 7 = 0x10000c000)
    (off : gpr s 8 = word (used xs)) :
    ∃ t, ToolsTrace.Cursor minusCode s t 0x14a8 ∧
      gpr t 0 = word (16384 - used xs) ∧ gpr t 8 = word (used xs) ∧
      gpr t 10 = gpr s 10 ∧ gpr t 9 = gpr s 9 ∧ Keep s t work := by
  have live := old.descriptor.image
  obtain ⟨b,pb,eb⟩ := x148e h.tracked (live.read (by rw [ptr]; unfold Area; decide))
  have cap : gpr b 1 = 0x4001 := by rw [eb,ptr]; exact old.descriptor.cap
  have start : gpr b 8 = word (used xs) := by rw [eb]; exact off
  obtain ⟨c,pc,ec⟩ := x1492 pb
  obtain ⟨u,pu,ed⟩ := x1496 pc
  obtain ⟨e,pe,ee⟩ := x1499 pu
  obtain ⟨f,pf,ef⟩ := x149c pe
  obtain ⟨g,pg,eg⟩ := x149f pf
  obtain ⟨i,pi,ei,big⟩ := x14a1 pg
  obtain ⟨t,pt,et⟩ := x14a4 pi
  have gc : gpr g 1 = 0x4001 := by rw [eg,ef,ee,ed,ec]; exact cap
  have plus : gpr g 2 = word (used xs) + 1 := by rw [eg,ef,ee,ed,ec,start]; rfl
  have space : gpr g 6 = ~~~(word (used xs)) + 0x4001 := by
    rw [eg,ef,ee,ed,ec]
    change ~~~(gpr b 8) + gpr b 1 = _
    rw [start,cap]
  have none : gpr g 0 = 0 := by rw [eg,BitVec.xor_self]; rfl
  refine ⟨t,pt,?_,?_,?_,?_,?_⟩
  · rw [et,ei,big,gc,plus,space,none]
    exact remaining (maxUsed xs)
  · rw [et,ei,eg,ef,ee,ed,ec]; exact start
  · rw [et,ei,eg,ef,ee,ed,ec,eb]; rfl
  · rw [et,ei,eg,ef,ee,ed,ec,eb]; rfl
  · intro j ne
    simp only [work,List.mem_cons,List.not_mem_nil,or_false,not_or] at ne
    rw [et,ei,eg,ef,ee,ed,ec,eb]
    simp only [setReg,ne.1,ne.2.1,ne.2.2.1,ne.2.2.2.1,ite_false]

private theorem x14a8 (h : ToolsTrace.Cursor minusCode origin s 0x14a8) :
    ∃ t, ToolsTrace.Cursor minusCode origin t 0x14ab ∧ gpr t = gpr s ∧
      cond t 3 = !decide ((gpr s 0).toNat < (gpr s 10).toNat) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x14ab
    (cmp_r64_r64_effect_step 0x1000014a8 0x4c 0xd0 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x1000014a8 0x4c 0xd0 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl,?_⟩
  have f : CoreTransfer.status t = cmpSpec (gpr s 0) (gpr s 10) := sameFlags e.flags
  rw [CoreTransfer.cond,condHolds_3,f,Refine.cmpSpec_CF]

private theorem x14ab (h : ToolsTrace.Cursor minusCode origin s 0x14ab) :
    ∃ t, ToolsTrace.Cursor minusCode origin t (if cond s 3 then 0x14b7 else 0x14ad) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 3 then 0x14b7 else 0x14ad)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000014ab)
      (jcc_rel8_effect_step 0x1000014ab 3 0xa) (fun _ ip => ⟨ip,fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000014ab)
      (jcc_rel8_effect_exact 0x1000014ab 3 0xa) (fun _ ip => ⟨ip,fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    h.rip rfl rfl rfl (by change (if cond s 3 then pcAt 0x14b7 else pcAt 0x14ad) = _
                          cases cond s 3 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

private theorem x14ad (h : Binary.Site minusCode s 0x14ad)
    (w : DataWritable s (gpr s 7 + 24) 4) :
    ∃ t, ToolsTrace.PutBlock s t 0x14b4 (gpr s 7 + 24) (1#32) := by
  refine ToolsTrace.putBlock (n := 32) h 0x14b4 w (1#32)
    (mov_m32_imm32_effect_step_data 0x1000014ad (.base 7 (.d8 24)) (by decide) (by decide) (by decide) 1)
    (mov_m32_imm32_effect_exact_data 0x1000014ad (.base 7 (.d8 24)) (by decide) (by decide) (by decide) 1)
    ⟨h.rip,w⟩ rfl rfl (by rw [movM32Imm32Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM32Imm32Effect]) rfl)

private theorem x14b4 (h : ToolsTrace.Cursor minusCode origin s 0x14b4) :
    ∃ t, ToolsTrace.Cursor minusCode origin t 0x14b7 ∧ gpr t = setReg (gpr s) 10 (gpr s 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x14b7
    (mov_r64_r64_effect_step 0x1000014b4 0x49 0xc2 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000014b4 0x49 0xc2 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact written (t := t) (s := s) (d := 10) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 10,.rip]; simp; exact ne) rfl)

private theorem choose (h : Binary.Site minusCode s 0x148a) (old : Accum s xs)
    (arg : gpr s 7 = 0x10000c000)
    (off : gpr s 8 = word (used xs))
    (count : gpr s 10 = amount bs.length) (pos : 0 < bs.length) (size : bs.length ≤ 20) :
    ∃ t, ToolsTrace.LocalPath minusCode s t ∧ Binary.Site minusCode t 0x14b7 ∧
      Marked s t xs bs ∧ gpr t 10 = word (clipped xs bs).length ∧
      gpr t 8 = word (used xs) ∧ gpr t 9 = gpr s 9 ∧ Keep s t work := by
  obtain ⟨a,pa,ga⟩ := x148a h.tracked
  have q : gpr a 10 = word bs.length := by
    rw [ga]
    change (gpr s 10).sshiftRight 32 = _
    rw [count,shifted _ size]; rfl
  obtain ⟨b,pb,space,base,len,src,keep⟩ := available pa.toSite (old.same pa.mem)
    (by rw [ga]; exact arg) (by rw [ga]; exact off)
  obtain ⟨u,pu,gu,test⟩ := x14a8 pb
  obtain ⟨v,pv,gv⟩ := x14ab pu
  rw [test,space,len,q,capacity (xs := xs) pos size] at pv
  have path := pa.join pv
  have kv : Keep s v work := by
    intro j hj
    have ne : j ≠ 10 := fun eq => hj (eq.symm ▸ (by unfold work; decide : (10 : Reg) ∈ work))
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
    obtain ⟨w,st⟩ := x14ad path.toSite (mem.write (by rw [ptr]; unfold Area; decide))
    have wm : w.external = memStore s.external 0x10000c018 (1#32) := by
      rw [st.mem,ptr,path.mem]; rfl
    have marked : Marked s w xs bs := .set old.descriptor.image wm (by omega)
    have site : Binary.Site minusCode w 0x14b4 :=
      ⟨st.ready,st.rip,wide,(marked.frame.live old.descriptor.image).code minusFound⟩
    obtain ⟨t,pt,gt⟩ := x14b4 site.tracked
    refine ⟨t,(st.path path).join pt.route,pt.toSite,marked.same pt.mem,?_,?_,?_,?_⟩
    · rw [gt,st.regs,gv,gu,space,over (by omega : 16384 < xs.length + bs.length)]; rfl
    · rw [gt,st.regs,gv,gu]; exact base
    · rw [gt,st.regs,gv,gu]
      change gpr b 9 = _
      rw [src,ga]; rfl
    · intro j hj
      have ne : j ≠ 10 := fun eq => hj (eq.symm ▸ (by unfold work; decide : (10 : Reg) ∈ work))
      rw [gt,st.regs,setReg,ite_eq_right ne,kv j hj]

private theorem x14b7 (h : ToolsTrace.Cursor minusCode origin s 0x14b7) :
    ∃ t, ToolsTrace.Cursor minusCode origin t 0x14ba ∧ gpr t = gpr s ∧ cond t 4 = (gpr s 10 == 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x14ba
    (test_r64_r64_effect_step 0x1000014b7 0x4d 0xd2 (by decide) (by decide))
    (test_r64_r64_effect_exact 0x1000014b7 0x4d 0xd2 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl,?_⟩
  have z : (CoreTransfer.status t).ZF = ((gpr s 10 &&& gpr s 10) == 0) := e.flags.2.2.2.1
  rw [CoreTransfer.cond,condHolds_4,z,BitVec.and_self]

private theorem x14ba (h : ToolsTrace.Cursor minusCode origin s 0x14ba) :
    ∃ t, ToolsTrace.Cursor minusCode origin t (if cond s 4 then 0x14e1 else 0x14bc) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 4 then 0x14e1 else 0x14bc)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000014ba)
      (jcc_rel8_effect_step 0x1000014ba 4 0x25) (fun _ ip => ⟨ip,fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000014ba)
      (jcc_rel8_effect_exact 0x1000014ba 4 0x25) (fun _ ip => ⟨ip,fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x14e1 else pcAt 0x14bc) = _
                          cases cond s 4 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

private theorem x14bc (h : ToolsTrace.Cursor minusCode origin s 0x14bc)
    (read : DataReadable s (gpr s 7 + 0) 8) :
    ∃ t, ToolsTrace.Cursor minusCode origin t 0x14bf ∧ gpr t = setReg (gpr s) 8 (gpr s 8 + memLoad s.external (gpr s 7 + 0) 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x14bf
    (add_r64_m64_effect_step_data 0x1000014bc 0x4c (by decide) 0 (.base 7 .none) (by decide) (by decide) (by decide))
    (add_r64_m64_effect_exact_data 0x1000014bc 0x4c (by decide) 0 (.base 7 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact written (t := t) (s := s) (d := 8) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.flags,.rip]; simp; exact ne) rfl)

private theorem x14bf (h : ToolsTrace.Cursor minusCode origin s 0x14bf) :
    ∃ t, ToolsTrace.Cursor minusCode origin t 0x14c1 ∧ gpr t = setReg (gpr s) 0 (((dword s 0) ^^^ (dword s 0)).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x14c1
    (xor_r32_r32_effect_step 0x1000014bf 0xc0 (by decide))
    (xor_r32_r32_effect_exact 0x1000014bf 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact written (t := t) (s := s) (d := 0) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl)

private theorem x14c1 (h : ToolsTrace.Cursor minusCode origin s 0x14c1) :
    ∃ t, ToolsTrace.Cursor minusCode origin t 0x14d0 ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x14d0
    (nop_m_effect_step 0x1000014c1 [0x66,0x66,0x66,0x66,0x66,0x66,0x2e] (by decide) (by decide) (.sib 0 (some 0) 0 (.d32 0)) (by decide) (by decide) (by decide))
    (nop_m_effect_exact 0x1000014c1 [0x66,0x66,0x66,0x66,0x66,0x66,0x2e] (by decide) (by decide) (.sib 0 (some 0) 0 (.d32 0)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

theorem minusStart (h : Binary.Site minusCode s 0x148a) (old : Accum s xs)
    (arg : gpr s 7 = 0x10000c000)
    (off : gpr s 8 = word (used xs))
    (count : gpr s 10 = amount bs.length) (pos : 0 < bs.length) (size : bs.length ≤ 20) :
    ∃ t, Start minusCopy s t xs bs := by
  obtain ⟨a,route,ha,mark,n,base,src,ka⟩ := choose h old arg off count pos size
  obtain ⟨b,pb,gb,z⟩ := x14b7 ha.tracked
  obtain ⟨u,pu,gu⟩ := x14ba pb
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
    obtain ⟨v,pv,gv⟩ := x14bc pu
      ((mem.read (x := gpr u 7 + 0) (n := 8) (by rw [up]; unfold Area; decide)).of_external_eq pu.mem)
    obtain ⟨w,pw,gw⟩ := x14bf pv
    obtain ⟨t,pt,gt⟩ := x14c1 pw
    refine ⟨t,route.join pt.route,mark.same pt.mem,?_,?_,?_,?_⟩
    · rw [ite_eq_right empty]; exact pt.toSite
    · rw [gt,gw,gv,gu,gb]; exact n
    · intro j hj
      have ix : j ≠ 0 := fun eq => hj (eq.symm ▸ (by unfold work; decide : (0 : Reg) ∈ work))
      have dst : j ≠ 8 := fun eq => hj (eq.symm ▸ (by unfold work; decide : (8 : Reg) ∈ work))
      rw [gt,gw,gv,gu,gb,setReg,ite_eq_right ix,setReg,ite_eq_right dst,ka j hj]
    · intro _
      refine ⟨?_,?_,?_⟩
      · rw [gt,gw,gv,gu,gb]; exact src
      · rw [gt,gw,gv,up,pu.mem,gu,gb]
        change gpr a 8 + memLoad a.external 0x10000c000 64 = _
        rw [base,mark.base old,BitVec.add_comm]; rfl
      · rw [gt,gw,BitVec.xor_self]; rfl

end JobChannel.HTTPS.Agent.ProcessResults.Decimal
