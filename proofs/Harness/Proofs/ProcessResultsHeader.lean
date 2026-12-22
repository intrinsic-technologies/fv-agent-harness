import Harness.Proofs.ProcessResultsWrite
import Harness.Proofs.ProcessToolsTrace

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

namespace JobChannel.HTTPS.Agent.ProcessResults
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared
open ToolsElf (outputCode outputFound headerAddr)
open Controller (word word32 natWord natWord32 octet_wide)
variable {s t u origin : CPU} {addr : Word} {bs xs : Bytes} {pc : Nat}

theorem clipWrite (v : BitVec 32) :
    ((if !decide (v.toNat < 4096) then 4096#32 else v).setWidth 64) =
      word (min v.toNat 4096) := by
  apply BitVec.eq_of_toNat_eq
  have h := v.isLt
  rw [natWord (by omega),BitVec.toNat_setWidth]
  split
  · rename_i large
    simp only [Bool.not_eq_true',decide_eq_false_iff_not] at large
    change 4096 = _
    omega
  · rename_i small
    simp only [Bool.not_eq_true',decide_eq_false_iff_not,Decidable.not_not] at small
    omega

private theorem at23f (h : ToolsTrace.Cursor outputCode origin s 0x23f) :
    ∃ t, ToolsTrace.Cursor outputCode origin t 0x245 ∧
      gpr t = gpr s ∧
      cond t 3 = !decide ((dword s 2).toNat < 0x1000) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x245
    (cmp_r32_imm32_effect_step 0x10000023f 0xfa 0x1000 (by decide) (by decide))
    (cmp_r32_imm32_effect_exact 0x10000023f 0xfa 0x1000 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 2) 0x1000 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_3,f,Refine.cmpSpec_CF]
    rfl

private theorem at245 (h : ToolsTrace.Cursor outputCode origin s 0x245) :
    ∃ t, ToolsTrace.Cursor outputCode origin t 0x249 ∧
      gpr t = setReg (gpr s) 2 ((if cond s 3 then dword s 13 else dword s 2).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x249
    (X86Proofs.Lift.StepEffect.atFlags fun c => (cmov_r32_r32_rex_effect_step 0x100000245 3 0x41 (by decide) 0xd5 (by decide) c))
    (X86Proofs.Lift.StepExact.atFlags fun c => (cmov_r32_r32_rex_effect_exact 0x100000245 3 0x41 (by decide) 0xd5 (by decide) c))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

private theorem at249 (h : ToolsTrace.Cursor outputCode origin s 0x249) :
    ∃ t, ToolsTrace.Cursor outputCode origin t 0x24b ∧
      gpr t = setReg (gpr s) 0 ((dword s 0).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x24b
    (mov_r32_r32_effect_step 0x100000249 0xc0 (by decide))
    (mov_r32_r32_effect_exact 0x100000249 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

private theorem at24b (h : ToolsTrace.Cursor outputCode origin s 0x24b) :
    ∃ t, ToolsTrace.Cursor outputCode origin t 0x24f ∧
      gpr t = setReg (gpr s) 6 ((gpr s 0 + (gpr s 5 <<< 0) + 0x0)) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x24f
    (lea_r64_effect_step 0x10000024b 0x48 (by decide) 6 (.sib 0 (some 5) 0 .none) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x10000024b 0x48 (by decide) 6 (.sib 0 (some 5) 0 .none) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

private theorem at24f (h : ToolsTrace.Cursor outputCode origin s 0x24f) :
    ∃ t, ToolsTrace.Cursor outputCode origin t 0x253 ∧
      gpr t = setReg (gpr s) 6 (gpr s 6 + (-0x2d#64)) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x253
    (add_r64_imm8_effect_step 0x10000024f 0x48 0xc6 0xd3 (by decide) (by decide) (by decide))
    (add_r64_imm8_effect_exact 0x10000024f 0x48 0xc6 0xd3 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.flags,.rip]; simp; exact ne) rfl

private theorem at253 (h : ToolsTrace.Cursor outputCode origin s 0x253) :
    ∃ t, ToolsTrace.Cursor outputCode origin t 0x258 ∧
      gpr t = setReg (gpr s) 7 (0x1) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x258
    (mov_r32_imm32_effect_step 0x100000253 0xbf (by decide) 0x1)
    (mov_r32_imm32_effect_exact 0x100000253 0xbf (by decide) 0x1)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

private theorem at258 (h : ToolsTrace.Cursor outputCode origin s 0x258) :
    ∃ t, ToolsTrace.Cursor outputCode origin t 0x25d ∧
      gpr t = setReg (gpr s) 0 (0x1) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x25d
    (mov_r32_imm32_effect_step 0x100000258 0xb8 (by decide) 0x1)
    (mov_r32_imm32_effect_exact 0x100000258 0xb8 (by decide) 0x1)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem writeHeaderFrame (p : Binary.Site outputCode s 0x23f) (cap : gpr s 13 = 4096) :
    ∃ t, ToolsTrace.Cursor outputCode s t 0x25d ∧
      ToolsElf.Issued t 1 ((dword s 0).setWidth 64 + headerAddr s) (dword s 2).toNat ∧
      gpr t 5 = gpr s 5 ∧
      gpr t 8 = gpr s 8 ∧
      gpr t 13 = gpr s 13 ∧ gpr t 4 = gpr s 4 ∧ gpr t 14 = gpr s 14 ∧ gpr t 12 = gpr s 12 := by
  obtain ⟨a,pa,ea,test⟩ := at23f p.tracked
  obtain ⟨b,pb,eb⟩ := at245 pa
  obtain ⟨c,pc,ec⟩ := at249 pb
  obtain ⟨d,pd,ed⟩ := at24b pc
  obtain ⟨e,pe,ee⟩ := at24f pd
  obtain ⟨f,pf,ef⟩ := at253 pe
  obtain ⟨g,pg,eg⟩ := at258 pf
  have limit : gpr b 2 = word (min (dword s 2).toNat 4096) := by
    rw [eb,test]
    simp only [dword,ea,cap]
    exact clipWrite (dword s 2)
  refine ⟨g,pg,⟨?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_,?_⟩
  · rw [eg]; rfl
  · rw [eg,ef]; rfl
  · simp only [dword,eg,ef,ee,ed,ec,eb,ea,setReg]
    change (dword s 0).setWidth 64 + (gpr s 5 <<< 0) + 0 + (-0x2d#64) = _
    rw [BitVec.shiftLeft_zero,Controller.plus_zero,BitVec.add_assoc]
    rfl
  · rw [eg,ef,ee,ed,ec]
    exact limit
  · rw [pg.rip]
    exact pg.toSite.part [0x0f,0x05] rfl rfl
  all_goals rw [eg,ef,ee,ed,ec,eb,ea]; rfl

private theorem pc224 (h : ToolsTrace.Cursor outputCode origin s 0x224) :
    ∃ t, ToolsTrace.Cursor outputCode origin t 0x226 ∧
      gpr t = setReg (gpr s) 0 ((dword s 0 ^^^ dword s 0).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x226
    (xor_r32_r32_effect_step 0x100000224 0xc0 (by decide))
    (xor_r32_r32_effect_exact 0x100000224 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 0) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl)⟩

private theorem pc226 (h : ToolsTrace.Cursor outputCode origin s 0x226) :
    ∃ t, ToolsTrace.Cursor outputCode origin t 0x230 ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x230
    (nop_m_effect_step 0x100000226 [0x66, 0x2E] (by decide) (by decide) (.sib 0 (some 0) 0 (.d32 0x0)) (by decide) (by decide) (by decide))
    (nop_m_effect_exact 0x100000226 [0x66, 0x2E] (by decide) (by decide) (.sib 0 (some 0) 0 (.d32 0x0)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

private theorem pc230 (h : ToolsTrace.Cursor outputCode origin s 0x230) :
    ∃ t, ToolsTrace.Cursor outputCode origin t 0x233 ∧
      gpr t = gpr s ∧ cond t 7 = !decide ((dword s 0).toNat ≤ 4) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x233
    (cmp_r32_imm8_effect_step 0x100000230 0xf8 0x4 (by decide) (by decide))
    (cmp_r32_imm8_effect_exact 0x100000230 0xf8 0x4 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl,?_⟩
  have f : CoreTransfer.status t = cmpSpec (dword s 0) 4 := sameFlags e.flags
  rw [CoreTransfer.cond,condHolds_7,f,Refine.cmpSpec_CF,cmpSpec_ZF,Refine.toNat_lt_or_beq]
  rfl

private theorem pc233 (h : ToolsTrace.Cursor outputCode origin s 0x233) :
    ∃ t, ToolsTrace.Cursor outputCode origin t (if cond s 7 then 0x287 else 0x235) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 7 then 0x287 else 0x235)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000233) (jcc_rel8_effect_step 0x100000233 7 0x52) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000233) (jcc_rel8_effect_exact 0x100000233 7 0x52) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 7 then pcAt 0x287 else pcAt 0x235) = _
                          cases cond s 7 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

private theorem pc235 (h : ToolsTrace.Cursor outputCode origin s 0x235) :
    ∃ t, ToolsTrace.Cursor outputCode origin t 0x238 ∧
      gpr t = setReg (gpr s) 8 ((dword s 0).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x238
    (mov_r32_r32_rex_effect_step 0x100000235 0x41 0xc0 (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x100000235 0x41 0xc0 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 8) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.rip]; simp; exact ne) rfl)⟩

private theorem pc238 (h : ToolsTrace.Cursor outputCode origin s 0x238) :
    ∃ t, ToolsTrace.Cursor outputCode origin t 0x23d ∧
      gpr t = setReg (gpr s) 2 (5) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x23d
    (mov_r32_imm32_effect_step 0x100000238 0xba (by decide) 0x5)
    (mov_r32_imm32_effect_exact 0x100000238 0xba (by decide) 0x5)
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 2) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl)⟩

private theorem pc23d (h : ToolsTrace.Cursor outputCode origin s 0x23d) :
    ∃ t, ToolsTrace.Cursor outputCode origin t 0x23f ∧
      gpr t = setReg (gpr s) 2 ((dword s 2 - dword s 0).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x23f
    (sub_r32_r32_effect_step 0x10000023d 0xc2 (by decide))
    (sub_r32_r32_effect_exact 0x10000023d 0xc2 (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 2) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl)⟩

structure Issuing (s : CPU) (pc : Nat) (addr : Word) (n : Nat) : Prop where
  site : Binary.Site outputCode s pc
  call : ToolsElf.Issued s 1 addr n
  limit : gpr s 13 = 4096

theorem beginWrite (h : Binary.Site outputCode s 0x224) (cap : gpr s 13 = 4096) :
    ∃ t, ToolsTrace.LocalPath outputCode s t ∧ Issuing t 0x25d (headerAddr s) 5 ∧ t.external = s.external ∧
      gpr t 8 = 0 ∧ headerAddr t = headerAddr s ∧
      gpr t 4 = gpr s 4 ∧ gpr t 14 = gpr s 14 ∧ gpr t 12 = gpr s 12 := by
  obtain ⟨a,pa,ea⟩ := pc224 h.tracked
  obtain ⟨b,pb,eb⟩ := pc226 pa
  obtain ⟨c,pc,ec,fc⟩ := pc230 pb
  obtain ⟨d,pd,ed⟩ := pc233 pc
  have zero : dword b 0 = 0 := by rw [dword,eb,ea,BitVec.xor_self]; rfl
  rw [fc,zero] at pd
  obtain ⟨e,pe,ee⟩ := pc235 pd
  obtain ⟨f,pf,ef⟩ := pc238 pe
  obtain ⟨g,pg,eg⟩ := pc23d pf
  have base : headerAddr g = headerAddr s := by
    rw [headerAddr,eg,ef,ee,ed,ec,eb,ea]; rfl
  have limit : gpr g 13 = 4096 := by rw [eg,ef,ee,ed,ec,eb,ea]; exact cap
  have len : dword g 2 = 5 := by
    have z : dword f 0 = 0 := by rw [dword,ef,ee,ed,ec]; exact zero
    have five : dword f 2 = 5 := by rw [dword,ef]; rfl
    rw [dword,eg,z,five]; exact ToolsArgs.narrow32 _ |>.trans (by decide)
  obtain ⟨t,pt,call,bp,off,keep,sp,exitFlag,argEnd⟩ := writeHeaderFrame pg.toSite limit
  have start : dword g 0 = 0 := by rw [dword,eg,ef,ee,ed,ec]; exact zero
  rw [start,base,len,show (0 : BitVec 32).setWidth 64 = 0#64 by rfl,BitVec.zero_add] at call
  refine ⟨t,pg.route.join pt.route,⟨pt.toSite,call,keep.trans limit⟩,pt.mem.trans pg.mem,?_,?_,?_,?_,?_⟩
  · have z : dword d 0 = 0 := by rw [dword,ed,ec]; exact zero
    rw [off,eg,ef,ee,z]; rfl
  · rw [headerAddr,bp]; exact base
  · rw [sp,eg,ef,ee,ed,ec,eb,ea]; rfl
  · rw [exitFlag,eg,ef,ee,ed,ec,eb,ea]; rfl
  · rw [argEnd,eg,ef,ee,ed,ec,eb,ea]; rfl

theorem afterHeader (h : Binary.Site outputCode s 0x230) (done : dword s 0 = 5) :
    ∃ t, ToolsTrace.Cursor outputCode s t 0x287 ∧ gpr t = gpr s := by
  obtain ⟨a,pa,ea,fa⟩ := pc230 h.tracked
  obtain ⟨t,pt,et⟩ := pc233 pa
  rw [fa,done] at pt
  exact ⟨t,pt,et.trans ea⟩

end JobChannel.HTTPS.Agent.ProcessResults
