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

private theorem x13e9 (h : ToolsTrace.Cursor minusCode origin s 0x13e9)
    (read : DataReadable s (gpr s 7 + 8) 8) :
    ∃ t, ToolsTrace.Cursor minusCode origin t 0x13ed ∧ gpr t = setReg (gpr s) 0 (memLoad s.external (gpr s 7 + 8) 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x13ed
    (mov_r64_m64_effect_step_data 0x1000013e9 0x48 (by decide) 0 (.base 7 (.d8 8)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x1000013e9 0x48 (by decide) 0 (.base 7 (.d8 8)) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact written (t := t) (s := s) (d := 0) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)

private theorem x13ed (h : ToolsTrace.Cursor minusCode origin s 0x13ed)
    (read : DataReadable s (gpr s 7 + 16) 8) :
    ∃ t, ToolsTrace.Cursor minusCode origin t 0x13f1 ∧ gpr t = setReg (gpr s) 8 (memLoad s.external (gpr s 7 + 16) 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x13f1
    (mov_r64_m64_effect_step_data 0x1000013ed 0x4c (by decide) 0 (.base 7 (.d8 16)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x1000013ed 0x4c (by decide) 0 (.base 7 (.d8 16)) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact written (t := t) (s := s) (d := 8) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.rip]; simp; exact ne) rfl)

private theorem x13f1 (h : ToolsTrace.Cursor minusCode origin s 0x13f1) :
    ∃ t, ToolsTrace.Cursor minusCode origin t 0x13f5 ∧ gpr t = setReg (gpr s) 9 (gpr s 0 + 1) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x13f5
    (lea_r64_effect_step 0x1000013f1 0x4c (by decide) 1 (.base 0 (.d8 0x1)) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000013f1 0x4c (by decide) 1 (.base 0 (.d8 0x1)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact written (t := t) (s := s) (d := 9) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 9,.rip]; simp; exact ne) rfl)

private theorem x13f5 (h : ToolsTrace.Cursor minusCode origin s 0x13f5) :
    ∃ t, ToolsTrace.Cursor minusCode origin t 0x13f8 ∧ gpr t = setReg (gpr s) 10 (gpr s 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x13f8
    (mov_r64_r64_effect_step 0x1000013f5 0x49 0xc2 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000013f5 0x49 0xc2 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact written (t := t) (s := s) (d := 10) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 10,.rip]; simp; exact ne) rfl)

private theorem x13f8 (h : ToolsTrace.Cursor minusCode origin s 0x13f8) :
    ∃ t, ToolsTrace.Cursor minusCode origin t 0x13fb ∧ gpr t = setReg (gpr s) 10 (~~~(gpr s 10)) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x13fb
    (not_r64_effect_step 0x1000013f8 0x49 0xd2 (by decide) (by decide) (by decide))
    (not_r64_effect_exact 0x1000013f8 0x49 0xd2 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact written (t := t) (s := s) (d := 10) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 10,.rip]; simp; exact ne) rfl)

private theorem x13fb (h : ToolsTrace.Cursor minusCode origin s 0x13fb) :
    ∃ t, ToolsTrace.Cursor minusCode origin t 0x13fe ∧ gpr t = setReg (gpr s) 10 (gpr s 10 + gpr s 8) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x13fe
    (add_r64_r64_effect_step 0x1000013fb 0x4d 0xc2 (by decide) (by decide))
    (add_r64_r64_effect_exact 0x1000013fb 0x4d 0xc2 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact written (t := t) (s := s) (d := 10) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 10,.flags,.rip]; simp; exact ne) rfl)

private theorem x13fe (h : ToolsTrace.Cursor minusCode origin s 0x13fe) :
    ∃ t, ToolsTrace.Cursor minusCode origin t 0x1400 ∧ gpr t = setReg (gpr s) 2 (((dword s 2) ^^^ (dword s 2)).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1400
    (xor_r32_r32_effect_step 0x1000013fe 0xd2 (by decide))
    (xor_r32_r32_effect_exact 0x1000013fe 0xd2 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact written (t := t) (s := s) (d := 2) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl)

private theorem x1400 (h : ToolsTrace.Cursor minusCode origin s 0x1400) :
    ∃ t, ToolsTrace.Cursor minusCode origin t 0x1403 ∧ gpr t = gpr s ∧
      cond t 7 = !decide ((gpr s 8).toNat ≤ (gpr s 9).toNat) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1403
    (cmp_r64_r64_effect_step 0x100001400 0x4d 0xc8 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x100001400 0x4d 0xc8 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl,?_⟩
  have f : CoreTransfer.status t = cmpSpec (gpr s 8) (gpr s 9) := sameFlags e.flags
  rw [CoreTransfer.cond,condHolds_7,f,Refine.cmpSpec_CF,cmpSpec_ZF,Refine.toNat_lt_or_beq]

private theorem x1403 (h : ToolsTrace.Cursor minusCode origin s 0x1403) :
    ∃ t, ToolsTrace.Cursor minusCode origin t 0x1407 ∧ gpr t = setReg (gpr s) 2 (if cond s 7 then gpr s 10 else gpr s 2) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1407
    (X86Proofs.Lift.StepEffect.atFlags fun c => (cmov_r64_r64_effect_step 0x100001403 7 0x49 (by decide) 0xd2 (by decide) c))
    (X86Proofs.Lift.StepExact.atFlags fun c => (cmov_r64_r64_effect_exact 0x100001403 7 0x49 (by decide) 0xd2 (by decide) c))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact written (t := t) (s := s) (d := 2) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl)

private theorem available (h : Binary.Site minusCode s 0x13e9) (old : Accum s xs)
    (ptr : gpr s 7 = 0x10000c000) :
    ∃ t, ToolsTrace.Cursor minusCode s t 0x1407 ∧
      gpr t 2 = word (16384 - used xs) ∧ gpr t 0 = word (used xs) ∧
      gpr t 6 = gpr s 6 ∧ gpr t 1 = gpr s 1 ∧ Keep s t work := by
  have live := old.descriptor.image
  obtain ⟨a,pa,ea⟩ := x13e9 h.tracked (live.read (by rw [ptr]; unfold Area; decide))
  have pa7 : gpr a 7 = 0x10000c000 := by rw [ea]; exact ptr
  have la : Loaded a.external := pa.mem.symm ▸ live
  obtain ⟨b,pb,eb⟩ := x13ed pa (la.read (by rw [pa7]; unfold Area; decide))
  have off : gpr a 0 = word (used xs) := by rw [ea,ptr]; exact current old
  have cap : gpr b 8 = 0x4001 := by rw [eb,pa.mem,pa7]; exact old.descriptor.cap
  have start : gpr b 0 = word (used xs) := by rw [eb]; exact off
  obtain ⟨c,pc,ec⟩ := x13f1 pb
  obtain ⟨u,pu,ed⟩ := x13f5 pc
  obtain ⟨e,pe,ee⟩ := x13f8 pu
  obtain ⟨f,pf,ef⟩ := x13fb pe
  obtain ⟨g,pg,eg⟩ := x13fe pf
  obtain ⟨i,pi,ei,big⟩ := x1400 pg
  obtain ⟨t,pt,et⟩ := x1403 pi
  have gc : gpr g 8 = 0x4001 := by rw [eg,ef,ee,ed,ec]; exact cap
  have plus : gpr g 9 = word (used xs) + 1 := by rw [eg,ef,ee,ed,ec,start]; rfl
  have space : gpr g 10 = ~~~(word (used xs)) + 0x4001 := by
    rw [eg,ef,ee,ed,ec]
    change ~~~(gpr b 0) + gpr b 8 = _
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
    simp only [setReg,ne.1,ne.2.2.1,ne.2.2.2.2.1,ne.2.2.2.2.2.1,ne.2.2.2.2.2.2.1,ite_false]

private theorem x1407 (h : ToolsTrace.Cursor minusCode origin s 0x1407) :
    ∃ t, ToolsTrace.Cursor minusCode origin t 0x140d ∧ gpr t = setReg (gpr s) 8 (1) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x140d
    (mov_r32_imm32_rex_effect_step 0x100001407 0x41 0xb8 (by decide) (by decide) 1)
    (mov_r32_imm32_rex_effect_exact 0x100001407 0x41 0xb8 (by decide) (by decide) 1)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact written (t := t) (s := s) (d := 8) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.rip]; simp; exact ne) rfl)

private theorem x140d (h : ToolsTrace.Cursor minusCode origin s 0x140d) :
    ∃ t, ToolsTrace.Cursor minusCode origin t 0x1410 ∧ gpr t = gpr s ∧ cond t 5 = !(gpr s 2 == 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1410
    (test_r64_r64_effect_step 0x10000140d 0x48 0xd2 (by decide) (by decide))
    (test_r64_r64_effect_exact 0x10000140d 0x48 0xd2 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl,?_⟩
  have z : (CoreTransfer.status t).ZF = ((gpr s 2 &&& gpr s 2) == 0) := e.flags.2.2.2.1
  rw [CoreTransfer.cond,condHolds_5,z,BitVec.and_self]

private theorem x1410 (h : ToolsTrace.Cursor minusCode origin s 0x1410) :
    ∃ t, ToolsTrace.Cursor minusCode origin t (if cond s 5 then 0x141c else 0x1412) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 5 then 0x141c else 0x1412)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001410)
      (jcc_rel8_effect_step 0x100001410 5 0xa) (fun _ ip => ⟨ip,fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001410)
      (jcc_rel8_effect_exact 0x100001410 5 0xa) (fun _ ip => ⟨ip,fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x141c else pcAt 0x1412) = _
                          cases cond s 5 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

private theorem x1412 (h : Binary.Site minusCode s 0x1412)
    (w : DataWritable s (gpr s 7 + 24) 4) :
    ∃ t, ToolsTrace.PutBlock s t 0x1419 (gpr s 7 + 24) (1#32) := by
  refine ToolsTrace.putBlock (n := 32) h 0x1419 w (1#32)
    (mov_m32_imm32_effect_step_data 0x100001412 (.base 7 (.d8 24)) (by decide) (by decide) (by decide) 1)
    (mov_m32_imm32_effect_exact_data 0x100001412 (.base 7 (.d8 24)) (by decide) (by decide) (by decide) 1)
    ⟨h.rip,w⟩ rfl rfl (by rw [movM32Imm32Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM32Imm32Effect]) rfl)

private theorem x1419 (h : ToolsTrace.Cursor minusCode origin s 0x1419) :
    ∃ t, ToolsTrace.Cursor minusCode origin t 0x141c ∧ gpr t = setReg (gpr s) 8 (gpr s 2) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x141c
    (mov_r64_r64_effect_step 0x100001419 0x49 0xd0 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001419 0x49 0xd0 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact written (t := t) (s := s) (d := 8) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.rip]; simp; exact ne) rfl)

private theorem x141c (h : ToolsTrace.Cursor minusCode origin s 0x141c) :
    ∃ t, ToolsTrace.Cursor minusCode origin t 0x141f ∧ gpr t = gpr s ∧ cond t 4 = (gpr s 8 == 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x141f
    (test_r64_r64_effect_step 0x10000141c 0x4d 0xc0 (by decide) (by decide))
    (test_r64_r64_effect_exact 0x10000141c 0x4d 0xc0 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl,?_⟩
  have z : (CoreTransfer.status t).ZF = ((gpr s 8 &&& gpr s 8) == 0) := e.flags.2.2.2.1
  rw [CoreTransfer.cond,condHolds_4,z,BitVec.and_self]

private theorem x141f (h : ToolsTrace.Cursor minusCode origin s 0x141f) :
    ∃ t, ToolsTrace.Cursor minusCode origin t (if cond s 4 then 0x143c else 0x1421) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 4 then 0x143c else 0x1421)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000141f)
      (jcc_rel8_effect_step 0x10000141f 4 0x1b) (fun _ ip => ⟨ip,fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000141f)
      (jcc_rel8_effect_exact 0x10000141f 4 0x1b) (fun _ ip => ⟨ip,fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x143c else pcAt 0x1421) = _
                          cases cond s 4 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

private theorem x1421 (h : ToolsTrace.Cursor minusCode origin s 0x1421)
    (read : DataReadable s (gpr s 7 + 0) 8) :
    ∃ t, ToolsTrace.Cursor minusCode origin t 0x1424 ∧ gpr t = setReg (gpr s) 0 (gpr s 0 + memLoad s.external (gpr s 7 + 0) 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1424
    (add_r64_m64_effect_step_data 0x100001421 0x48 (by decide) 0 (.base 7 .none) (by decide) (by decide) (by decide))
    (add_r64_m64_effect_exact_data 0x100001421 0x48 (by decide) 0 (.base 7 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact written (t := t) (s := s) (d := 0) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl)

private theorem x1424 (h : ToolsTrace.Cursor minusCode origin s 0x1424) :
    ∃ t, ToolsTrace.Cursor minusCode origin t 0x1426 ∧ gpr t = setReg (gpr s) 2 (((dword s 2) ^^^ (dword s 2)).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1426
    (xor_r32_r32_effect_step 0x100001424 0xd2 (by decide))
    (xor_r32_r32_effect_exact 0x100001424 0xd2 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact written (t := t) (s := s) (d := 2) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl)

private theorem x1426 (h : ToolsTrace.Cursor minusCode origin s 0x1426) :
    ∃ t, ToolsTrace.Cursor minusCode origin t 0x1430 ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1430
    (nop_m_effect_step 0x100001426 [0x66,0x2e] (by decide) (by decide) (.sib 0 (some 0) 0 (.d32 0)) (by decide) (by decide) (by decide))
    (nop_m_effect_exact 0x100001426 [0x66,0x2e] (by decide) (by decide) (.sib 0 (some 0) 0 (.d32 0)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

private theorem x1430 (h : Binary.Site minusCode s 0x1430)
    (w : DataWritable s (gpr s 0 + (gpr s 2 <<< 0) + 0) 1) :
    ∃ t, ToolsTrace.PutBlock s t 0x1434 (gpr s 0 + (gpr s 2 <<< 0) + 0) (45#8) := by
  refine ToolsTrace.putBlock (n := 8) h 0x1434 w (45#8)
    (mov_m8_imm8_effect_step_data 0x100001430 (.sib 0 (some 2) 0 .none) (by decide) (by decide) (by decide) 0x2d)
    (mov_m8_imm8_effect_exact_data 0x100001430 (.sib 0 (some 2) 0 .none) (by decide) (by decide) (by decide) 0x2d)
    ⟨h.rip,w⟩ rfl rfl (by rw [movM8Imm8Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM8Imm8Effect]) rfl)

private theorem x1434 (h : ToolsTrace.Cursor minusCode origin s 0x1434) :
    ∃ t, ToolsTrace.Cursor minusCode origin t 0x1437 ∧ gpr t = setReg (gpr s) 2 (gpr s 2 + 1) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1437
    (inc_r64_effect_step 0x100001434 0x48 0xc2 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x100001434 0x48 0xc2 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact written (t := t) (s := s) (d := 2) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl)

private theorem x1437 (h : ToolsTrace.Cursor minusCode origin s 0x1437) :
    ∃ t, ToolsTrace.Cursor minusCode origin t 0x143a ∧ gpr t = gpr s ∧
      cond t 5 = !(gpr s 8 == gpr s 2) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x143a
    (cmp_r64_r64_effect_step 0x100001437 0x49 0xd0 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x100001437 0x49 0xd0 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl,?_⟩
  have f : CoreTransfer.status t = cmpSpec (gpr s 8) (gpr s 2) := sameFlags e.flags
  rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

private theorem x143a (h : ToolsTrace.Cursor minusCode origin s 0x143a) :
    ∃ t, ToolsTrace.Cursor minusCode origin t (if cond s 5 then 0x1430 else 0x143c) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 5 then 0x1430 else 0x143c)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000143a)
      (jcc_rel8_effect_step 0x10000143a 5 0xf4) (fun _ ip => ⟨ip,fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000143a)
      (jcc_rel8_effect_exact 0x10000143a 5 0xf4) (fun _ ip => ⟨ip,fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x1430 else pcAt 0x143c) = _
                          cases cond s 5 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

private theorem x143c (h : ToolsTrace.Cursor minusCode origin s 0x143c)
    (read : DataReadable s (gpr s 7 + 8) 8) :
    ∃ t, ToolsTrace.Cursor minusCode origin t 0x1440 ∧ gpr t = setReg (gpr s) 8 (gpr s 8 + memLoad s.external (gpr s 7 + 8) 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1440
    (add_r64_m64_effect_step_data 0x10000143c 0x4c (by decide) 0 (.base 7 (.d8 8)) (by decide) (by decide) (by decide))
    (add_r64_m64_effect_exact_data 0x10000143c 0x4c (by decide) 0 (.base 7 (.d8 8)) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact written (t := t) (s := s) (d := 8) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.flags,.rip]; simp; exact ne) rfl)

private theorem x1440 (h : Binary.Site minusCode s 0x1440)
    (w : DataWritable s (gpr s 7 + 8) 8) :
    ∃ t, ToolsTrace.PutBlock s t 0x1444 (gpr s 7 + 8) (gpr s 8) := by
  refine ToolsTrace.putBlock (n := 64) h 0x1444 w (gpr s 8)
    (mov_m64_r64_effect_step_data 0x100001440 0x4c (by decide) 0 (.base 7 (.d8 8)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x100001440 0x4c (by decide) 0 (.base 7 (.d8 8)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM64R64Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM64R64Effect]) rfl)

private theorem emitSign (h : Binary.Site minusCode s 0x13e9)
    (old : Accum s xs) (arg : gpr s 7 = 0x10000c000) :
    ∃ a v : CPU, ToolsTrace.LocalPath minusCode s v ∧ Binary.Site minusCode v 0x143c ∧
      Marked s a xs [45] ∧
      Changed a.external v.external (SpanAt (dest xs) (clipped xs [45]).length) ∧
      Resident v.external (dest xs) (clipped xs [45]) ∧
      gpr v 8 = word (clipped xs [45]).length ∧
      gpr v 6 = gpr s 6 ∧ gpr v 1 = gpr s 1 ∧ Keep s v work := by
  obtain ⟨a,pa,space,base,av,ac,ka⟩ := available h old arg
  obtain ⟨b,pb,gb⟩ := x1407 pa
  obtain ⟨c,pc,gc,test⟩ := x140d pb
  obtain ⟨d,pd,gd⟩ := x1410 pc
  have free : gpr b 2 = word (16384 - used xs) := by rw [gb]; exact space
  have dp : gpr d 7 = 0x10000c000 := by
    rw [gd,gc,gb]; exact (ka 7 (by unfold work; decide)).trans arg
  have dm : Loaded d.external := pd.mem.symm ▸ old.descriptor.image
  rw [test,free] at pd
  by_cases fit : xs.length + 1 ≤ 16384
  · have neq : word (16384 - used xs) ≠ 0 := by
      intro eq
      have n := congrArg BitVec.toNat eq
      rw [natWord (by omega)] at n
      change 16384 - used xs = 0 at n
      unfold used at n
      omega
    have nn : (word (16384 - used xs) == 0) = false := by simpa using neq
    rw [nn] at pd
    obtain ⟨e,pe,ge,z⟩ := x141c pd
    obtain ⟨f,pf,gf⟩ := x141f pe
    have d8 : gpr d 8 = 1 := by rw [gd,gc,gb]; rfl
    rw [z,d8] at pf
    have fp : gpr f 7 = 0x10000c000 := by rw [gf,ge,dp]
    have fm : Loaded f.external := pf.mem.symm ▸ old.descriptor.image
    obtain ⟨g,pg,gg⟩ := x1421 pf (fm.read (by rw [fp]; unfold Area; decide))
    obtain ⟨i,pi,gi⟩ := x1424 pg
    obtain ⟨j,pj,gj⟩ := x1426 pi
    have n : gpr j 2 = 0 := by rw [gj,gi,BitVec.xor_self]; rfl
    have offset : gpr f 0 = word (used xs) := by rw [gf,ge,gd,gc,gb]; exact base
    have addr : gpr j 0 + (gpr j 2 <<< 0) + 0 = dest xs := by
      rw [n,gj,gi,gg,pf.mem,fp,offset]
      change word (used xs) + memLoad s.external 0x10000c000 64 + 0#64 + 0#64 = _
      rw [old.descriptor.ptr,BitVec.add_zero,BitVec.add_zero,BitVec.add_comm]; rfl
    have small := maxUsed xs
    have dnat := dest_nat xs
    have area : Area (dest xs) 1 := .inl (by omega)
    have jm : Loaded j.external := pj.mem.symm ▸ old.descriptor.image
    obtain ⟨w,st⟩ := x1430 pj.toSite (jm.write (by rw [addr]; exact area))
    have wm : w.external = memStore s.external (dest xs) (45#8) := by
      rw [st.mem,addr,pj.mem]
    have delta : Changed s.external w.external (SpanAt (dest xs) 1) := by
      rw [wm]; exact change _ _ _ (by omega)
    have site : Binary.Site minusCode w 0x1434 :=
      ⟨st.ready,st.rip,wide,(delta.live old.descriptor.image).code minusFound⟩
    obtain ⟨l,pl,gl⟩ := x1434 site.tracked
    obtain ⟨m,pm,gm,again⟩ := x1437 pl
    obtain ⟨v,pv,gv⟩ := x143a pm
    have j8 : gpr j 8 = 1 := by rw [gj,gi,gg,gf,ge]; exact d8
    have l2 : gpr l 2 = 1 := by rw [gl,st.regs,n]; rfl
    have l8 : gpr l 8 = 1 := by rw [gl,st.regs]; exact j8
    rw [again,l2,l8] at pv
    have clip : clipped xs [45] = [45] := by
      unfold clipped used
      rw [List.take_of_length_le (by rw [List.length_singleton]; omega)]
    refine ⟨s,v,(st.path pj).join pv.route,pv.toSite,.clear rfl fit,?_,?_,?_,?_,?_,?_⟩
    · rw [pv.mem,clip]; exact delta
    · rw [pv.mem,wm,clip]; exact old.descriptor.image.put _ 45 area
    · rw [gv,gm,l8,clip]; rfl
    · rw [gv,gm,gl,st.regs,gj,gi,gg,gf,ge,gd,gc,gb]; exact av
    · rw [gv,gm,gl,st.regs,gj,gi,gg,gf,ge,gd,gc,gb]; exact ac
    · intro r hr
      have ne : ∀ r, r ∉ work → r ≠ 2 ∧ r ≠ 0 ∧ r ≠ 8 := by unfold work; decide
      obtain ⟨h2,h0,h8⟩ := ne r hr
      rw [gv,gm,gl,st.regs,gj,gi,gg,gf,ge,gd,gc,gb]
      simp only [setReg,h2,h0,h8,ite_false,ka r hr]
  · have full : 16384 - used xs = 0 := by unfold used; omega
    rw [full] at pd
    have d2 : gpr d 2 = 0 := by rw [gd,gc,free,full]; rfl
    obtain ⟨w,st⟩ := x1412 pd.toSite (dm.write (by rw [dp]; unfold Area; decide))
    have wm : w.external = memStore s.external 0x10000c018 (1#32) := by
      rw [st.mem,dp,pd.mem]; rfl
    have mark : Marked s w xs [45] := .set old.descriptor.image wm
      (by rw [List.length_singleton]; omega)
    have site : Binary.Site minusCode w 0x1419 :=
      ⟨st.ready,st.rip,wide,(mark.frame.live old.descriptor.image).code minusFound⟩
    obtain ⟨e,pe,ge⟩ := x1419 site.tracked
    obtain ⟨f,pf,gf,z⟩ := x141c pe
    obtain ⟨v,pv,gv⟩ := x141f pf
    have e8 : gpr e 8 = 0 := by rw [ge,st.regs]; exact d2
    rw [z,e8] at pv
    have clip : clipped xs [45] = [] := by rw [clipped,full,List.take_zero]
    refine ⟨v,v,(st.path pd).join pv.route,pv.toSite,mark.same pv.mem,.refl,?_,?_,?_,?_,?_⟩
    · rw [clip]; exact Resident.nil
    · rw [gv,gf,e8,clip]; rfl
    · rw [gv,gf,ge,st.regs,gd,gc,gb]; exact av
    · rw [gv,gf,ge,st.regs,gd,gc,gb]; exact ac
    · intro r hr
      have h8 : r ≠ 8 := fun eq => hr (eq.symm ▸ (by unfold work; decide : (8 : Reg) ∈ work))
      rw [gv,gf,ge,st.regs,gd,gc,gb]
      simp only [setReg,h8,ite_false,ka r hr]

theorem sign (h : Binary.Site minusCode s 0x13e9) (old : Accum s xs)
    (arg : gpr s 7 = 0x10000c000) :
    ∃ t, Written minusCode 0x1444 s t (xs ++ [45]) ∧
      gpr t 8 = word (used (xs ++ [45])) ∧ gpr t 6 = gpr s 6 ∧ gpr t 1 = gpr s 1 := by
  obtain ⟨a,v,path,site,mark,ch,data,count,value,stride,keep⟩ := emitSign h old arg
  have mem := ch.live (mark.frame.live old.descriptor.image)
  have ptr : gpr v 7 = 0x10000c000 := (keep 7 (by unfold work; decide)).trans arg
  obtain ⟨w,pw,gw⟩ := x143c site.tracked (mem.read (by rw [ptr]; unfold Area; decide))
  have wp : gpr w 7 = 0x10000c000 := by rw [gw]; exact ptr
  have total : gpr w 8 = word (used (xs ++ [45])) := by
    rw [gw,ptr]
    change gpr v 8 + memLoad v.external 0x10000c008 64 = _
    rw [count,mark.currentCount old ch,BitVec.add_comm,← saturation]
    exact (BitVec.ofNat_add ..).symm
  have wm : Loaded w.external := pw.mem.symm ▸ mem
  obtain ⟨t,st⟩ := x1440 pw.toSite (wm.write (by rw [wp]; unfold Area; decide))
  rw [wp,total] at st
  obtain ⟨buf,frame⟩ := complete old mark (v := w) (by rw [pw.mem]; exact ch)
    (by rw [pw.mem]; exact data) st
  refine ⟨t,⟨path.join (st.path pw),⟨st.ready,st.rip,wide,buf.descriptor.image.code minusFound⟩,
    buf,frame,?_⟩,by rw [st.regs,total],by rw [st.regs,gw]; exact value,
    by rw [st.regs,gw]; exact stride⟩
  intro j hj
  have ne : j ≠ 8 := fun eq => hj (eq.symm ▸ (by unfold work; decide : (8 : Reg) ∈ work))
  rw [st.regs,gw,setReg,ite_eq_right ne,keep j hj]

end JobChannel.HTTPS.Agent.ProcessResults.Decimal
