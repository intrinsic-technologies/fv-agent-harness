import Harness.Proofs.ProcessResultsPayload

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

open ToolsElf (preludeCode preludeFound)

private theorem pc278 (h : ToolsTrace.Cursor outputCode origin s 0x278) :
    ∃ t, ToolsTrace.Cursor outputCode origin t 0x27d ∧
      gpr t = setReg (gpr s) 0 (1) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x27d
    (mov_r32_imm32_effect_step 0x100000278 0xb8 (by decide) 0x1)
    (mov_r32_imm32_effect_exact 0x100000278 0xb8 (by decide) 0x1)
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 0) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,Component.rip]; simp; exact ne) rfl)⟩

private theorem pc27d (h : ToolsTrace.Cursor outputCode origin s 0x27d) :
    ∃ t, ToolsTrace.Cursor outputCode origin t 0x281 ∧
      gpr t = gpr s ∧
      cond t 2 = decide ((dword s 8).toNat < 5) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x281
    (cmp_r32_imm8_rex_effect_step 0x10000027d 0x41 0xf8 0x5 (by decide) (by decide) (by decide))
    (cmp_r32_imm8_rex_effect_exact 0x10000027d 0x41 0xf8 0x5 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,Component.rip]; simp) rfl,?_⟩
  have f : CoreTransfer.status t = cmpSpec (dword s 8) 5 := sameFlags e.flags
  rw [CoreTransfer.cond,condHolds_2,f,Refine.cmpSpec_CF]
  rfl

private theorem pc281 (h : ToolsTrace.Cursor outputCode origin s 0x281) :
    ∃ t, ToolsTrace.Cursor outputCode origin t (if cond s 2 then 0x55 else 0x287) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 2 then 0x55 else 0x287)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000281) (jcc_rel32_effect_step 0x100000281 2 0xfffffdce) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000281) (jcc_rel32_effect_exact 0x100000281 2 0xfffffdce) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 2 then pcAt 0x55 else pcAt 0x287) = _; cases cond s 2 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

private theorem pc2df (h : ToolsTrace.Cursor outputCode origin s 0x2df) :
    ∃ t, ToolsTrace.Cursor outputCode origin t 0x2e4 ∧
      gpr t = setReg (gpr s) 3 (1) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x2e4
    (mov_r32_imm32_effect_step 0x1000002df 0xbb (by decide) 0x1)
    (mov_r32_imm32_effect_exact 0x1000002df 0xbb (by decide) 0x1)
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 3) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 3,Component.rip]; simp; exact ne) rfl)⟩

private theorem pc2e4 (h : ToolsTrace.Cursor outputCode origin s 0x2e4) :
    ∃ t, ToolsTrace.Cursor outputCode origin t 0x2e7 ∧
      gpr t = setReg (gpr s) 14 ((dword s 14 ^^^ dword s 14).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x2e7
    (xor_r32_r32_rex_effect_step 0x1000002e4 0x45 0xf6 (by decide) (by decide))
    (xor_r32_r32_rex_effect_exact 0x1000002e4 0x45 0xf6 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 14) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,Component.flags,Component.rip]; simp; exact ne) rfl)⟩

private theorem pc2e7 (h : ToolsTrace.Cursor outputCode origin s 0x2e7) :
    ∃ t, ToolsTrace.Cursor outputCode origin t 0x2ea ∧
      gpr t = gpr s ∧
      cond t 7 = !decide ((dword s 8).toNat ≤ (dword s 9).toNat) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x2ea
    (cmp_r32_r32_rex_effect_step 0x1000002e7 0x45 0xc8 (by decide) (by decide))
    (cmp_r32_r32_rex_effect_exact 0x1000002e7 0x45 0xc8 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,Component.rip]; simp) rfl,?_⟩
  have f : CoreTransfer.status t = cmpSpec (dword s 8) (dword s 9) := sameFlags e.flags
  rw [CoreTransfer.cond,condHolds_7,f,Refine.cmpSpec_CF,cmpSpec_ZF,Refine.toNat_lt_or_beq]

private theorem pc2ea (h : ToolsTrace.Cursor outputCode origin s 0x2ea) :
    ∃ t, ToolsTrace.Cursor outputCode origin t 0x2ee ∧
      gpr t = setReg (gpr s) 14 (mergeGPR 8 (if cond s 7 then 1 else 0) (gpr s 14)) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x2ee
    (X86Proofs.Lift.StepEffect.atFlags fun c => (setcc_r8_rex_effect_step 0x1000002ea 7 0x41 (by decide) 0xc6 (by decide) c))
    (X86Proofs.Lift.StepExact.atFlags fun c => (setcc_r8_rex_effect_exact 0x1000002ea 7 0x41 (by decide) 0xc6 (by decide) c))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 14) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,Component.rip]; simp; exact ne) rfl)⟩

private theorem pc2ee (h : ToolsTrace.Cursor outputCode origin s 0x2ee) :
    ∃ t, ToolsTrace.Cursor outputCode origin t 0x2f0 ∧
      gpr t = setReg (gpr s) 0 ((dword s 3).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x2f0
    (mov_r32_r32_effect_step 0x1000002ee 0xd8 (by decide))
    (mov_r32_r32_effect_exact 0x1000002ee 0xd8 (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 0) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,Component.rip]; simp; exact ne) rfl)⟩

private theorem pc2f0 (h : ToolsTrace.Cursor outputCode origin s 0x2f0) :
    ∃ t, ToolsTrace.Cursor outputCode origin t 0x55 ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x55
    (jmp_rel32_effect_step_data 0x1000002f0 0xfffffd60 (Nat.lt_of_lt_of_le (by decide) wide))
    (jmp_rel32_effect_exact_data 0x1000002f0 0xfffffd60 (Nat.lt_of_lt_of_le (by decide) wide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

private theorem pc55 (h : ToolsTrace.Cursor preludeCode origin s 0x55) :
    ∃ t, ToolsTrace.Cursor preludeCode origin t 0x57 ∧
      gpr t = setReg (gpr s) 3 ((dword s 0).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x57
    (mov_r32_r32_effect_step 0x100000055 0xc3 (by decide))
    (mov_r32_r32_effect_exact 0x100000055 0xc3 (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 3) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 3,Component.rip]; simp; exact ne) rfl)⟩

private theorem pc57 (h : ToolsTrace.Cursor preludeCode origin s 0x57) :
    ∃ t, ToolsTrace.Cursor preludeCode origin t 0x5a ∧
      gpr t = gpr s ∧
      cond t 5 = !(dword s 14 == 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x5a
    (test_r32_r32_rex_effect_step 0x100000057 0x45 0xf6 (by decide) (by decide))
    (test_r32_r32_rex_effect_exact 0x100000057 0x45 0xf6 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,Component.rip]; simp) rfl,?_⟩
  have z : (CoreTransfer.status t).ZF = (dword s 14 &&& dword s 14 == 0) := e.flags.2.2.2.1
  rw [CoreTransfer.cond,condHolds_5,z,BitVec.and_self]

private theorem pc5a (h : ToolsTrace.Cursor preludeCode origin s 0x5a) :
    ∃ t, ToolsTrace.Cursor preludeCode origin t (if cond s 5 then 0x422 else 0x60) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 5 then 0x422 else 0x60)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000005a) (jcc_rel32_effect_step 0x10000005a 5 0x3c2) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000005a) (jcc_rel32_effect_exact 0x10000005a 5 0x3c2) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x422 else pcAt 0x60) = _; cases cond s 5 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

private theorem pc60 (h : ToolsTrace.Cursor preludeCode origin s 0x60) :
    ∃ t, ToolsTrace.Cursor preludeCode origin t 0x63 ∧
      gpr t = setReg (gpr s) 8 ((dword s 8 ^^^ dword s 8).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x63
    (xor_r32_r32_rex_effect_step 0x100000060 0x45 0xc0 (by decide) (by decide))
    (xor_r32_r32_rex_effect_exact 0x100000060 0x45 0xc0 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 8) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,Component.flags,Component.rip]; simp; exact ne) rfl)⟩

private theorem pc63 (h : ToolsTrace.Cursor preludeCode origin s 0x63) :
    ∃ t, ToolsTrace.Cursor preludeCode origin t 0x77 ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x77
    (jmp_rel8_effect_step_data 0x100000063 0x12 (Nat.lt_of_lt_of_le (by decide) wide))
    (jmp_rel8_effect_exact_data 0x100000063 0x12 (Nat.lt_of_lt_of_le (by decide) wide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

theorem afterPayload (site : Binary.Site outputCode s 0x2e4) :
    ∃ t, ToolsTrace.Cursor outputCode s t 0x55 ∧
      dword t 14 = (if (dword s 9).toNat < (dword s 8).toNat then 1 else 0) ∧
      gpr t 4 = gpr s 4 ∧ gpr t 5 = gpr s 5 ∧ gpr t 13 = gpr s 13 ∧ gpr t 12 = gpr s 12 := by
  obtain ⟨a,pa,ea⟩ := pc2e4 site.tracked
  obtain ⟨b,pb,eb,test⟩ := pc2e7 pa
  obtain ⟨c,pc,ec⟩ := pc2ea pb
  obtain ⟨d,pd,ed⟩ := pc2ee pc
  obtain ⟨t,pt,et⟩ := pc2f0 pd
  have eight : dword a 8 = dword s 8 := by rw [dword,ea]; rfl
  have nine : dword a 9 = dword s 9 := by rw [dword,ea]; rfl
  have zero : gpr b 14 = 0 := by rw [eb,ea,BitVec.xor_self]; rfl
  refine ⟨t,pt,?_,?_,?_,?_,?_⟩
  · rw [dword,et,ed,ec,test,zero,eight,nine]
    by_cases lt : (dword s 9).toNat < (dword s 8).toNat
    · rw [decide_eq_false (Nat.not_le.mpr lt),ite_eq_left lt]; rfl
    · rw [decide_eq_true (Nat.le_of_not_gt lt),ite_eq_right lt]; rfl
  all_goals rw [et,ed,ec,eb,ea]; rfl

theorem failedHeader (site : Binary.Site outputCode s 0x25f)
    (err : (gpr s 0).toInt ≤ 0) (off : gpr s 8 = 0) (stop : dword s 14 = 1) :
    ∃ t, ToolsTrace.Cursor outputCode s t 0x55 ∧ dword t 14 = 1 ∧ gpr t 4 = gpr s 4 := by
  obtain ⟨a,pa,idx,flag,sp,_⟩ := headerStopped site err
  obtain ⟨b,pb,eb⟩ := pc278 pa
  obtain ⟨c,pc,ec,test⟩ := pc27d pb
  obtain ⟨t,pt,et⟩ := pc281 pc
  have z : dword b 8 = 0 := by rw [dword,eb]; exact congrArg (BitVec.setWidth 32) (idx.trans off)
  rw [test,z] at pt
  refine ⟨t,pt,?_,?_⟩
  · rw [dword,et,ec,eb]; exact (congrArg (BitVec.setWidth 32) flag).trans stop
  · rw [et,ec,eb]; exact sp

theorem failedPayload (site : Binary.Site outputCode s 0x2c6)
    (err : (gpr s 0).toInt ≤ 0) (lt : (dword s 9).toNat < (dword s 8).toNat) :
    ∃ t, ToolsTrace.Cursor outputCode s t 0x55 ∧ dword t 14 = 1 ∧ gpr t 4 = gpr s 4 := by
  obtain ⟨a,pa,len,idx,sp,_⟩ := bodyStopped site err
  obtain ⟨b,pb,eb⟩ := pc2df pa
  obtain ⟨t,pt,flag,stack,_⟩ := afterPayload pb.toSite
  have eight : dword b 8 = dword s 8 := by rw [dword,eb]; exact congrArg (BitVec.setWidth 32) len
  have nine : dword b 9 = dword s 9 := by rw [dword,eb]; exact congrArg (BitVec.setWidth 32) idx
  refine ⟨t,pb.join pt,?_,?_⟩
  · rw [flag,eight,nine,ite_eq_left lt]
  · rw [stack,eb]; exact sp

theorem cycleDecision (site : Binary.Site preludeCode s 0x55) :
    ∃ t, ToolsTrace.Cursor preludeCode s t (if dword s 14 = 0 then 0x60 else 0x422) ∧
      gpr t 4 = gpr s 4 ∧ gpr t 5 = gpr s 5 ∧ gpr t 13 = gpr s 13 ∧ gpr t 12 = gpr s 12 := by
  obtain ⟨a,pa,ea⟩ := pc55 site.tracked
  obtain ⟨b,pb,eb,test⟩ := pc57 pa
  obtain ⟨t,pt,et⟩ := pc5a pb
  have eq : dword a 14 = dword s 14 := by rw [dword,ea]; rfl
  rw [test,eq] at pt
  refine ⟨t,?_,?_,?_,?_,?_⟩
  · by_cases ok : dword s 14 = 0 <;> simpa [ok] using pt
  all_goals rw [et,eb,ea]; rfl

theorem restart (h : BodyDone s xs) (live : Loaded s.external) :
    ∃ a t, ToolsTrace.Cursor outputCode s a 0x55 ∧ ToolsTrace.Cursor preludeCode a t 0x77 ∧
      gpr t 8 = 0 ∧ Saved s t := by
  obtain ⟨site,idx,len⟩ := h
  obtain ⟨a,pa,flag,sp,bp,cap,args⟩ := afterPayload site
  rw [idx,len,ite_eq_right (Nat.lt_irrefl _)] at flag
  have mem : Loaded a.external := by rw [pa.mem]; exact live
  obtain ⟨b,pb,sp',bp',cap',args'⟩ := cycleDecision
    (s := a) ⟨pa.ready,pa.rip,wide,mem.code preludeFound⟩
  rw [ite_eq_left flag] at pb
  obtain ⟨c,pc,ec⟩ := pc60 pb
  obtain ⟨t,pt,et⟩ := pc63 pc
  refine ⟨a,t,pa,pt,?_,?_,?_,?_,?_,pt.mem.trans pa.mem⟩
  · rw [et,ec,BitVec.xor_self]; rfl
  · rw [et,ec]; exact sp'.trans sp
  · rw [et,ec]; exact bp'.trans bp
  · rw [et,ec]; exact cap'.trans cap
  · rw [et,ec]; exact args'.trans args

end JobChannel.HTTPS.Agent.ProcessResults
