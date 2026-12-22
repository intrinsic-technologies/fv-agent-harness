import Harness.Proofs.ProcessToolsBuffers
import Harness.Proofs.ProcessToolsTrace
import X86Proofs.Instructions.Not.Generated.R.Triple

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
open ToolsElf (putCode putFound)
open Controller (word word32 natWord natWord32 octet_wide)
variable {s t u origin : CPU} {addr : Word} {bs xs : Bytes} {pc : Nat}

variable {src dst : Word} {n : Nat}

private theorem pc1130 (h : ToolsTrace.Cursor putCode origin s 0x1130)
    (read : DataReadable s (gpr s 7 + 8) 8) :
    ∃ t, ToolsTrace.Cursor putCode origin t 0x1134 ∧
      gpr t = setReg (gpr s) 0 (memLoad s.external (gpr s 7 + 8) 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1134
    (mov_r64_m64_effect_step_data 0x100001130 0x48 (by decide) 0 (.base 7 (.d8 8)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x100001130 0x48 (by decide) 0 (.base 7 (.d8 8)) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 0) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)⟩

private theorem pc1134 (h : ToolsTrace.Cursor putCode origin s 0x1134)
    (read : DataReadable s (gpr s 7 + 16) 8) :
    ∃ t, ToolsTrace.Cursor putCode origin t 0x1138 ∧
      gpr t = setReg (gpr s) 8 (memLoad s.external (gpr s 7 + 16) 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1138
    (mov_r64_m64_effect_step_data 0x100001134 0x4c (by decide) 0 (.base 7 (.d8 16)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x100001134 0x4c (by decide) 0 (.base 7 (.d8 16)) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 8) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.rip]; simp; exact ne) rfl)⟩

private theorem pc1138 (h : ToolsTrace.Cursor putCode origin s 0x1138) :
    ∃ t, ToolsTrace.Cursor putCode origin t 0x113c ∧
      gpr t = setReg (gpr s) 9 (gpr s 0 + 1) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x113c
    (lea_r64_effect_step 0x100001138 0x4c (by decide) 1 (.base 0 (.d8 1)) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001138 0x4c (by decide) 1 (.base 0 (.d8 1)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 9) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 9,.rip]; simp; exact ne) rfl)⟩

private theorem pc113c (h : ToolsTrace.Cursor putCode origin s 0x113c) :
    ∃ t, ToolsTrace.Cursor putCode origin t 0x113f ∧
      gpr t = setReg (gpr s) 10 (gpr s 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x113f
    (mov_r64_r64_effect_step 0x10000113c 0x49 0xc2 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x10000113c 0x49 0xc2 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 10) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 10,.rip]; simp; exact ne) rfl)⟩

private theorem pc113f (h : ToolsTrace.Cursor putCode origin s 0x113f) :
    ∃ t, ToolsTrace.Cursor putCode origin t 0x1142 ∧
      gpr t = setReg (gpr s) 10 (~~~(gpr s 10)) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1142
    (not_r64_effect_step 0x10000113f 0x49 0xd2 (by decide) (by decide) (by decide))
    (not_r64_effect_exact 0x10000113f 0x49 0xd2 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 10) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 10,.rip]; simp; exact ne) rfl)⟩

private theorem pc1142 (h : ToolsTrace.Cursor putCode origin s 0x1142) :
    ∃ t, ToolsTrace.Cursor putCode origin t 0x1145 ∧
      gpr t = setReg (gpr s) 10 (gpr s 10 + gpr s 8) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1145
    (add_r64_r64_effect_step 0x100001142 0x4d 0xc2 (by decide) (by decide))
    (add_r64_r64_effect_exact 0x100001142 0x4d 0xc2 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 10) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 10,.flags,.rip]; simp; exact ne) rfl)⟩

private theorem pc1145 (h : ToolsTrace.Cursor putCode origin s 0x1145) :
    ∃ t, ToolsTrace.Cursor putCode origin t 0x1147 ∧
      gpr t = setReg (gpr s) 1 (((dword s 1) ^^^ (dword s 1)).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1147
    (xor_r32_r32_effect_step 0x100001145 0xc9 (by decide))
    (xor_r32_r32_effect_exact 0x100001145 0xc9 (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 1) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl)⟩

private theorem pc1147 (h : ToolsTrace.Cursor putCode origin s 0x1147) :
    ∃ t, ToolsTrace.Cursor putCode origin t 0x114a ∧
      gpr t = gpr s ∧ cond t 7 = !decide ((gpr s 8).toNat ≤ (gpr s 9).toNat) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x114a
    (cmp_r64_r64_effect_step 0x100001147 0x4d 0xc8 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x100001147 0x4d 0xc8 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl,?_⟩
  have f : CoreTransfer.status t = cmpSpec (gpr s 8) (gpr s 9) := sameFlags e.flags
  rw [CoreTransfer.cond,condHolds_7,f,Refine.cmpSpec_CF,cmpSpec_ZF,Refine.toNat_lt_or_beq]

private theorem pc114a (h : ToolsTrace.Cursor putCode origin s 0x114a) (more : cond s 7 = true) :
    ∃ t, ToolsTrace.Cursor putCode origin t 0x114e ∧
      gpr t = setReg (gpr s) 1 (gpr s 10) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x114e
    (cmov_r64_r64_effect_step 0x10000114a 7 0x49 (by decide) 0xca (by decide) true)
    (cmov_r64_r64_effect_exact 0x10000114a 7 0x49 (by decide) 0xca (by decide) true)
    ⟨h.rip,more⟩ rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 1) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl)⟩

private theorem pc114e (h : ToolsTrace.Cursor putCode origin s 0x114e) :
    ∃ t, ToolsTrace.Cursor putCode origin t 0x1151 ∧
      gpr t = gpr s ∧ cond t 3 = !decide ((gpr s 1).toNat < (gpr s 2).toNat) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1151
    (cmp_r64_r64_effect_step 0x10000114e 0x48 0xd1 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x10000114e 0x48 0xd1 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl,?_⟩
  have f : CoreTransfer.status t = cmpSpec (gpr s 1) (gpr s 2) := sameFlags e.flags
  rw [CoreTransfer.cond,condHolds_3,f,Refine.cmpSpec_CF]

private theorem pc1151 (h : ToolsTrace.Cursor putCode origin s 0x1151) :
    ∃ t, ToolsTrace.Cursor putCode origin t (if cond s 3 then 0x115d else 0x1153) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 3 then 0x115d else 0x1153)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001151) (jcc_rel8_effect_step 0x100001151 3 0xa) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001151) (jcc_rel8_effect_exact 0x100001151 3 0xa) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    h.rip rfl rfl rfl (by change (if cond s 3 then pcAt 0x115d else pcAt 0x1153) = _
                          cases cond s 3 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

private theorem pc115d (h : ToolsTrace.Cursor putCode origin s 0x115d) :
    ∃ t, ToolsTrace.Cursor putCode origin t 0x1160 ∧
      gpr t = gpr s ∧ cond t 4 = (gpr s 2 == 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1160
    (test_r64_r64_effect_step 0x10000115d 0x48 0xd2 (by decide) (by decide))
    (test_r64_r64_effect_exact 0x10000115d 0x48 0xd2 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl,?_⟩
  have z : (CoreTransfer.status t).ZF = ((gpr s 2 &&& gpr s 2) == 0) := e.flags.2.2.2.1
  rw [CoreTransfer.cond,condHolds_4,z,BitVec.and_self]

private theorem pc1160 (h : ToolsTrace.Cursor putCode origin s 0x1160) :
    ∃ t, ToolsTrace.Cursor putCode origin t (if cond s 4 then 0x1182 else 0x1162) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 4 then 0x1182 else 0x1162)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001160) (jcc_rel8_effect_step 0x100001160 4 0x20) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001160) (jcc_rel8_effect_exact 0x100001160 4 0x20) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x1182 else pcAt 0x1162) = _
                          cases cond s 4 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

theorem appendCapacity {off : Nat} (h : Binary.Site putCode s 0x1130) (live : Loaded s.external)
    (ptr : gpr s 7 = 0x10000c000) (len : memLoad s.external 0x10000c008 64 = word off)
    (size : memLoad s.external 0x10000c010 64 = 0x4001)
    (small : off < 16384) (fits : off + (gpr s 2).toNat ≤ 16384) :
    ∃ t, ToolsTrace.Cursor putCode s t (if gpr s 2 = 0 then 0x1182 else 0x1162) ∧
      gpr t 0 = word off ∧ Keep s t [0,1,8,9,10] := by
  obtain ⟨a,pa,ea⟩ := pc1130 h.tracked (live.read (by rw [ptr]; unfold Area; decide))
  have pa7 : gpr a 7 = 0x10000c000 := by rw [ea]; exact ptr
  have la : Loaded a.external := pa.mem.symm ▸ live
  obtain ⟨b,pb,eb⟩ := pc1134 pa (la.read (by rw [pa7]; unfold Area; decide))
  have zero : gpr a 0 = word off := by rw [ea,ptr]; exact len
  have cap : gpr b 8 = 0x4001 := by rw [eb,pa.mem,pa7]; exact size
  obtain ⟨c,pc,ec⟩ := pc1138 pb
  obtain ⟨d,pd,ed⟩ := pc113c pc
  obtain ⟨e,pe,ee⟩ := pc113f pd
  obtain ⟨f,pf,ef⟩ := pc1142 pe
  obtain ⟨g,pg,eg⟩ := pc1145 pf
  obtain ⟨i,pi,ei,big⟩ := pc1147 pg
  have g8 : gpr g 8 = 0x4001 := by rw [eg,ef,ee,ed,ec]; exact cap
  have b0 : gpr b 0 = word off := by rw [eb]; exact zero
  have g9 : gpr g 9 = word (off+1) := by
    rw [eg,ef,ee,ed,ec,b0]; exact Controller.successor _
  have g10 : (gpr g 10).toNat = 16384 - off := by
    rw [eg,ef,ee,ed,ec]
    change (~~~(gpr b 0) + gpr b 8).toNat = _
    rw [cap,b0,BitVec.toNat_add,BitVec.toNat_not,natWord (by omega),
      show (0x4001 : Word).toNat = 16385 by rfl]
    omega
  have enough : cond i 7 = true := by
    rw [big,g8,g9,natWord (by omega),show (0x4001 : Word).toNat = 16385 by rfl,
      decide_eq_false (by omega)]
    rfl
  obtain ⟨l,pl,el⟩ := pc114a pi enough
  obtain ⟨m,pm,em,fit⟩ := pc114e pl
  have room : (gpr l 1).toNat = 16384 - off := by rw [el,ei]; exact g10
  have l2 : gpr l 2 = gpr s 2 := by rw [el,ei,eg,ef,ee,ed,ec,eb,ea]; rfl
  obtain ⟨o,po,eo⟩ := pc1151 pm
  rw [fit,room,l2,decide_eq_false (by omega),ite_eq_left (by rfl)] at po
  obtain ⟨q,pq,eq,z⟩ := pc115d po
  obtain ⟨t,pt,et⟩ := pc1160 pq
  simp only [z,eo,em,l2,beq_iff_eq] at pt
  refine ⟨t,pt,?_,?_⟩
  · rw [et,eq,eo,em,el,ei,eg,ef,ee,ed,ec]; exact b0
  · intro j ne
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ne
    rw [et,eq,eo,em,el,ei,eg,ef,ee,ed,ec,eb,ea]
    simp only [setReg,ite_eq_right ne.1,ite_eq_right ne.2.1,ite_eq_right ne.2.2.1,
      ite_eq_right ne.2.2.2.1,ite_eq_right ne.2.2.2.2]

private theorem pc1163 (h : ToolsTrace.Cursor putCode origin s 0x1163) :
    ∃ t, ToolsTrace.Cursor putCode origin t 0x1166 ∧
      gpr t = setReg (gpr s) 5 (gpr s 4) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1166
    (mov_r64_r64_effect_step 0x100001163 0x48 0xe5 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001163 0x48 0xe5 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 5) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 5,.rip]; simp; exact ne) rfl)⟩

private theorem pc1166 (h : ToolsTrace.Cursor putCode origin s 0x1166)
    (read : DataReadable s (gpr s 7 + 0) 8) :
    ∃ t, ToolsTrace.Cursor putCode origin t 0x1169 ∧
      gpr t = setReg (gpr s) 0 (gpr s 0 + memLoad s.external (gpr s 7 + 0) 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1169
    (add_r64_m64_effect_step_data 0x100001166 0x48 (by decide) 0 (.base 7 .none) (by decide) (by decide) (by decide))
    (add_r64_m64_effect_exact_data 0x100001166 0x48 (by decide) 0 (.base 7 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 0) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl)⟩

private theorem pc1169 (h : ToolsTrace.Cursor putCode origin s 0x1169) :
    ∃ t, ToolsTrace.Cursor putCode origin t 0x116b ∧
      gpr t = setReg (gpr s) 1 (((dword s 1) ^^^ (dword s 1)).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x116b
    (xor_r32_r32_effect_step 0x100001169 0xc9 (by decide))
    (xor_r32_r32_effect_exact 0x100001169 0xc9 (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 1) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl)⟩

private theorem pc116b (h : ToolsTrace.Cursor putCode origin s 0x116b) :
    ∃ t, ToolsTrace.Cursor putCode origin t 0x1170 ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1170
    (nop_m_effect_step 0x10000116b [] (by decide) (by decide) (.sib 0 (some 0) 0 (.d8 0)) (by decide) (by decide) (by decide))
    (nop_m_effect_exact 0x10000116b [] (by decide) (by decide) (.sib 0 (some 0) 0 (.d8 0)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

theorem readyToCopy {off : Nat} {dst : Word} (h : Binary.Site putCode s 0x1163) (live : Loaded s.external)
    (ptr : gpr s 7 = 0x10000c000) (len : gpr s 0 = word off)
    (base : memLoad s.external 0x10000c000 64 = dst) :
    ∃ t, ToolsTrace.Cursor putCode s t 0x1170 ∧ gpr t 0 = bump dst off ∧
      gpr t 1 = 0 ∧ Keep s t [0,1,5] := by
  obtain ⟨a,pa,ea⟩ := pc1163 h.tracked
  have la : Loaded a.external := pa.mem.symm ▸ live
  have a7 : gpr a 7 = 0x10000c000 := by rw [ea]; exact ptr
  have a0 : gpr a 0 = word off := by rw [ea]; exact len
  obtain ⟨b,pb,eb⟩ := pc1166 pa (la.read (by rw [a7]; unfold Area; decide))
  obtain ⟨c,pc,ec⟩ := pc1169 pb
  obtain ⟨t,pt,et⟩ := pc116b pc
  refine ⟨t,pt,?_,?_,?_⟩
  · rw [et,ec,eb,pa.mem,a0,a7]
    change word off + memLoad s.external 0x10000c000 64 = _
    rw [base,BitVec.add_comm]; rfl
  · rw [et,ec,BitVec.xor_self]; rfl
  · intro j ne
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ne
    rw [et,ec,eb,ea]
    simp only [setReg,ite_eq_right ne.1,ite_eq_right ne.2.1,ite_eq_right ne.2.2]

end JobChannel.HTTPS.Agent.ProcessResults
