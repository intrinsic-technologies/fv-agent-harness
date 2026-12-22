import Harness.Proofs.ProcessResultsBody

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

private theorem pc2c6 (h : ToolsTrace.Cursor outputCode origin s 0x2c6) :
    ∃ t, ToolsTrace.Cursor outputCode origin t 0x2c9 ∧
      gpr t = gpr s ∧ cond t 15 = !((gpr s 0 == 0) || (gpr s 0).msb) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x2c9
    (test_r64_r64_effect_step 0x1000002c6 0x48 0xc0 (by decide) (by decide))
    (test_r64_r64_effect_exact 0x1000002c6 0x48 0xc0 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl,?_⟩
  have z : (CoreTransfer.status t).ZF = (gpr s 0 &&& gpr s 0 == 0) := e.flags.2.2.2.1
  have sign : (CoreTransfer.status t).SF = (gpr s 0 &&& gpr s 0).msb := e.flags.2.2.2.2.1
  have ov : (CoreTransfer.status t).OF = false := e.flags.2.2.2.2.2
  rw [CoreTransfer.cond,condHolds_15,z,sign,ov,BitVec.and_self]
  simp

private theorem pc2c9 (h : ToolsTrace.Cursor outputCode origin s 0x2c9) :
    ∃ t, ToolsTrace.Cursor outputCode origin t 0x2cc ∧
      gpr t = setReg (gpr s) 1 (mergeGPR 8 (if cond s 15 then 1 else 0) (gpr s 1)) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x2cc
    (X86Proofs.Lift.StepEffect.atFlags fun c => (setcc_r8_effect_step 0x1000002c9 15 0xc1 (by decide) (by decide) c))
    (X86Proofs.Lift.StepExact.atFlags fun c => (setcc_r8_effect_exact 0x1000002c9 15 0xc1 (by decide) (by decide) c))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 1) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl)⟩

private theorem pc2cc (h : ToolsTrace.Cursor outputCode origin s 0x2cc) :
    ∃ t, ToolsTrace.Cursor outputCode origin t 0x2cf ∧
      gpr t = gpr s ∧ cond t 14 = decide ((gpr s 0).toInt ≤ (gpr s 2).toInt) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x2cf
    (cmp_r64_r64_effect_step 0x1000002cc 0x48 0xd0 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x1000002cc 0x48 0xd0 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl,?_⟩
  have f : CoreTransfer.status t = cmpSpec (gpr s 0) (gpr s 2) := sameFlags e.flags
  rw [CoreTransfer.cond,condHolds_14,f,cmpSpec_ZF,Refine.cmpSpec_lt,Refine.beq_or_toInt_lt]

private theorem pc2cf (h : ToolsTrace.Cursor outputCode origin s 0x2cf) :
    ∃ t, ToolsTrace.Cursor outputCode origin t 0x2d2 ∧
      gpr t = setReg (gpr s) 2 (mergeGPR 8 (if cond s 14 then 1 else 0) (gpr s 2)) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x2d2
    (X86Proofs.Lift.StepEffect.atFlags fun c => (setcc_r8_effect_step 0x1000002cf 14 0xc2 (by decide) (by decide) c))
    (X86Proofs.Lift.StepExact.atFlags fun c => (setcc_r8_effect_exact 0x1000002cf 14 0xc2 (by decide) (by decide) c))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 2) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl)⟩

private theorem pc2d2 (h : ToolsTrace.Cursor outputCode origin s 0x2d2) :
    ∃ t, ToolsTrace.Cursor outputCode origin t 0x2d4 ∧
      gpr t = gpr s ∧ cond t 4 = (octet s 1 &&& octet s 2 == 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x2d4
    (test_r8_r8_effect_step 0x1000002d2 0xd1 (by decide) (by decide) (by decide))
    (test_r8_r8_effect_exact 0x1000002d2 0xd1 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl,?_⟩
  have z : (CoreTransfer.status t).ZF = (octet s 1 &&& octet s 2 == 0) := e.flags.2.2.2.1
  rw [CoreTransfer.cond,condHolds_4,z]

private theorem pc2d4 (h : ToolsTrace.Cursor outputCode origin s 0x2d4) :
    ∃ t, ToolsTrace.Cursor outputCode origin t 0x2d8 ∧
      gpr t = setReg (gpr s) 0 ((if cond s 4 then dword s 14 else dword s 0).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x2d8
    (X86Proofs.Lift.StepEffect.atFlags fun c => (cmov_r32_r32_rex_effect_step 0x1000002d4 4 0x41 (by decide) 0xc6 (by decide) c))
    (X86Proofs.Lift.StepExact.atFlags fun c => (cmov_r32_r32_rex_effect_exact 0x1000002d4 4 0x41 (by decide) 0xc6 (by decide) c))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 0) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)⟩

private theorem pc2d8 (h : ToolsTrace.Cursor outputCode origin s 0x2d8) :
    ∃ t, ToolsTrace.Cursor outputCode origin t 0x2db ∧
      gpr t = setReg (gpr s) 0 ((dword s 0 + dword s 9).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x2db
    (add_r32_r32_rex_effect_step 0x1000002d8 0x44 0xc8 (by decide) (by decide))
    (add_r32_r32_rex_effect_exact 0x1000002d8 0x44 0xc8 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 0) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl)⟩

private theorem pc2db (h : ToolsTrace.Cursor outputCode origin s 0x2db) :
    ∃ t, ToolsTrace.Cursor outputCode origin t 0x2dd ∧
      gpr t = gpr s ∧ cond t 5 = !(octet s 1 &&& octet s 2 == 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x2dd
    (test_r8_r8_effect_step 0x1000002db 0xd1 (by decide) (by decide) (by decide))
    (test_r8_r8_effect_exact 0x1000002db 0xd1 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl,?_⟩
  have z : (CoreTransfer.status t).ZF = (octet s 1 &&& octet s 2 == 0) := e.flags.2.2.2.1
  rw [CoreTransfer.cond,condHolds_5,z]

private theorem pc2dd (h : ToolsTrace.Cursor outputCode origin s 0x2dd) :
    ∃ t, ToolsTrace.Cursor outputCode origin t (if cond s 5 then 0x2a0 else 0x2df) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 5 then 0x2a0 else 0x2df)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000002dd) (jcc_rel8_effect_step 0x1000002dd 5 0xc1) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000002dd) (jcc_rel8_effect_exact 0x1000002dd 5 0xc1) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x2a0 else pcAt 0x2df) = _
                          cases cond s 5 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

theorem bodySent {off count : Nat} (h : Binary.Site outputCode s 0x2c6)
    (returned : gpr s 0 = word count) (size : gpr s 2 = word count)
    (offset : dword s 9 = word32 off) (positive : 0 < count) (small : count ≤ 4096) :
    ∃ t, ToolsTrace.Cursor outputCode s t 0x2a0 ∧ dword t 0 = word32 (off + count) ∧
      dword t 8 = dword s 8 ∧ gpr t 10 = gpr s 10 ∧ gpr t 13 = gpr s 13 ∧
      gpr t 4 = gpr s 4 ∧ gpr t 5 = gpr s 5 ∧ gpr t 12 = gpr s 12 := by
  obtain ⟨a,pa,ea,fa⟩ := pc2c6 h.tracked
  obtain ⟨b,pb,eb⟩ := pc2c9 pa
  obtain ⟨c,pc,ec,fc⟩ := pc2cc pb
  obtain ⟨d,pd,ed⟩ := pc2cf pc
  obtain ⟨e,pe,ee,fe⟩ := pc2d2 pd
  obtain ⟨f,pf,ef⟩ := pc2d4 pe
  obtain ⟨g,pg,eg⟩ := pc2d8 pf
  obtain ⟨i,pi,ei,fi⟩ := pc2db pg
  obtain ⟨j,pj,ej⟩ := pc2dd pi
  have sign : (word count).msb = false :=
    BitVec.msb_eq_false_iff_two_mul_lt.mpr (by rw [natWord (by omega)]; omega)
  have nz : word count ≠ 0 := by
    intro eq
    have z := congrArg BitVec.toNat eq
    rw [natWord (by omega)] at z
    exact (Nat.ne_of_gt positive) z
  have pos : cond a 15 = true := by rw [fa,returned,sign]; simp; exact nz
  have ok : cond c 14 = true := by
    have got : gpr b 0 = word count := by rw [eb,ea]; exact returned
    have want : gpr b 2 = word count := by rw [eb,ea]; exact size
    rw [fc,got,want,decide_eq_true (Int.le_refl _)]
  have left : octet d 1 = 1 := by rw [octet,ed,ec,eb,pos]; exact setWidth_mergeGPR8 _ _
  have right : octet d 2 = 1 := by rw [octet,ed,ok]; exact setWidth_mergeGPR8 _ _
  have valid : cond e 4 = false := by rw [fe,left,right]; decide
  have one : octet g 1 = 1 := by rw [octet,eg,ef,ee]; exact left
  have two : octet g 2 = 1 := by rw [octet,eg,ef,ee]; exact right
  rw [fi,one,two] at pj
  have old : dword e 0 = word32 count := by
    rw [dword,ee,ed,ec,eb,ea]
    exact (congrArg (BitVec.setWidth 32) returned).trans (Controller.shrink32 (by omega))
  have wrote : dword f 0 = word32 count := by
    rw [dword,ef,valid,old]; exact ToolsArgs.narrow32 _
  have off' : dword f 9 = word32 off := by
    rw [dword,ef,ee,ed,ec,eb,ea]; exact offset
  refine ⟨j,pj,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [dword,ej,ei,eg,wrote,off']
    refine (ToolsArgs.narrow32 _).trans ?_
    rw [BitVec.add_comm]
    exact (BitVec.ofNat_add ..).symm
  · rw [dword,ej,ei,eg,ef,ee,ed,ec,eb,ea]; rfl
  all_goals rw [ej,ei,eg,ef,ee,ed,ec,eb,ea]; rfl

theorem bodyStopped (h : Binary.Site outputCode s 0x2c6) (err : (gpr s 0).toInt ≤ 0) :
    ∃ t, ToolsTrace.Cursor outputCode s t 0x2df ∧
      gpr t 8 = gpr s 8 ∧ gpr t 9 = gpr s 9 ∧
      gpr t 4 = gpr s 4 ∧ gpr t 5 = gpr s 5 := by
  obtain ⟨a,pa,ea,fa⟩ := pc2c6 h.tracked
  obtain ⟨b,pb,eb⟩ := pc2c9 pa
  obtain ⟨c,pc,ec,fc⟩ := pc2cc pb
  obtain ⟨d,pd,ed⟩ := pc2cf pc
  obtain ⟨e,pe,ee,fe⟩ := pc2d2 pd
  obtain ⟨f,pf,ef⟩ := pc2d4 pe
  obtain ⟨g,pg,eg⟩ := pc2d8 pf
  obtain ⟨i,pi,ei,fi⟩ := pc2db pg
  obtain ⟨j,pj,ej⟩ := pc2dd pi
  have pos : cond a 15 = false := fa.trans (nonpositive _ err)
  have left : octet d 1 = 0 := by rw [octet,ed,ec,eb,pos]; exact setWidth_mergeGPR8 _ _
  have one : octet g 1 = 0 := by rw [octet,eg,ef,ee]; exact left
  have z : (0 : BitVec 8) &&& octet g 2 = 0 := BitVec.zero_and
  rw [fi,one,z] at pj
  refine ⟨j,pj,?_,?_,?_,?_⟩
  all_goals rw [ej,ei,eg,ef,ee,ed,ec,eb,ea]; rfl

end JobChannel.HTTPS.Agent.ProcessResults
