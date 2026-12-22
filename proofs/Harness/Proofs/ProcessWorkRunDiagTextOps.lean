import Harness.Proofs.ProcessWorkRunDiagBuffer
import Harness.Proofs.ProcessToolsBuffers
import X86Proofs.Instructions.Not.Generated.R.Triple

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

namespace Harness.Proofs.ProcessWorkRun.Diagnostic
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open JobChannel.HTTPS.Agent ToolsShared
open ToolsElf (strCode strFound)
open JobChannel.Controller (word natWord)

variable {s t origin : CPU} {sp : Word}

private theorem pc11ab (h : ToolsTrace.Cursor strCode origin s 0x11ab)
    (read : DataReadable s (gpr s 7 + 8) 8) :
    ∃ t, ToolsTrace.Cursor strCode origin t 0x11af ∧
      gpr t = setReg (gpr s) 0 (memLoad s.external (gpr s 7 + 8) 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x11af
    (mov_r64_m64_effect_step_data 0x1000011ab 0x48 (by decide) 0 (.base 7 (.d8 8)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x1000011ab 0x48 (by decide) 0 (.base 7 (.d8 8)) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 0) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)⟩

private theorem pc11af (h : ToolsTrace.Cursor strCode origin s 0x11af)
    (read : DataReadable s (gpr s 7 + 16) 8) :
    ∃ t, ToolsTrace.Cursor strCode origin t 0x11b3 ∧
      gpr t = setReg (gpr s) 8 (memLoad s.external (gpr s 7 + 16) 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x11b3
    (mov_r64_m64_effect_step_data 0x1000011af 0x4c (by decide) 0 (.base 7 (.d8 16)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x1000011af 0x4c (by decide) 0 (.base 7 (.d8 16)) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 8) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.rip]; simp; exact ne) rfl)⟩

private theorem pc11b3 (h : ToolsTrace.Cursor strCode origin s 0x11b3) :
    ∃ t, ToolsTrace.Cursor strCode origin t 0x11b7 ∧
      gpr t = setReg (gpr s) 9 (gpr s 0 + 1) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x11b7
    (lea_r64_effect_step 0x1000011b3 0x4c (by decide) 1 (.base 0 (.d8 1)) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000011b3 0x4c (by decide) 1 (.base 0 (.d8 1)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 9) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 9,.rip]; simp; exact ne) rfl)⟩

private theorem pc11b7 (h : ToolsTrace.Cursor strCode origin s 0x11b7) :
    ∃ t, ToolsTrace.Cursor strCode origin t 0x11ba ∧
      gpr t = setReg (gpr s) 10 (gpr s 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x11ba
    (mov_r64_r64_effect_step 0x1000011b7 0x49 0xc2 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000011b7 0x49 0xc2 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 10) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 10,.rip]; simp; exact ne) rfl)⟩

private theorem pc11ba (h : ToolsTrace.Cursor strCode origin s 0x11ba) :
    ∃ t, ToolsTrace.Cursor strCode origin t 0x11bd ∧
      gpr t = setReg (gpr s) 10 (~~~(gpr s 10)) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x11bd
    (not_r64_effect_step 0x1000011ba 0x49 0xd2 (by decide) (by decide) (by decide))
    (not_r64_effect_exact 0x1000011ba 0x49 0xd2 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 10) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 10,.rip]; simp; exact ne) rfl)⟩

private theorem pc11bd (h : ToolsTrace.Cursor strCode origin s 0x11bd) :
    ∃ t, ToolsTrace.Cursor strCode origin t 0x11c0 ∧
      gpr t = setReg (gpr s) 10 (gpr s 10 + gpr s 8) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x11c0
    (add_r64_r64_effect_step 0x1000011bd 0x4d 0xc2 (by decide) (by decide))
    (add_r64_r64_effect_exact 0x1000011bd 0x4d 0xc2 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 10) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 10,.flags,.rip]; simp; exact ne) rfl)⟩

private theorem pc11c0 (h : ToolsTrace.Cursor strCode origin s 0x11c0) :
    ∃ t, ToolsTrace.Cursor strCode origin t 0x11c2 ∧
      gpr t = setReg (gpr s) 2 (((dword s 2) ^^^ (dword s 2)).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x11c2
    (xor_r32_r32_effect_step 0x1000011c0 0xd2 (by decide))
    (xor_r32_r32_effect_exact 0x1000011c0 0xd2 (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 2) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl)⟩

private theorem pc11c2 (h : ToolsTrace.Cursor strCode origin s 0x11c2) :
    ∃ t, ToolsTrace.Cursor strCode origin t 0x11c5 ∧
      gpr t = gpr s ∧ cond t 7 = !decide ((gpr s 8).toNat ≤ (gpr s 9).toNat) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x11c5
    (cmp_r64_r64_effect_step 0x1000011c2 0x4d 0xc8 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x1000011c2 0x4d 0xc8 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl,?_⟩
  have f : JobChannel.CoreTransfer.status t = cmpSpec (gpr s 8) (gpr s 9) := sameFlags e.flags
  rw [JobChannel.CoreTransfer.cond,condHolds_7,f,Refine.cmpSpec_CF,cmpSpec_ZF,Refine.toNat_lt_or_beq]

private theorem pc11c5 (h : ToolsTrace.Cursor strCode origin s 0x11c5) (more : cond s 7 = true) :
    ∃ t, ToolsTrace.Cursor strCode origin t 0x11c9 ∧
      gpr t = setReg (gpr s) 2 (gpr s 10) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x11c9
    (cmov_r64_r64_effect_step 0x1000011c5 7 0x49 (by decide) 0xd2 (by decide) true)
    (cmov_r64_r64_effect_exact 0x1000011c5 7 0x49 (by decide) 0xd2 (by decide) true)
    ⟨h.rip,more⟩ rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 2) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl)⟩

private theorem pc11c9 (h : ToolsTrace.Cursor strCode origin s 0x11c9) :
    ∃ t, ToolsTrace.Cursor strCode origin t 0x11cc ∧
      gpr t = setReg (gpr s) 8 (gpr s 1) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x11cc
    (mov_r64_r64_effect_step 0x1000011c9 0x49 0xc8 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000011c9 0x49 0xc8 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 8) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.rip]; simp; exact ne) rfl)⟩

private theorem pc11cc (h : ToolsTrace.Cursor strCode origin s 0x11cc) :
    ∃ t, ToolsTrace.Cursor strCode origin t 0x11cf ∧
      gpr t = gpr s ∧ cond t 3 = !decide ((gpr s 2).toNat < (gpr s 1).toNat) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x11cf
    (cmp_r64_r64_effect_step 0x1000011cc 0x48 0xca (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x1000011cc 0x48 0xca (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl,?_⟩
  have f : JobChannel.CoreTransfer.status t = cmpSpec (gpr s 2) (gpr s 1) := sameFlags e.flags
  rw [JobChannel.CoreTransfer.cond,condHolds_3,f,Refine.cmpSpec_CF]

private theorem pc11cf (h : ToolsTrace.Cursor strCode origin s 0x11cf) :
    ∃ t, ToolsTrace.Cursor strCode origin t (if cond s 3 then 0x11db else 0x11d1) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 3 then 0x11db else 0x11d1)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000011cf) (jcc_rel8_effect_step 0x1000011cf 3 0xa) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000011cf) (jcc_rel8_effect_exact 0x1000011cf 3 0xa) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    h.rip rfl rfl rfl (by change (if cond s 3 then pcAt 0x11db else pcAt 0x11d1) = _
                          cases cond s 3 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

private theorem pc11db (h : ToolsTrace.Cursor strCode origin s 0x11db) :
    ∃ t, ToolsTrace.Cursor strCode origin t 0x11de ∧
      gpr t = gpr s ∧ cond t 4 = (gpr s 8 == 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x11de
    (test_r64_r64_effect_step 0x1000011db 0x4d 0xc0 (by decide) (by decide))
    (test_r64_r64_effect_exact 0x1000011db 0x4d 0xc0 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl,?_⟩
  have z : (JobChannel.CoreTransfer.status t).ZF = ((gpr s 8 &&& gpr s 8) == 0) := e.flags.2.2.2.1
  rw [JobChannel.CoreTransfer.cond,condHolds_4,z,BitVec.and_self]

private theorem pc11de (h : ToolsTrace.Cursor strCode origin s 0x11de) :
    ∃ t, ToolsTrace.Cursor strCode origin t (if cond s 4 then 0x1202 else 0x11e0) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 4 then 0x1202 else 0x11e0)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000011de) (jcc_rel8_effect_step 0x1000011de 4 0x22) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000011de) (jcc_rel8_effect_exact 0x1000011de 4 0x22) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x1202 else pcAt 0x11e0) = _
                          cases cond s 4 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

theorem fitText {off : Nat} (stack : Stack sp) (h : Binary.Site strCode s 0x11ab) (live : Loaded s.external)
    (ptr : gpr s 7 = descriptor sp) (len : memLoad s.external (descriptor sp + 8) 64 = word off)
    (size : memLoad s.external (descriptor sp + 16) 64 = 64)
    (small : off < 63) (fits : off + (gpr s 1).toNat ≤ 63) :
    ∃ t, ToolsTrace.Cursor strCode s t (if gpr s 1 = 0 then 0x1202 else 0x11e0) ∧
      gpr t 0 = word off ∧ gpr t 8 = gpr s 1 ∧
      (gpr t 2).toNat = 63 - off ∧ Keep s t [0,2,8,9,10] := by
  obtain ⟨a,pa,ea⟩ := pc11ab h.tracked (live.read (by rw [ptr]; exact stack.areas.2.1))
  have pa7 : gpr a 7 = descriptor sp := by rw [ea]; exact ptr
  have la : Loaded a.external := pa.mem.symm ▸ live
  obtain ⟨b,pb,eb⟩ := pc11af pa (la.read (by rw [pa7]; exact stack.areas.2.2.1))
  have zero : gpr a 0 = word off := by rw [ea,ptr]; exact len
  have cap : gpr b 8 = 64 := by rw [eb,pa.mem,pa7]; exact size
  obtain ⟨c,pc,ec⟩ := pc11b3 pb
  obtain ⟨d,pd,ed⟩ := pc11b7 pc
  obtain ⟨e,pe,ee⟩ := pc11ba pd
  obtain ⟨f,pf,ef⟩ := pc11bd pe
  obtain ⟨g,pg,eg⟩ := pc11c0 pf
  obtain ⟨i,pi,ei,big⟩ := pc11c2 pg
  have g8 : gpr g 8 = 64 := by rw [eg,ef,ee,ed,ec]; exact cap
  have b0 : gpr b 0 = word off := by rw [eb]; exact zero
  have g9 : gpr g 9 = word (off+1) := by
    rw [eg,ef,ee,ed,ec,b0]; exact JobChannel.Controller.successor _
  have g10 : (gpr g 10).toNat = 63 - off := by
    rw [eg,ef,ee,ed,ec]
    change (~~~(gpr b 0) + gpr b 8).toNat = _
    rw [cap,b0,BitVec.toNat_add,BitVec.toNat_not,natWord (by omega),
      show (64 : Word).toNat = 64 by rfl]
    omega
  have enough : cond i 7 = true := by
    rw [big,g8,g9,natWord (by omega),show (64 : Word).toNat = 64 by rfl,
      decide_eq_false (by omega)]
    rfl
  obtain ⟨l,pl,el⟩ := pc11c5 pi enough
  obtain ⟨v,pv,ev⟩ := pc11c9 pl
  obtain ⟨m,pm,em,fit⟩ := pc11cc pv
  have room : (gpr v 2).toNat = 63 - off := by rw [ev,el,ei]; exact g10
  have l1 : gpr l 1 = gpr s 1 := by rw [el,ei,eg,ef,ee,ed,ec,eb,ea]; rfl
  obtain ⟨o,po,eo⟩ := pc11cf pm
  have count : gpr v 1 = gpr s 1 := by rw [ev]; exact l1
  rw [fit,room,count,decide_eq_false (by omega),ite_eq_left (by rfl)] at po
  obtain ⟨q,pq,eq,z⟩ := pc11db po
  obtain ⟨t,pt,et⟩ := pc11de pq
  have n : gpr o 8 = gpr s 1 := by rw [eo,em,ev]; exact l1
  simp only [z,n,beq_iff_eq] at pt
  refine ⟨t,pt,?_,?_,?_,?_⟩
  · rw [et,eq,eo,em,ev,el,ei,eg,ef,ee,ed,ec]; exact b0
  · rw [et,eq]; exact n
  · rw [et,eq,eo,em]; exact room
  · intro j ne
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ne
    rw [et,eq,eo,em,ev,el,ei,eg,ef,ee,ed,ec,eb,ea]
    simp only [setReg,ite_eq_right ne.1,ite_eq_right ne.2.1,ite_eq_right ne.2.2.1,
      ite_eq_right ne.2.2.2.1,ite_eq_right ne.2.2.2.2]

private theorem pc11e1 (h : ToolsTrace.Cursor strCode origin s 0x11e1) :
    ∃ t, ToolsTrace.Cursor strCode origin t 0x11e4 ∧
      gpr t = setReg (gpr s) 5 (gpr s 4) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x11e4
    (mov_r64_r64_effect_step 0x1000011e1 0x48 0xe5 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000011e1 0x48 0xe5 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 5) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 5,.rip]; simp; exact ne) rfl)⟩

private theorem pc11e4 (h : ToolsTrace.Cursor strCode origin s 0x11e4)
    (read : DataReadable s (gpr s 7 + 0) 8) :
    ∃ t, ToolsTrace.Cursor strCode origin t 0x11e7 ∧
      gpr t = setReg (gpr s) 0 (gpr s 0 + memLoad s.external (gpr s 7 + 0) 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x11e7
    (add_r64_m64_effect_step_data 0x1000011e4 0x48 (by decide) 0 (.base 7 .none) (by decide) (by decide) (by decide))
    (add_r64_m64_effect_exact_data 0x1000011e4 0x48 (by decide) 0 (.base 7 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 0) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl)⟩

private theorem pc11e7 (h : ToolsTrace.Cursor strCode origin s 0x11e7) :
    ∃ t, ToolsTrace.Cursor strCode origin t 0x11ea ∧ gpr t = gpr s ∧
      cond t 2 = decide ((gpr s 1).toNat < (gpr s 2).toNat) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x11ea
    (cmp_r64_r64_effect_step 0x1000011e7 0x48 0xd1 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x1000011e7 0x48 0xd1 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl,?_⟩
  have f : JobChannel.CoreTransfer.status t = cmpSpec (gpr s 1) (gpr s 2) := sameFlags e.flags
  rw [JobChannel.CoreTransfer.cond,condHolds_2,f,Refine.cmpSpec_CF]

private theorem pc11ea (h : ToolsTrace.Cursor strCode origin s 0x11ea) :
    ∃ t, ToolsTrace.Cursor strCode origin t 0x11ee ∧
      gpr t = setReg (gpr s) 2 (if cond s 2 then gpr s 1 else gpr s 2) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x11ee
    (X86Proofs.Lift.StepEffect.atFlags fun c => (cmov_r64_r64_effect_step 0x1000011ea 2 0x48 (by decide) 0xd1 (by decide) c))
    (X86Proofs.Lift.StepExact.atFlags fun c => (cmov_r64_r64_effect_exact 0x1000011ea 2 0x48 (by decide) 0xd1 (by decide) c))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 2) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl)⟩

private theorem pc11ee (h : ToolsTrace.Cursor strCode origin s 0x11ee) :
    ∃ t, ToolsTrace.Cursor strCode origin t 0x11f0 ∧
      gpr t = setReg (gpr s) 1 (((dword s 1) ^^^ (dword s 1)).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x11f0
    (xor_r32_r32_effect_step 0x1000011ee 0xc9 (by decide))
    (xor_r32_r32_effect_exact 0x1000011ee 0xc9 (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 1) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl)⟩

theorem readyText {off : Nat} (stack : Stack sp) {dst : Word} (h : Binary.Site strCode s 0x11e1) (live : Loaded s.external)
    (ptr : gpr s 7 = (descriptor sp)) (len : gpr s 0 = word off)
    (base : memLoad s.external (descriptor sp) 64 = dst)
    (fits : (gpr s 1).toNat ≤ (gpr s 2).toNat) :
    ∃ t, ToolsTrace.Cursor strCode s t 0x11f0 ∧ gpr t 0 = bump dst off ∧
      gpr t 1 = 0 ∧ gpr t 2 = gpr s 1 ∧ Keep s t [0,1,2,5] := by
  obtain ⟨a,pa,ea⟩ := pc11e1 h.tracked
  have la : Loaded a.external := pa.mem.symm ▸ live
  have a7 : gpr a 7 = (descriptor sp) := by rw [ea]; exact ptr
  have a0 : gpr a 0 = word off := by rw [ea]; exact len
  obtain ⟨b,pb,eb⟩ := pc11e4 pa (la.read (by rw [a7,show descriptor sp + 0 = descriptor sp from BitVec.add_zero _]; exact stack.areas.1))
  obtain ⟨c,pc,ec,cmp⟩ := pc11e7 pb
  obtain ⟨d,pd,ed⟩ := pc11ea pc
  obtain ⟨t,pt,et⟩ := pc11ee pd
  refine ⟨t,pt,?_,?_,?_,?_⟩
  · rw [et,ed,ec,eb,pa.mem,a0,a7,show descriptor sp + 0 = descriptor sp from BitVec.add_zero _]
    change word off + memLoad s.external (descriptor sp) 64 = _
    rw [base,BitVec.add_comm]; rfl
  · rw [et,BitVec.xor_self]; rfl
  · rw [et,ed,cmp,ec,eb,ea]
    change (if decide ((gpr s 1).toNat < (gpr s 2).toNat) then gpr s 1 else gpr s 2) = _
    split
    · rfl
    · rename_i notlt
      exact BitVec.eq_of_toNat_eq (by simp only [decide_eq_true_eq] at notlt; omega)
  · intro j ne
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ne
    rw [et,ed,ec,eb,ea]
    simp only [setReg,ite_eq_right ne.1,ite_eq_right ne.2.1,ite_eq_right ne.2.2.1,
      ite_eq_right ne.2.2.2]

theorem incrementText (stack : Stack sp) (h : Binary.Site strCode s 0x1202) (mem : Loaded s.external)
    (ptr : gpr s 7 = descriptor sp) :
    ∃ t, ToolsTrace.PutBlock s t 0x1206 (descriptor sp + 8)
      (memLoad s.external (descriptor sp + 8) 64 + gpr s 8) := by
  let am := AddrMode.base 7 (.d8 8)
  have area : Area (gpr s 7 + 8) 8 := by rw [ptr]; exact stack.areas.2.1
  have pre : DataRmwPre (pcAt 0x1202) (fun s => am.addr s (pcAt 0x1202 + 4)) 8 s :=
    ⟨h.rip,mem.write area,mem.area _ _ area⟩
  have code := h.part (0x4c :: 0x01 :: am.modrm 0 :: am.tail) rfl (by unfold am; decide +kernel)
  obtain ⟨t,step,ready,e⟩ :=
    add_m64_r64_effect_step_data 0x100001202 0x4c (by decide) 0 am
      (by decide) (by decide) (by decide) s h.ready code pre
  have m := add_m64_r64_effect_exact_data 0x100001202 0x4c (by decide) 0 am
    (by decide) (by decide) (by decide) s h.ready code pre t step
  have ip : t.RIP = pcAt 0x1206 := e.rip
  have path := ToolsTrace.record h
    (add_m64_r64_effect_step_data 0x100001202 0x4c (by decide) 0 am
      (by decide) (by decide) (by decide))
    (add_m64_r64_effect_exact_data 0x100001202 0x4c (by decide) 0 am
      (by decide) (by decide) (by decide)) pre rfl (by unfold am; decide +kernel)
    step (by unfold ToolsTrace.EncodingAt am; kernel_rfl)
    (ToolsTrace.writeAccess (mem.write area))
    (by rw [ip]; unfold ToolsTrace.Enough; kernel_rfl)
  dsimp only [am] at m e
  have regs : gpr t = gpr s := funext fun j => e.agrees.agree (.reg j)
    (by change _ ∉ [Component.mem _ _,.flags,.rip]; simp) rfl
  simp only [applyWrites,addMREffect,List.foldl_cons,List.foldl_nil,Write.apply] at m
  have addrEq : (AddrMode.base 7 (.d8 8)).addr s (0x100001202 +
      BitVec.ofNat 64 (3 + (AddrMode.base 7 (.d8 8)).tail.length)) = gpr s 7 + 8 := rfl
  rw [addrEq] at m
  change t.external = memStore s.external (gpr s 7 + 8)
    (memLoad s.external (gpr s 7 + 8) 64 + gpr s 8) at m
  rw [ptr] at m
  exact ⟨t,⟨step,ready,ip,regs,m,mem.write stack.areas.2.1⟩,path⟩

end Harness.Proofs.ProcessWorkRun.Diagnostic
