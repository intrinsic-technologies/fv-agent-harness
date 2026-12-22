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
open ToolsElf (strCode strFound)
open Controller (word word32 natWord natWord32 octet_wide)
variable {s t u origin : CPU} {addr : Word} {bs xs : Bytes} {pc : Nat}

variable {src dst : Word} {n : Nat}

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
  have f : CoreTransfer.status t = cmpSpec (gpr s 8) (gpr s 9) := sameFlags e.flags
  rw [CoreTransfer.cond,condHolds_7,f,Refine.cmpSpec_CF,cmpSpec_ZF,Refine.toNat_lt_or_beq]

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
  have f : CoreTransfer.status t = cmpSpec (gpr s 2) (gpr s 1) := sameFlags e.flags
  rw [CoreTransfer.cond,condHolds_3,f,Refine.cmpSpec_CF]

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
  have z : (CoreTransfer.status t).ZF = ((gpr s 8 &&& gpr s 8) == 0) := e.flags.2.2.2.1
  rw [CoreTransfer.cond,condHolds_4,z,BitVec.and_self]

private theorem pc11de (h : ToolsTrace.Cursor strCode origin s 0x11de) :
    ∃ t, ToolsTrace.Cursor strCode origin t (if cond s 4 then 0x1202 else 0x11e0) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 4 then 0x1202 else 0x11e0)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000011de) (jcc_rel8_effect_step 0x1000011de 4 0x22) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000011de) (jcc_rel8_effect_exact 0x1000011de 4 0x22) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x1202 else pcAt 0x11e0) = _
                          cases cond s 4 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

theorem stringCapacity {off : Nat} (h : Binary.Site strCode s 0x11ab) (live : Loaded s.external)
    (ptr : gpr s 7 = 0x10000c000) (len : memLoad s.external 0x10000c008 64 = word off)
    (size : memLoad s.external 0x10000c010 64 = 0x4001)
    (small : off < 16384) (fits : off + (gpr s 1).toNat ≤ 16384) :
    ∃ t, ToolsTrace.Cursor strCode s t (if gpr s 1 = 0 then 0x1202 else 0x11e0) ∧
      gpr t 0 = word off ∧ gpr t 8 = gpr s 1 ∧
      (gpr t 2).toNat = 16384 - off ∧ Keep s t [0,2,8,9,10] := by
  obtain ⟨a,pa,ea⟩ := pc11ab h.tracked (live.read (by rw [ptr]; unfold Area; decide))
  have pa7 : gpr a 7 = 0x10000c000 := by rw [ea]; exact ptr
  have la : Loaded a.external := pa.mem.symm ▸ live
  obtain ⟨b,pb,eb⟩ := pc11af pa (la.read (by rw [pa7]; unfold Area; decide))
  have zero : gpr a 0 = word off := by rw [ea,ptr]; exact len
  have cap : gpr b 8 = 0x4001 := by rw [eb,pa.mem,pa7]; exact size
  obtain ⟨c,pc,ec⟩ := pc11b3 pb
  obtain ⟨d,pd,ed⟩ := pc11b7 pc
  obtain ⟨e,pe,ee⟩ := pc11ba pd
  obtain ⟨f,pf,ef⟩ := pc11bd pe
  obtain ⟨g,pg,eg⟩ := pc11c0 pf
  obtain ⟨i,pi,ei,big⟩ := pc11c2 pg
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
  obtain ⟨l,pl,el⟩ := pc11c5 pi enough
  obtain ⟨v,pv,ev⟩ := pc11c9 pl
  obtain ⟨m,pm,em,fit⟩ := pc11cc pv
  have room : (gpr v 2).toNat = 16384 - off := by rw [ev,el,ei]; exact g10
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

end JobChannel.HTTPS.Agent.ProcessResults
