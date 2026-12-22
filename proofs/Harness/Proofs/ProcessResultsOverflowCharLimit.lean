import X86Proofs.Instructions.Not.Generated.R.Triple
import Harness.Proofs.ProcessResultsOverflowCommon

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

namespace JobChannel.HTTPS.Agent.ProcessResults.Overflow
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared
open ToolsElf (charPutCode charPutFound)
open Controller (word natWord)
variable {s a t u origin : CPU} {bs xs : Bytes} {off : Nat}

private theorem pc1210 (h : ToolsTrace.Cursor charPutCode origin s 0x1210)
    (read : DataReadable s (gpr s 7 + 8) 8) :
    ∃ t, ToolsTrace.Cursor charPutCode origin t 0x1214 ∧
      gpr t = setReg (gpr s) 0 (memLoad s.external (gpr s 7 + 8) 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1214
    (mov_r64_m64_effect_step_data 0x100001210 0x48 (by decide) 0 (.base 7 (.d8 8)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x100001210 0x48 (by decide) 0 (.base 7 (.d8 8)) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 0) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)⟩

private theorem pc1214 (h : ToolsTrace.Cursor charPutCode origin s 0x1214)
    (read : DataReadable s (gpr s 7 + 16) 8) :
    ∃ t, ToolsTrace.Cursor charPutCode origin t 0x1218 ∧
      gpr t = setReg (gpr s) 1 (memLoad s.external (gpr s 7 + 16) 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1218
    (mov_r64_m64_effect_step_data 0x100001214 0x48 (by decide) 1 (.base 7 (.d8 16)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x100001214 0x48 (by decide) 1 (.base 7 (.d8 16)) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 1) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl)⟩

private theorem pc1218 (h : ToolsTrace.Cursor charPutCode origin s 0x1218) :
    ∃ t, ToolsTrace.Cursor charPutCode origin t 0x121c ∧
      gpr t = setReg (gpr s) 8 (gpr s 0 + 1) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x121c
    (lea_r64_effect_step 0x100001218 0x4c (by decide) 0 (.base 0 (.d8 1)) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001218 0x4c (by decide) 0 (.base 0 (.d8 1)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 8) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.rip]; simp; exact ne) rfl)⟩

private theorem pc121c (h : ToolsTrace.Cursor charPutCode origin s 0x121c) :
    ∃ t, ToolsTrace.Cursor charPutCode origin t 0x121f ∧
      gpr t = setReg (gpr s) 9 (gpr s 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x121f
    (mov_r64_r64_effect_step 0x10000121c 0x49 0xc1 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x10000121c 0x49 0xc1 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 9) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 9,.rip]; simp; exact ne) rfl)⟩

private theorem pc121f (h : ToolsTrace.Cursor charPutCode origin s 0x121f) :
    ∃ t, ToolsTrace.Cursor charPutCode origin t 0x1222 ∧
      gpr t = setReg (gpr s) 9 (~~~(gpr s 9)) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1222
    (not_r64_effect_step 0x10000121f 0x49 0xd1 (by decide) (by decide) (by decide))
    (not_r64_effect_exact 0x10000121f 0x49 0xd1 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 9) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 9,.rip]; simp; exact ne) rfl)⟩

private theorem pc1222 (h : ToolsTrace.Cursor charPutCode origin s 0x1222) :
    ∃ t, ToolsTrace.Cursor charPutCode origin t 0x1225 ∧
      gpr t = setReg (gpr s) 9 (gpr s 9 + gpr s 1) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1225
    (add_r64_r64_effect_step 0x100001222 0x49 0xc9 (by decide) (by decide))
    (add_r64_r64_effect_exact 0x100001222 0x49 0xc9 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 9) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 9,.flags,.rip]; simp; exact ne) rfl)⟩

private theorem pc1225 (h : ToolsTrace.Cursor charPutCode origin s 0x1225) :
    ∃ t, ToolsTrace.Cursor charPutCode origin t 0x1227 ∧
      gpr t = setReg (gpr s) 2 (((dword s 2) ^^^ (dword s 2)).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1227
    (xor_r32_r32_effect_step 0x100001225 0xd2 (by decide))
    (xor_r32_r32_effect_exact 0x100001225 0xd2 (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 2) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl)⟩

private theorem pc1227 (h : ToolsTrace.Cursor charPutCode origin s 0x1227) :
    ∃ t, ToolsTrace.Cursor charPutCode origin t 0x122a ∧
      gpr t = gpr s ∧ cond t 7 = !decide ((gpr s 1).toNat ≤ (gpr s 8).toNat) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x122a
    (cmp_r64_r64_effect_step 0x100001227 0x4c 0xc1 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x100001227 0x4c 0xc1 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl,?_⟩
  have f : CoreTransfer.status t = cmpSpec (gpr s 1) (gpr s 8) := sameFlags e.flags
  rw [CoreTransfer.cond,condHolds_7,f,Refine.cmpSpec_CF,cmpSpec_ZF,Refine.toNat_lt_or_beq]

private theorem pc122a (h : ToolsTrace.Cursor charPutCode origin s 0x122a) :
    ∃ t, ToolsTrace.Cursor charPutCode origin t 0x122e ∧
      gpr t = setReg (gpr s) 2 (if cond s 7 then gpr s 9 else gpr s 2) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x122e
    (X86Proofs.Lift.StepEffect.atFlags fun c => (cmov_r64_r64_effect_step 0x10000122a 7 0x49 (by decide) 0xd1 (by decide) c))
    (X86Proofs.Lift.StepExact.atFlags fun c => (cmov_r64_r64_effect_exact 0x10000122a 7 0x49 (by decide) 0xd1 (by decide) c))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 2) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl)⟩

private theorem pc122e (h : ToolsTrace.Cursor charPutCode origin s 0x122e) :
    ∃ t, ToolsTrace.Cursor charPutCode origin t 0x1233 ∧
      gpr t = setReg (gpr s) 1 (1) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1233
    (mov_r32_imm32_effect_step 0x10000122e 0xb9 (by decide) 0x1)
    (mov_r32_imm32_effect_exact 0x10000122e 0xb9 (by decide) 0x1)
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 1) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,Component.rip]; simp; exact ne) rfl)⟩

private theorem pc1233 (h : ToolsTrace.Cursor charPutCode origin s 0x1233) :
    ∃ t, ToolsTrace.Cursor charPutCode origin t 0x1236 ∧
      gpr t = gpr s ∧ cond t 5 = !(gpr s 2 == 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1236
    (test_r64_r64_effect_step 0x100001233 0x48 0xd2 (by decide) (by decide))
    (test_r64_r64_effect_exact 0x100001233 0x48 0xd2 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl,?_⟩
  have z : (CoreTransfer.status t).ZF = ((gpr s 2 &&& gpr s 2) == 0) := e.flags.2.2.2.1
  rw [CoreTransfer.cond,condHolds_5,z,BitVec.and_self]

private theorem pc1236 (h : ToolsTrace.Cursor charPutCode origin s 0x1236) :
    ∃ t, ToolsTrace.Cursor charPutCode origin t (if cond s 5 then 0x1242 else 0x1238) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 5 then 0x1242 else 0x1238)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001236) (jcc_rel8_effect_step 0x100001236 5 0xa) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001236) (jcc_rel8_effect_exact 0x100001236 5 0xa) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x1242 else pcAt 0x1238) = _
                          cases cond s 5 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

theorem charLimit (h : Binary.Site charPutCode s 0x1210) (live : Loaded s.external)
    (ptr : gpr s 7 = 0x10000c000) (len : memLoad s.external 0x10000c008 64 = word off)
    (size : memLoad s.external 0x10000c010 64 = 0x4001) (small : off ≤ 16384) :
    ∃ t, ToolsTrace.Cursor charPutCode s t (if off < 16384 then 0x1242 else 0x1238) ∧
      gpr t 0 = word off ∧ gpr t 1 = 1 ∧ gpr t 2 = word (16384 - off) ∧
      Keep s t [0,1,2,8,9,10] := by
  obtain ⟨a,pa,ea⟩ := pc1210 h.tracked (live.read (by rw [ptr]; unfold Area; decide))
  have pa7 : gpr a 7 = 0x10000c000 := by rw [ea]; exact ptr
  have la : Loaded a.external := pa.mem.symm ▸ live
  obtain ⟨b,pb,eb⟩ := pc1214 pa (la.read (by rw [pa7]; unfold Area; decide))
  have zero : gpr a 0 = word off := by rw [ea,ptr]; exact len
  have cap : gpr b 1 = 0x4001 := by rw [eb,pa.mem,pa7]; exact size
  obtain ⟨c,pc,ec⟩ := pc1218 pb
  obtain ⟨d,pd,ed⟩ := pc121c pc
  obtain ⟨e,pe,ee⟩ := pc121f pd
  obtain ⟨f,pf,ef⟩ := pc1222 pe
  obtain ⟨g,pg,eg⟩ := pc1225 pf
  obtain ⟨i,pi,ei,big⟩ := pc1227 pg
  have g8 : gpr g 1 = 0x4001 := by rw [eg,ef,ee,ed,ec]; exact cap
  have b0 : gpr b 0 = word off := by rw [eb]; exact zero
  have g9 : gpr g 8 = word (off+1) := by
    rw [eg,ef,ee,ed,ec,b0]; exact Controller.successor _
  have g10 : (gpr g 9).toNat = 16384 - off := by
    rw [eg,ef,ee,ed,ec]
    change (~~~(gpr b 0) + gpr b 1).toNat = _
    rw [cap,b0,BitVec.toNat_add,BitVec.toNat_not,natWord (by omega),
      show (0x4001 : Word).toNat = 16385 by rfl]
    omega
  obtain ⟨l,pl,el⟩ := pc122a pi
  have room : (gpr l 2).toNat = 16384 - off := by
    rw [el,ei]
    change (if cond i 7 then gpr g 9 else gpr g 2).toNat = _
    split
    · exact g10
    · rename_i no
      rw [big,g8,g9,natWord (by omega),show (0x4001 : Word).toNat = 16385 by rfl] at no
      have eq : off = 16384 := by
        by_cases lt : off < 16384
        · rw [decide_eq_false (by omega)] at no
          exact False.elim (no rfl)
        · omega
      rw [eq,Nat.sub_self,eg,BitVec.xor_self]
      rfl
  have val : gpr l 2 = word (16384 - off) :=
    BitVec.eq_of_toNat_eq (by rw [room,natWord (by omega)])
  obtain ⟨v,pv,ev⟩ := pc122e pl
  obtain ⟨m,pm,em,ne⟩ := pc1233 pv
  obtain ⟨t,pt,et⟩ := pc1236 pm
  have v2 : gpr v 2 = gpr l 2 := by rw [ev]; rfl
  have yes : cond m 5 = true ↔ off < 16384 := by
    rw [ne,v2]
    have nz : (!(gpr l 2 == 0)) = true ↔ gpr l 2 ≠ 0 := by simp
    rw [nz]
    constructor
    · intro nz
      apply Classical.byContradiction
      intro no
      exact nz (val.trans (by rw [show 16384 - off = 0 by omega]; rfl))
    · intro lt e
      rw [e] at room
      change 0 = _ at room
      omega
  simp only [yes] at pt
  refine ⟨t,pt,?_,?_,?_,?_⟩
  · rw [et,em,ev,el,ei,eg,ef,ee,ed,ec]; exact b0
  · rw [et,em,ev]; rfl
  · rw [et,em,v2]; exact val
  · intro j ne
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ne
    rw [et,em,ev,el,ei,eg,ef,ee,ed,ec,eb,ea]
    simp only [setReg,ite_eq_right ne.1,ite_eq_right ne.2.1,ite_eq_right ne.2.2.1,
      ite_eq_right ne.2.2.2.1,ite_eq_right ne.2.2.2.2.1]

end JobChannel.HTTPS.Agent.ProcessResults.Overflow
