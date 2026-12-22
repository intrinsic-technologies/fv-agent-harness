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
  have f : CoreTransfer.status t = cmpSpec (gpr s 1) (gpr s 2) := sameFlags e.flags
  rw [CoreTransfer.cond,condHolds_2,f,Refine.cmpSpec_CF]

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

theorem readyString {off : Nat} {dst : Word} (h : Binary.Site strCode s 0x11e1) (live : Loaded s.external)
    (ptr : gpr s 7 = 0x10000c000) (len : gpr s 0 = word off)
    (base : memLoad s.external 0x10000c000 64 = dst)
    (fits : (gpr s 1).toNat ≤ (gpr s 2).toNat) :
    ∃ t, ToolsTrace.Cursor strCode s t 0x11f0 ∧ gpr t 0 = bump dst off ∧
      gpr t 1 = 0 ∧ gpr t 2 = gpr s 1 ∧ Keep s t [0,1,2,5] := by
  obtain ⟨a,pa,ea⟩ := pc11e1 h.tracked
  have la : Loaded a.external := pa.mem.symm ▸ live
  have a7 : gpr a 7 = 0x10000c000 := by rw [ea]; exact ptr
  have a0 : gpr a 0 = word off := by rw [ea]; exact len
  obtain ⟨b,pb,eb⟩ := pc11e4 pa (la.read (by rw [a7]; unfold Area; decide))
  obtain ⟨c,pc,ec,cmp⟩ := pc11e7 pb
  obtain ⟨d,pd,ed⟩ := pc11ea pc
  obtain ⟨t,pt,et⟩ := pc11ee pd
  refine ⟨t,pt,?_,?_,?_,?_⟩
  · rw [et,ed,ec,eb,pa.mem,a0,a7]
    change word off + memLoad s.external 0x10000c000 64 = _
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

end JobChannel.HTTPS.Agent.ProcessResults
