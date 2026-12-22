import Harness.Proofs.ProcessToolsBuffers
import Harness.Proofs.ProcessToolsTrace

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

namespace JobChannel.HTTPS.Agent.ProcessResults
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared
variable {s t u origin : CPU}
open ToolsEffects (body1e7f body1e7fFound body2000 body2000Found)

private theorem pc1eea (h : ToolsTrace.Cursor body1e7f origin s 0x1eea) :
    ∃ t, ToolsTrace.Cursor body1e7f origin t 0x1ef0 ∧
      gpr t = setReg (gpr s) 15 (1) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1ef0
    (mov_r32_imm32_rex_effect_step 0x100001eea 0x41 0xbf (by decide) (by decide) 0x1)
    (mov_r32_imm32_rex_effect_exact 0x100001eea 0x41 0xbf (by decide) (by decide) 0x1)
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 15) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.rip]; simp; exact ne) rfl)⟩

private theorem pc1ef0 (h : ToolsTrace.Cursor body1e7f origin s 0x1ef0) :
    ∃ t, ToolsTrace.Cursor body1e7f origin t 0x1ef3 ∧
      gpr t = gpr s ∧ cond t 5 = !(gpr s 8 == 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1ef3
    (test_r64_r64_effect_step 0x100001ef0 0x4d 0xc0 (by decide) (by decide))
    (test_r64_r64_effect_exact 0x100001ef0 0x4d 0xc0 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl,?_⟩
  have z : (CoreTransfer.status t).ZF = ((gpr s 8 &&& gpr s 8) == 0) := e.flags.2.2.2.1
  rw [CoreTransfer.cond,condHolds_5,z,BitVec.and_self]

private theorem pc1ef3 (h : ToolsTrace.Cursor body1e7f origin s 0x1ef3) :
    ∃ t, ToolsTrace.Cursor body1e7f origin t (if cond s 5 then 0x2085 else 0x1ef9) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 5 then 0x2085 else 0x1ef9)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001ef3) (jcc_rel32_effect_step 0x100001ef3 5 0x18c) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001ef3) (jcc_rel32_effect_exact 0x100001ef3 5 0x18c) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x2085 else pcAt 0x1ef9) = _
                          cases cond s 5 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

private theorem pc2085 (h : ToolsTrace.Cursor body2000 origin s 0x2085) :
    ∃ t, ToolsTrace.Cursor body2000 origin t 0x2088 ∧
      gpr t = setReg (gpr s) 0 ((dword s 15).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x2088
    (mov_r32_r32_rex_effect_step 0x100002085 0x44 0xf8 (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x100002085 0x44 0xf8 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 0) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)⟩

private theorem pc2088 (h : ToolsTrace.Cursor body2000 origin s 0x2088) :
    ∃ t, ToolsTrace.Cursor body2000 origin t 0x208f ∧
      gpr t = setReg (gpr s) 4 (gpr s 4 + 0x98) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x208f
    (add_r64_imm32_effect_step 0x100002088 0x48 0xc4 0x98 (by decide) (by decide) (by decide))
    (add_r64_imm32_effect_exact 0x100002088 0x48 0xc4 0x98 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 4) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 4,.flags,.rip]; simp; exact ne) rfl)⟩

theorem closeBranch (site : Binary.Site body1e7f s 0x1eea) :
    ∃ t, ToolsTrace.Cursor body1e7f s t (if gpr s 8 = 0 then 0x1ef9 else 0x2085) ∧
      gpr t = setReg (gpr s) 15 1 := by
  obtain ⟨a,pa,ea⟩ := pc1eea site.tracked
  obtain ⟨b,pb,eb,test⟩ := pc1ef0 pa
  obtain ⟨t,pt,et⟩ := pc1ef3 pb
  have eq : gpr a 8 = gpr s 8 := by rw [ea]; rfl
  rw [test,eq] at pt
  exact ⟨t,by simpa [ite_not] using pt,by rw [et,eb,ea]⟩

theorem emptyArg (h : Binary.Site body1e7f s 0x1ef9) :
    ∃ t, ToolsTrace.Cursor body1e7f s t 0x1f07 ∧
      gpr t = setReg (setReg (gpr s) 7 0x10000c000) 6 0x100003300 := by
  obtain ⟨a,pa,ea⟩ := ToolsTrace.exec h.tracked 0x1f00
    (lea_r64_effect_step 0x100001ef9 0x48 (by decide) 7 (.rip 0xa100) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001ef9 0x48 (by decide) 7 (.rip 0xa100) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  have ra : gpr a = setReg (gpr s) 7 0x10000c000 := written (t := a) (s := s) (d := 7)
    ea.writes (fun j ne => ea.agrees.agree (.reg j)
      (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl)
  obtain ⟨t,pt,et⟩ := ToolsTrace.exec pa 0x1f07
    (lea_r64_effect_step 0x100001f00 0x48 (by decide) 6 (.rip 0x13f9) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001f00 0x48 (by decide) 6 (.rip 0x13f9) (by decide) (by decide) (by decide))
    pa.rip rfl rfl rfl rfl
  have rt : gpr t = setReg (gpr a) 6 0x100003300 := written (t := t) (s := a) (d := 6)
    et.writes (fun j ne => et.agrees.agree (.reg j)
      (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl)
  exact ⟨t,pt,by rw [rt,ra]⟩

theorem emptyCall (h : Binary.Site body1e7f s 0x1f07) (room : DataWritable s (pushAddr s) 8) :
    ∃ t, ToolsTrace.Pushed s t 0x1190 (pcAt 0x1f0c) :=
  ToolsTrace.direct h room 0x1190 0x1f0c 0xfffff284 rfl rfl rfl rfl (by decide)

theorem emptyDone (h : Binary.Site body1e7f s 0x1f0c) :
    ∃ t, ToolsTrace.Cursor body1e7f s t 0x2085 ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h.tracked 0x2085
    (jmp_rel32_effect_step_data 0x100001f0c 0x174 (Nat.lt_of_lt_of_le (by decide) wide))
    (jmp_rel32_effect_exact_data 0x100001f0c 0x174 (Nat.lt_of_lt_of_le (by decide) wide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

theorem invokeStatus (h : Binary.Site body2000 s 0x2085) :
    ∃ t, ToolsTrace.Cursor body2000 s t 0x208f ∧
      gpr t 0 = (dword s 15).setWidth 64 ∧ stackPtr t = stackPtr s + 0x98 := by
  obtain ⟨a,pa,ea⟩ := pc2085 h.tracked
  obtain ⟨t,pt,et⟩ := pc2088 pa
  refine ⟨t,pt,?_⟩
  change _ ∧ gpr t 4 = gpr s 4 + 0x98
  rw [et,ea]
  exact ⟨rfl,rfl⟩

end JobChannel.HTTPS.Agent.ProcessResults
