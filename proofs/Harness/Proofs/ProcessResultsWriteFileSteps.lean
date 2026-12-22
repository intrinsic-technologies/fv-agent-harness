import Harness.Proofs.ProcessResultsWriteFileGuard

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

namespace JobChannel.HTTPS.Agent.ProcessResults.WriteFile
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared

variable {s t origin : CPU}

private theorem pc195f (h : ToolsTrace.Cursor replyCode origin s 0x195f) :
    ∃ t, ToolsTrace.Cursor replyCode origin t 0x1966 ∧ gpr t = setReg (gpr s) 3 0x10000c000 := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1966
    (lea_r64_effect_step 0x10000195f 0x48 (by decide) 3 (.rip 0xa69a) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x10000195f 0x48 (by decide) 3 (.rip 0xa69a) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 3) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 3,.rip]; simp; exact ne) rfl)⟩

private theorem pc1966 (h : ToolsTrace.Cursor replyCode origin s 0x1966) :
    ∃ t, ToolsTrace.Cursor replyCode origin t 0x196d ∧ gpr t = setReg (gpr s) 6 0x100003115 := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x196d
    (lea_r64_effect_step 0x100001966 0x48 (by decide) 6 (.rip 0x17a8) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001966 0x48 (by decide) 6 (.rip 0x17a8) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 6) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl)⟩

private theorem pc196d (h : ToolsTrace.Cursor replyCode origin s 0x196d) :
    ∃ t, ToolsTrace.Cursor replyCode origin t 0x1970 ∧ gpr t = setReg (gpr s) 7 (gpr s 3) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1970
    (mov_r64_r64_effect_step 0x10000196d 0x48 0xdf (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x10000196d 0x48 0xdf (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 7) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl)⟩

private theorem pc1975 (h : ToolsTrace.Cursor replyCode origin s 0x1975) :
    ∃ t, ToolsTrace.Cursor replyCode origin t 0x1978 ∧ gpr t = setReg (gpr s) 7 (gpr s 3) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1978
    (mov_r64_r64_effect_step 0x100001975 0x48 0xdf (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001975 0x48 0xdf (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 7) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl)⟩

private theorem pc1978 (h : ToolsTrace.Cursor replyCode origin s 0x1978) :
    ∃ t, ToolsTrace.Cursor replyCode origin t 0x197b ∧ gpr t = setReg (gpr s) 6 (gpr s 14) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x197b
    (mov_r64_r64_effect_step 0x100001978 0x4c 0xf6 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001978 0x4c 0xf6 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 6) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl)⟩

private theorem pc1980 (h : ToolsTrace.Cursor replyCode origin s 0x1980) :
    ∃ t, ToolsTrace.Cursor replyCode origin t 0x1987 ∧ gpr t = setReg (gpr s) 6 0x1000031aa := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1987
    (lea_r64_effect_step 0x100001980 0x48 (by decide) 6 (.rip 0x1823) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001980 0x48 (by decide) 6 (.rip 0x1823) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 6) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl)⟩

private theorem pc1987 (h : ToolsTrace.Cursor replyCode origin s 0x1987) :
    ∃ t, ToolsTrace.Cursor replyCode origin t 0x198a ∧ gpr t = setReg (gpr s) 7 (gpr s 3) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x198a
    (mov_r64_r64_effect_step 0x100001987 0x48 0xdf (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001987 0x48 0xdf (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 7) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl)⟩

private theorem pc198f (h : ToolsTrace.Cursor replyCode origin s 0x198f) :
    ∃ t, ToolsTrace.Cursor replyCode origin t 0x1996 ∧ gpr t = setReg (gpr s) 6 0x10002c0d0 := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1996
    (lea_r64_effect_step 0x10000198f 0x48 (by decide) 6 (.rip 0x2a73a) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x10000198f 0x48 (by decide) 6 (.rip 0x2a73a) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 6) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl)⟩

private theorem pc1996 (h : ToolsTrace.Cursor replyCode origin s 0x1996) :
    ∃ t, ToolsTrace.Cursor replyCode origin t 0x1c22 ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1c22
    (jmp_rel32_effect_step_data 0x100001996 0x287 (Nat.lt_of_lt_of_le (by decide) wide))
    (jmp_rel32_effect_exact_data 0x100001996 0x287 (Nat.lt_of_lt_of_le (by decide) wide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

theorem wroteArgs (site : Binary.Site replyCode s 0x195f) :
    ∃ t, ToolsTrace.Cursor replyCode s t 0x1970 ∧ gpr t 3 = 0x10000c000 ∧
      gpr t 7 = 0x10000c000 ∧ gpr t 6 = 0x100003115 ∧
      gpr t 14 = gpr s 14 ∧ stackPtr t = stackPtr s := by
  obtain ⟨b,pb,eb⟩ := pc195f site.tracked
  obtain ⟨c,pc,ec⟩ := pc1966 pb
  obtain ⟨t,pt,et⟩ := pc196d pc
  refine ⟨t,pt,?_⟩
  change _ ∧ _ ∧ _ ∧ _ ∧ gpr t 4 = gpr s 4
  rw [et,ec,eb]
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem wroteCall (site : Binary.Site replyCode s 0x1970)
    (room : DataWritable s (pushAddr s) 8) :
    ∃ t, ToolsTrace.Pushed s t 0x1190 (pcAt 0x1975) :=
  ToolsTrace.direct site room 0x1190 0x1975 0xfffff81b rfl rfl rfl rfl (by decide)

theorem decimalArgs (site : Binary.Site replyCode s 0x1975) :
    ∃ t, ToolsTrace.Cursor replyCode s t 0x197b ∧ gpr t 3 = gpr s 3 ∧
      gpr t 7 = gpr s 3 ∧ gpr t 6 = gpr s 14 ∧ stackPtr t = stackPtr s := by
  obtain ⟨b,pb,eb⟩ := pc1975 site.tracked
  obtain ⟨t,pt,et⟩ := pc1978 pb
  refine ⟨t,pt,?_⟩
  change _ ∧ _ ∧ _ ∧ gpr t 4 = gpr s 4
  rw [et,eb]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem decimalCall (site : Binary.Site replyCode s 0x197b)
    (room : DataWritable s (pushAddr s) 8) :
    ∃ t, ToolsTrace.Pushed s t 0x1330 (pcAt 0x1980) :=
  ToolsTrace.direct site room 0x1330 0x1980 0xfffff9b0 rfl rfl rfl rfl (by decide)

theorem bytesToArgs (site : Binary.Site replyCode s 0x1980) :
    ∃ t, ToolsTrace.Cursor replyCode s t 0x198a ∧ gpr t 3 = gpr s 3 ∧
      gpr t 7 = gpr s 3 ∧ gpr t 6 = 0x1000031aa ∧ stackPtr t = stackPtr s := by
  obtain ⟨b,pb,eb⟩ := pc1980 site.tracked
  obtain ⟨t,pt,et⟩ := pc1987 pb
  refine ⟨t,pt,?_⟩
  change _ ∧ _ ∧ _ ∧ gpr t 4 = gpr s 4
  rw [et,eb]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem bytesToCall (site : Binary.Site replyCode s 0x198a)
    (room : DataWritable s (pushAddr s) 8) :
    ∃ t, ToolsTrace.Pushed s t 0x1190 (pcAt 0x198f) :=
  ToolsTrace.direct site room 0x1190 0x198f 0xfffff801 rfl rfl rfl rfl (by decide)

theorem pathArgs (site : Binary.Site replyCode s 0x198f) :
    ∃ t, ToolsTrace.Cursor replyCode s t 0x1c22 ∧ gpr t 3 = gpr s 3 ∧
      gpr t 6 = 0x10002c0d0 ∧ stackPtr t = stackPtr s := by
  obtain ⟨b,pb,eb⟩ := pc198f site.tracked
  obtain ⟨t,pt,et⟩ := pc1996 pb
  refine ⟨t,pt,?_⟩
  change _ ∧ _ ∧ gpr t 4 = gpr s 4
  rw [et,eb]
  exact ⟨rfl,rfl,rfl⟩

end JobChannel.HTTPS.Agent.ProcessResults.WriteFile
