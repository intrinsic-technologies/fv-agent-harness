import Harness.Proofs.ToolsInstall

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

namespace Harness.Proofs.ProcessWorkRun.Wire
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ToolsElf

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t origin : X86.State σ}

private theorem stalled [DataModel σ] (h : ToolsTrace.Cursor fullCode origin s 0x10d0)
    (zero : gpr s 0 = 0) :
    ∃ t, ToolsTrace.Cursor fullCode origin t 0x10f2 ∧
      gpr t 1 = 1 ∧ gpr t 4 = gpr s 4 := by
  obtain ⟨a,pa,ea⟩ := ToolsTrace.exec h 0x10d5
    (mov_r32_imm32_effect_step 0x1000010d0 0xb9 (by decide) 1)
    (mov_r32_imm32_effect_exact 0x1000010d0 0xb9 (by decide) 1) h.rip rfl rfl rfl rfl
  have ax : gpr a 0 = 0 :=
    (show gpr a 0 = gpr s 0 from ea.agrees.agree (.reg 0)
      (by change _ ∉ [Component.reg 1,.rip]; decide) rfl).trans zero
  have one : gpr a 1 = 1 := ea.writes
  have sp : gpr a 4 = gpr s 4 :=
    ea.agrees.agree (.reg 4) (by change _ ∉ [Component.reg 1,.rip]; decide) rfl
  obtain ⟨b,pb,eb⟩ := ToolsTrace.exec pa 0x10d8
    (test_r64_r64_effect_step 0x1000010d5 0x48 0xc0 (by decide) (by decide))
    (test_r64_r64_effect_exact 0x1000010d5 0x48 0xc0 (by decide) (by decide))
    pa.rip rfl rfl rfl rfl
  have sf : (JobChannel.CoreTransfer.status b).SF = (gpr a 0 &&& gpr a 0).msb := eb.flags.2.2.2.2.1
  have zf : (JobChannel.CoreTransfer.status b).ZF = ((gpr a 0 &&& gpr a 0) == 0) := eb.flags.2.2.2.1
  have neg : cond b 8 = false := by rw [JobChannel.CoreTransfer.cond,condHolds_8,sf,ax] <;> rfl
  have gb : gpr b = gpr a :=
    funext fun r => eb.agrees.agree (.reg r) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  obtain ⟨c,pc,ec⟩ := ToolsTrace.exec pb 0x10da
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000010d8)
      (jcc_rel8_effect_step 0x1000010d8 8 0xe)
      (fun _ ip => ⟨ip,fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000010d8)
      (jcc_rel8_effect_exact 0x1000010d8 8 0xe)
      (fun _ ip => ⟨ip,fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    pb.rip rfl rfl rfl (by change (if cond b 8 then pcAt 0x10e8 else pcAt 0x10da) = _; rw [neg] <;> rfl)
  have gc : gpr c = gpr b :=
    funext fun r => ec.agrees.agree (.reg r) (by change _ ∉ [Component.rip]; simp) rfl
  have flags : JobChannel.CoreTransfer.status c = JobChannel.CoreTransfer.status b :=
    ec.agrees.agree .flags (by change _ ∉ [Component.rip]; decide) rfl
  have eq : cond c 4 = true := by rw [JobChannel.CoreTransfer.cond,condHolds_4,flags,zf,ax] <;> rfl
  obtain ⟨d,pd,ed⟩ := ToolsTrace.exec pc 0x10f2
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000010da)
      (jcc_rel8_effect_step 0x1000010da 4 0x16)
      (fun _ ip => ⟨ip,fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000010da)
      (jcc_rel8_effect_exact 0x1000010da 4 0x16)
      (fun _ ip => ⟨ip,fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    pc.rip rfl rfl rfl (by change (if cond c 4 then pcAt 0x10f2 else pcAt 0x10dc) = _; rw [eq] <;> rfl)
  have gd : gpr d = gpr c :=
    funext fun r => ed.agrees.agree (.reg r) (by change _ ∉ [Component.rip]; simp) rfl
  refine ⟨d,pd,?_⟩
  rw [gd,gc,gb]
  exact ⟨one,sp⟩

private theorem stalledExit [DataModel σ] (h : ToolsTrace.Cursor fullCode origin s 0x10f2)
    (one : gpr s 1 = 1) :
    ∃ t, ToolsTrace.Cursor fullCode origin t 0x1115 ∧ gpr t 4 = gpr s 4 := by
  obtain ⟨a,pa,ea⟩ := ToolsTrace.exec h 0x10f9
    (mov_r64_imm32_effect_step 0x1000010f2 0x49 0xc7 (by decide) (by decide) (by decide) 0xfffffffb)
    (mov_r64_imm32_effect_exact 0x1000010f2 0x49 0xc7 (by decide) (by decide) (by decide) 0xfffffffb)
    h.rip rfl rfl rfl rfl
  have sp : gpr a 4 = gpr s 4 :=
    ea.agrees.agree (.reg 4) (by change _ ∉ [Component.reg 15,.rip]; decide) rfl
  have byte : octet a 1 = 1 := by
    have reg : gpr a 1 = gpr s 1 :=
      ea.agrees.agree (.reg 1) (by change _ ∉ [Component.reg 15,.rip]; decide) rfl
    change (gpr a 1).setWidth 8 = _
    rw [reg,one]
    rfl
  obtain ⟨b,pb,eb⟩ := ToolsTrace.exec pa 0x10fc
    (test_r8_imm8_low_effect_step 0x1000010f9 0xc1 1 (by decide) (by decide) (by decide))
    (test_r8_imm8_low_effect_exact 0x1000010f9 0xc1 1 (by decide) (by decide) (by decide))
    pa.rip rfl rfl rfl rfl
  have zf : (JobChannel.CoreTransfer.status b).ZF = ((octet a 1 &&& 1) == 0) := eb.flags.2.2.2.1
  have ne : cond b 5 = true := by rw [JobChannel.CoreTransfer.cond,condHolds_5,zf,byte] <;> rfl
  have sb : gpr b 4 = gpr a 4 :=
    eb.agrees.agree (.reg 4) (by change _ ∉ [Component.flags,.rip]; decide) rfl
  obtain ⟨c,pc,ec⟩ := ToolsTrace.exec pb 0x1112
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000010fc)
      (jcc_rel8_effect_step 0x1000010fc 5 0x14)
      (fun _ ip => ⟨ip,fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000010fc)
      (jcc_rel8_effect_exact 0x1000010fc 5 0x14)
      (fun _ ip => ⟨ip,fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    pb.rip rfl rfl rfl (by change (if cond b 5 then pcAt 0x1112 else pcAt 0x10fe) = _; rw [ne] <;> rfl)
  have sc : gpr c 4 = gpr b 4 := ec.agrees.agree (.reg 4) (by change _ ∉ [Component.rip]; decide) rfl
  obtain ⟨d,pd,ed⟩ := ToolsTrace.exec pc 0x1115
    (mov_r64_r64_effect_step 0x100001112 0x4d 0xf8 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001112 0x4d 0xf8 (by decide) (by decide))
    pc.rip rfl rfl rfl rfl
  have sd : gpr d 4 = gpr c 4 :=
    ed.agrees.agree (.reg 4) (by change _ ∉ [Component.reg 8,.rip]; decide) rfl
  exact ⟨d,pd,sd.trans (sc.trans (sb.trans sp))⟩

theorem writeZero [DataModel σ] (h : Binary.Site fullCode s 0x1074)
    (zero : gpr s 0 = 0) :
    ∃ t, ToolsTrace.Cursor fullCode s t 0x1115 ∧ gpr t 4 = gpr s 4 := by
  obtain ⟨a,pa,ga⟩ := ToolsEffects.writeWouldBlock_traced h
  rw [zero] at pa
  change ToolsTrace.Cursor fullCode s a 0x10d0 at pa
  obtain ⟨b,pb,one,sp⟩ := stalled pa (by rw [ga,zero])
  obtain ⟨c,pc,keep⟩ := stalledExit pb one
  exact ⟨c,pc,keep.trans (sp.trans (congrFun ga 4))⟩

end Harness.Proofs.ProcessWorkRun.Wire
