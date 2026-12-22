import Harness.Proofs.ToolsSharedExecution
import Harness.Proofs.ProcessToolsTrace

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

namespace JobChannel.HTTPS.Agent.ProcessWorkWrite.Full
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared
open ToolsElf (fullCode fullFound)
variable {s t origin : CPU}

theorem pc1030 (h : ToolsTrace.Cursor fullCode origin s 0x1030) :
    ∃ t, ToolsTrace.Cursor fullCode origin t 0x1033 ∧
      gpr t = gpr s ∧ cond t 8 = (gpr s 2).msb ∧ cond t 4 = (gpr s 2 == 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1033
    (test_r64_r64_effect_step 0x100001030 0x48 0xd2 (by decide) (by decide))
    (test_r64_r64_effect_exact 0x100001030 0x48 0xd2 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl,?_⟩
  constructor
  · have z : (CoreTransfer.status t).SF = (gpr s 2 &&& gpr s 2).msb := e.flags.2.2.2.2.1
    rw [CoreTransfer.cond,condHolds_8,z,BitVec.and_self]
  · have z : (CoreTransfer.status t).ZF = ((gpr s 2 &&& gpr s 2) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,z,BitVec.and_self]

theorem pc1033 (h : ToolsTrace.Cursor fullCode origin s 0x1033) :
    ∃ t, ToolsTrace.Cursor fullCode origin t (if cond s 4 then 0x110b else 0x1039) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 4 then 0x110b else 0x1039)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001033) (jcc_rel32_effect_step 0x100001033 4 0xd2) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001033) (jcc_rel32_effect_exact 0x100001033 4 0xd2) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x110b else pcAt 0x1039) = _; cases cond s 4 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

theorem pc103a (h : ToolsTrace.Cursor fullCode origin s 0x103a) :
    ∃ t, ToolsTrace.Cursor fullCode origin t 0x103d ∧
      gpr t = setReg (gpr s) 5 (gpr s 4) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x103d
    (mov_r64_r64_effect_step 0x10000103a 0x48 0xe5 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x10000103a 0x48 0xe5 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 5) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 5,.rip]; simp; exact ne) rfl)⟩

theorem pc110b (h : ToolsTrace.Cursor fullCode origin s 0x110b) :
    ∃ t, ToolsTrace.Cursor fullCode origin t 0x110e ∧
      gpr t = setReg (gpr s) 8 ((dword s 8 ^^^ dword s 8).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x110e
    (xor_r32_r32_rex_effect_step 0x10000110b 0x45 0xc0 (by decide) (by decide))
    (xor_r32_r32_rex_effect_exact 0x10000110b 0x45 0xc0 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 8) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.flags,.rip]; simp; exact ne) rfl)⟩

theorem pc110e (h : ToolsTrace.Cursor fullCode origin s 0x110e) :
    ∃ t, ToolsTrace.Cursor fullCode origin t 0x1111 ∧
      gpr t = setReg (gpr s) 0 (gpr s 8) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1111
    (mov_r64_r64_effect_step 0x10000110e 0x4c 0xc0 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x10000110e 0x4c 0xc0 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 0) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)⟩

end JobChannel.HTTPS.Agent.ProcessWorkWrite.Full
