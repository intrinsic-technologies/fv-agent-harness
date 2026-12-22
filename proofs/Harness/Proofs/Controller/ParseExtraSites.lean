import Harness.Proofs.Controller.ParseCode
import X86Proofs.Instructions.Branch.Triple
import X86Proofs.Instructions.Cmp.Generated.Imm8.Triple
import X86Proofs.Instructions.Cmp.Generated.R8Imm8.Triple
import X86Proofs.Instructions.Movzx.Generated.RR8.Triple

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace JobChannel.Controller
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u : X86.State σ}

variable {origin : X86.State σ}

theorem at777 (h : Compiled.Cursor parseCode origin s 0x777) :
    ∃ t, Compiled.Cursor parseCode origin t 0x77a ∧
      gpr t = gpr s ∧
      cond t 4 = ((octet s 2) == 0x5f) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x77a
    (cmp_r8_imm8_effect_step 0x100000777 0xfa 0x5f (by decide) (by decide) (by decide))
    (cmp_r8_imm8_effect_exact 0x100000777 0xfa 0x5f (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (octet s 2) 0x5f := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

theorem at77a [DataModel σ] (h : Compiled.Cursor parseCode origin s 0x77a) :
    ∃ t, Compiled.Cursor parseCode origin t (if cond s 4 then 0x730 else 0x77c) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h (if cond s 4 then 0x730 else 0x77c)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000077a) (jcc_rel8_effect_step 0x10000077a 4 0xb4) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000077a) (jcc_rel8_effect_exact 0x10000077a 4 0xb4) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 4 then pcAt 0x730 else pcAt 0x77c) = _
        cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at77c (h : Compiled.Cursor parseCode origin s 0x77c) :
    ∃ t, Compiled.Cursor parseCode origin t 0x780 ∧
      gpr t = setReg (gpr s) 12 ((octet s 2).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x780
    (movzx_r32_r8_rex_effect_step 0x10000077c 0x44 (by decide) 0xe2 (by decide))
    (movzx_r32_r8_rex_effect_exact 0x10000077c 0x44 (by decide) 0xe2 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 12) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.rip]; simp; exact ne) rfl

theorem at780 (h : Compiled.Cursor parseCode origin s 0x780) :
    ∃ t, Compiled.Cursor parseCode origin t 0x784 ∧
      gpr t = gpr s ∧
      cond t 4 = ((dword s 12) == 0x2d) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x784
    (cmp_r32_imm8_rex_effect_step 0x100000780 0x41 0xfc 0x2d (by decide) (by decide) (by decide))
    (cmp_r32_imm8_rex_effect_exact 0x100000780 0x41 0xfc 0x2d (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 12) 0x2d := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

theorem at784 [DataModel σ] (h : Compiled.Cursor parseCode origin s 0x784) :
    ∃ t, Compiled.Cursor parseCode origin t (if cond s 4 then 0x730 else 0x786) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h (if cond s 4 then 0x730 else 0x786)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000784) (jcc_rel8_effect_step 0x100000784 4 0xaa) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000784) (jcc_rel8_effect_exact 0x100000784 4 0xaa) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 4 then pcAt 0x730 else pcAt 0x786) = _
        cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

end JobChannel.Controller
