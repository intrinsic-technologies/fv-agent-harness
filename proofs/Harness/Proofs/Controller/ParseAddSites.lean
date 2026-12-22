import Harness.Proofs.Controller.ParseCode
import X86Proofs.Instructions.Add.Generated.RR.Triple
import X86Proofs.Instructions.Inc.Generated.R.Triple
import X86Proofs.Instructions.Lea.Triple
import X86Proofs.Instructions.Mov.Triple
import X86Proofs.Instructions.MovLoad.Triple
import X86Proofs.Instructions.Shl.Generated.R.Triple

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

theorem at7aa [DataModel σ] (h : Compiled.Cursor parseCode origin s 0x7aa)
    (read : DataReadable s (gpr s 5 + (-48#64)) 4) :
    ∃ t, Compiled.Cursor parseCode origin t 0x7ae ∧
      gpr t = setReg (gpr s) 12 ((memLoad s.external (gpr s 5 + (-48#64)) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x7ae
    (mov_r32_m32_effect_step_data 0x1000007aa 0x44 (by decide) 4 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
    (mov_r32_m32_effect_exact_data 0x1000007aa 0x44 (by decide) 4 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 12) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.rip]; simp; exact ne) rfl

theorem at7ae (h : Compiled.Cursor parseCode origin s 0x7ae) :
    ∃ t, Compiled.Cursor parseCode origin t 0x7b1 ∧
      gpr t = setReg (gpr s) 12 ((dword s 12 + 1).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x7b1
    (inc_r32_rex_effect_step 0x1000007ae 0x41 0xc4 (by decide) (by decide) (by decide))
    (inc_r32_rex_effect_exact 0x1000007ae 0x41 0xc4 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 12) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.flags,.rip]; simp; exact ne) rfl

theorem at7b8 [DataModel σ] (h : Compiled.Cursor parseCode origin s 0x7b8)
    (read : DataReadable s (gpr s 5 + (-72#64)) 8) :
    ∃ t, Compiled.Cursor parseCode origin t 0x7bc ∧
      gpr t = setReg (gpr s) 8 (memLoad s.external (gpr s 5 + (-72#64)) 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x7bc
    (mov_r64_m64_effect_step_data 0x1000007b8 0x4c (by decide) 0 (.base 5 (.d8 0xb8)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x1000007b8 0x4c (by decide) 0 (.base 5 (.d8 0xb8)) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 8) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.rip]; simp; exact ne) rfl

theorem at7bc (h : Compiled.Cursor parseCode origin s 0x7bc) :
    ∃ t, Compiled.Cursor parseCode origin t 0x7bf ∧
      gpr t = setReg (gpr s) 2 (gpr s 8) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x7bf
    (mov_r64_r64_effect_step 0x1000007bc 0x4c 0xc2 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000007bc 0x4c 0xc2 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem at7bf (h : Compiled.Cursor parseCode origin s 0x7bf) :
    ∃ t, Compiled.Cursor parseCode origin t 0x7c3 ∧
      gpr t = setReg (gpr s) 2 (gpr s 2 <<< 6) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x7c3
    (shl_r64_imm8_effect_step 0x1000007bf 0x48 0xe2 0x6 (by decide) (by decide) (by decide))
    (shl_r64_imm8_effect_exact 0x1000007bf 0x48 0xe2 0x6 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl

theorem at7c3 (h : Compiled.Cursor parseCode origin s 0x7c3) :
    ∃ t, Compiled.Cursor parseCode origin t 0x7c6 ∧
      gpr t = setReg (gpr s) 2 (gpr s 2 + gpr s 8) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x7c6
    (add_r64_r64_effect_step 0x1000007c3 0x4c 0xc2 (by decide) (by decide))
    (add_r64_r64_effect_exact 0x1000007c3 0x4c 0xc2 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl

theorem at7c6 (h : Compiled.Cursor parseCode origin s 0x7c6) :
    ∃ t, Compiled.Cursor parseCode origin t 0x7cd ∧
      gpr t = setReg (gpr s) 8 idsAddr := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x7cd
    (lea_r64_effect_step 0x1000007c6 0x4c (by decide) 0 (.rip 0x3058d3) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000007c6 0x4c (by decide) 0 (.rip 0x3058d3) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 8) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.rip]; simp; exact ne) rfl

theorem at7cd [DataModel σ] (h : Compiled.Cursor parseCode origin s 0x7cd)
    (read : DataReadable s (gpr s 5 + (-56#64)) 8) :
    ∃ t, Compiled.Cursor parseCode origin t 0x7d1 ∧
      gpr t = setReg (gpr s) 9 (memLoad s.external (gpr s 5 + (-56#64)) 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x7d1
    (mov_r64_m64_effect_step_data 0x1000007cd 0x4c (by decide) 1 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x1000007cd 0x4c (by decide) 1 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 9) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 9,.rip]; simp; exact ne) rfl

end JobChannel.Controller
