import Harness.Proofs.Controller.FirstCode
import X86Proofs.Instructions.Lea.Triple
import X86Proofs.Instructions.Mov.Triple
import X86Proofs.Instructions.Sub.Generated.Imm8.Triple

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

theorem at21 (h : Compiled.Cursor prologue origin s 0x21) :
    ∃ t, Compiled.Cursor prologue origin t 0x24 ∧
      gpr t = setReg (gpr s) 5 (gpr s 4) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x24
    (mov_r64_r64_effect_step 0x100000021 0x48 0xe5 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100000021 0x48 0xe5 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 5) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 5,.rip]; simp; exact ne) rfl

theorem at2d (h : Compiled.Cursor prologue origin s 0x2d) :
    ∃ t, Compiled.Cursor prologue origin t 0x31 ∧
      gpr t = setReg (gpr s) 4 (gpr s 4 - 24) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x31
    (sub_r64_imm8_effect_step 0x10000002d 0x48 0xec 0x18 (by decide) (by decide) (by decide))
    (sub_r64_imm8_effect_exact 0x10000002d 0x48 0xec 0x18 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 4) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 4,.flags,.rip]; simp; exact ne) rfl

theorem at45 (h : Compiled.Cursor prologue origin s 0x45) :
    ∃ t, Compiled.Cursor prologue origin t 0x4c ∧
      gpr t = setReg (gpr s) 7 0x100001000 := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x4c
    (lea_r64_effect_step 0x100000045 0x48 (by decide) 7 (.rip 0xfb4) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100000045 0x48 (by decide) 7 (.rip 0xfb4) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

end JobChannel.Controller
