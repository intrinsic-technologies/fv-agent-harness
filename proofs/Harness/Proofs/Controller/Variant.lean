import Harness.Proofs.Controller.FirstCode
import Harness.Proofs.Controller.Index
import X86Proofs.Instructions.Mov.Triple
import X86Proofs.Instructions.Lea.Triple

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

variable {img : ByteArray} {code : Region} {i j n k lo hi pos : Nat}
  {origin a b root : X86.State σ} {x y v : Word} {d data raw : Bytes} {vs : List Word}
variable {ed : Edition}

theorem at4c (h : Compiled.Cursor ed.immediate origin s 0x4c) :
    ∃ t, Compiled.Cursor ed.immediate origin t 0x51 ∧
      gpr t = setReg (gpr s) 6 (word ed.length) := by
  cases ed with
  | compact =>
    obtain ⟨t,go,e⟩ := Compiled.exec h 0x51
      (mov_r32_imm32_effect_step 0x10000004c 0xbe (by decide) 0x313)
      (mov_r32_imm32_effect_exact 0x10000004c 0xbe (by decide) 0x313)
      h.rip rfl rfl rfl rfl (range := by dsimp only [Edition.immediate]; decide)
    refine ⟨t,go,?_⟩
    refine written (t := t) (s := s) (d := 6) e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl
  | extended =>
    obtain ⟨t,go,e⟩ := Compiled.exec h 0x51
      (mov_r32_imm32_effect_step 0x10000004c 0xbe (by decide) 0x503)
      (mov_r32_imm32_effect_exact 0x10000004c 0xbe (by decide) 0x503)
      h.rip rfl rfl rfl rfl (range := by dsimp only [Edition.immediate]; decide)
    refine ⟨t,go,?_⟩
    refine written (t := t) (s := s) (d := 6) e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem at8f (h : Compiled.Cursor ed.address origin s 0x8f) :
    ∃ t, Compiled.Cursor ed.address origin t 0x96 ∧
      gpr t = setReg (gpr s) 7 ed.suffix := by
  cases ed with
  | compact =>
    obtain ⟨t,go,e⟩ := Compiled.exec h 0x96
      (lea_r64_effect_step 0x10000008f 0x48 (by decide) 7 (.rip 0x128a) (by decide) (by decide) (by decide))
      (lea_r64_effect_exact 0x10000008f 0x48 (by decide) 7 (.rip 0x128a) (by decide) (by decide) (by decide))
      h.rip rfl rfl rfl rfl (range := by dsimp only [Edition.address]; decide)
    refine ⟨t,go,?_⟩
    refine written (t := t) (s := s) (d := 7) e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl
  | extended =>
    obtain ⟨t,go,e⟩ := Compiled.exec h 0x96
      (lea_r64_effect_step 0x10000008f 0x48 (by decide) 7 (.rip 0x147a) (by decide) (by decide) (by decide))
      (lea_r64_effect_exact 0x10000008f 0x48 (by decide) 7 (.rip 0x147a) (by decide) (by decide) (by decide))
      h.rip rfl rfl rfl rfl (range := by dsimp only [Edition.address]; decide)
    refine ⟨t,go,?_⟩
    refine written (t := t) (s := s) (d := 7) e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

end JobChannel.Controller
