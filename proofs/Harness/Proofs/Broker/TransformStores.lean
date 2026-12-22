import Harness.Proofs.Broker.CryptoCode
import Harness.Proofs.Broker.PutBlock
import X86Proofs.Instructions.Mov.Generated.M8R8.Triple
import X86Proofs.Instructions.Mov.Generated.MImm32C7.Triple
import X86Proofs.Instructions.MovStore.Triple

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace JobChannel.Broker.Linked
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u : X86.State σ}
namespace Binary

variable [DataModel σ] {img : ByteArray} {code : Region} {i j n lo hi : Nat}
  {origin a b : X86.State σ} {x y : Word} {d data raw : Bytes} {vs : List Word}

theorem at250 (h : Site transformCode s 0x250) (w : DataWritable s (gpr s 4 + 24) 4) :
    ∃ t, PutBlock s t 0x258 (gpr s 4 + 24) (0 : Word32) := by
  refine putBlock (n := 32) h 0x258 w (0 : Word32)
    (mov_m32_imm32_effect_step_data 0x100000250 (.sib 4 none 0 (.d8 0x18)) (by decide) (by decide) (by decide) 0x0)
    (mov_m32_imm32_effect_exact_data 0x100000250 (.sib 4 none 0 (.d8 0x18)) (by decide) (by decide) (by decide) 0x0)
    ⟨h.rip,w⟩ rfl rfl (by rw [movM32Imm32Effect,storeResult]; rfl) rfl (fun _ e r => e.agrees.agree (.reg r)
      (by simp [movM32Imm32Effect]) rfl)

theorem at258 (h : Site transformCode s 0x258) (w : DataWritable s (gpr s 4 + 16) 8) :
    ∃ t, PutBlock s t 0x261 (gpr s 4 + 16) (0 : Word) := by
  refine putBlock (n := 64) h 0x261 w (0 : Word)
    (mov_m64_imm32_effect_step_data 0x100000258 0x48 (by decide) (.sib 4 none 0 (.d8 0x10)) (by decide) (by decide) (by decide) 0x0)
    (mov_m64_imm32_effect_exact_data 0x100000258 0x48 (by decide) (.sib 4 none 0 (.d8 0x10)) (by decide) (by decide) (by decide) 0x0)
    ⟨h.rip,w⟩ rfl rfl (by rw [movM64Imm32Effect,storeResult]; rfl) rfl (fun _ e r => e.agrees.agree (.reg r)
      (by simp [movM64Imm32Effect]) rfl)

theorem at26e (h : Site transformCode s 0x26e) (w : DataWritable s (gpr s 4 + (gpr s 0 <<< 0) + 16) 1) :
    ∃ t, PutByte s t 0x272 (gpr s 4 + (gpr s 0 <<< 0) + 16) (octet s 1) := by
  refine put h 0x272 w (octet s 1)
    (mov_m8_r8_effect_step_data 0x10000026e 1 (by decide) (.sib 4 (some 0) 0 (.d8 0x10)) (by decide) (by decide) (by decide))
    (mov_m8_r8_effect_exact_data 0x10000026e 1 (by decide) (.sib 4 (some 0) 0 (.d8 0x10)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM8R8Effect,storeResult]; rfl) rfl (fun _ e r => e.agrees.agree (.reg r)
      (by simp [movM8R8Effect]) rfl)

theorem at281 (h : Site transformCode s 0x281) (w : DataWritable s (gpr s 4 + (gpr s 0 <<< 0) + 32) 1) :
    ∃ t, PutByte s t 0x285 (gpr s 4 + (gpr s 0 <<< 0) + 32) (octet s 1) := by
  refine put h 0x285 w (octet s 1)
    (mov_m8_r8_effect_step_data 0x100000281 1 (by decide) (.sib 4 (some 0) 0 (.d8 0x20)) (by decide) (by decide) (by decide))
    (mov_m8_r8_effect_exact_data 0x100000281 1 (by decide) (.sib 4 (some 0) 0 (.d8 0x20)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM8R8Effect,storeResult]; rfl) rfl (fun _ e r => e.agrees.agree (.reg r)
      (by simp [movM8R8Effect]) rfl)

theorem at29b (h : Site transformCode s 0x29b) (w : DataWritable s (gpr s 4 + (gpr s 0 <<< 0) + 42) 1) :
    ∃ t, PutByte s t 0x29f (gpr s 4 + (gpr s 0 <<< 0) + 42) (octet s 2) := by
  refine put h 0x29f w (octet s 2)
    (mov_m8_r8_effect_step_data 0x10000029b 2 (by decide) (.sib 4 (some 0) 0 (.d8 0x2a)) (by decide) (by decide) (by decide))
    (mov_m8_r8_effect_exact_data 0x10000029b 2 (by decide) (.sib 4 (some 0) 0 (.d8 0x2a)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM8R8Effect,storeResult]; rfl) rfl (fun _ e r => e.agrees.agree (.reg r)
      (by simp [movM8R8Effect]) rfl)

theorem at2cc (h : Site transformCode s 0x2cc) (w : DataWritable s (gpr s 4 + 0) 8) :
    ∃ t, PutBlock s t 0x2d0 (gpr s 4 + 0) (gpr s 0) := by
  refine putBlock (n := 64) h 0x2d0 w (gpr s 0)
    (mov_m64_r64_effect_step_data 0x1000002cc 0x48 (by decide) 0 (.sib 4 none 0 .none) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x1000002cc 0x48 (by decide) 0 (.sib 4 none 0 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM64R64Effect,storeResult]; rfl) rfl (fun _ e r => e.agrees.agree (.reg r)
      (by simp [movM64R64Effect]) rfl)

theorem at2f6 (h : Site transformCode s 0x2f6) (w : DataWritable s (gpr s 4 + 0) 8) :
    ∃ t, PutBlock s t 0x2fa (gpr s 4 + 0) (gpr s 0) := by
  refine putBlock (n := 64) h 0x2fa w (gpr s 0)
    (mov_m64_r64_effect_step_data 0x1000002f6 0x48 (by decide) 0 (.sib 4 none 0 .none) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x1000002f6 0x48 (by decide) 0 (.sib 4 none 0 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM64R64Effect,storeResult]; rfl) rfl (fun _ e r => e.agrees.agree (.reg r)
      (by simp [movM64R64Effect]) rfl)

end Binary

end JobChannel.Broker.Linked
