import Harness.Proofs.Controller.FirstCode
import Harness.Proofs.Broker.Fill
import Harness.Proofs.Broker.PutBlock
import X86Proofs.Instructions.Mov.Generated.M8R8.Triple
import X86Proofs.Instructions.Mov.Generated.MImm32C7.Triple
import X86Proofs.Instructions.MovStore.Triple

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

variable [DataModel σ]

theorem at31 (h : Site prologue s 0x31) (w : DataWritable s (seenAddr) 4) :
    ∃ t, Compiled.PutBlock s t 0x3b (seenAddr) (0 : BitVec 32) := by
  refine Compiled.putBlock h 0x3b w (0 : BitVec 32)
    (mov_m32_imm32_effect_step_data 0x100000031 (.rip 0x1fc5) (by decide) (by decide) (by decide) 0x0)
    (mov_m32_imm32_effect_exact_data 0x100000031 (.rip 0x1fc5) (by decide) (by decide) (by decide) 0x0)
    ⟨h.rip,w⟩ rfl rfl (by rw [movM32Imm32Effect,storeResult]; rfl) rfl (fun _ e r => e.agrees.agree (.reg r)
      (by simp [movM32Imm32Effect]) rfl)

theorem at3b (h : Site prologue s 0x3b) (w : DataWritable s (usedAddr) 4) :
    ∃ t, Compiled.PutBlock s t 0x45 (usedAddr) (0 : BitVec 32) := by
  refine Compiled.putBlock h 0x45 w (0 : BitVec 32)
    (mov_m32_imm32_effect_step_data 0x10000003b (.rip 0x1fbf) (by decide) (by decide) (by decide) 0x0)
    (mov_m32_imm32_effect_exact_data 0x10000003b (.rip 0x1fbf) (by decide) (by decide) (by decide) 0x0)
    ⟨h.rip,w⟩ rfl rfl (by rw [movM32Imm32Effect,storeResult]; rfl) rfl (fun _ e r => e.agrees.agree (.reg r)
      (by simp [movM32Imm32Effect]) rfl)

theorem at63 (h : Site prefixCode s 0x63) (w : DataWritable s (gpr s 5 + (-64#64)) 8) :
    ∃ t, Compiled.PutBlock s t 0x67 (gpr s 5 + (-64#64)) (gpr s 0) := by
  refine Compiled.putBlock h 0x67 w (gpr s 0)
    (mov_m64_r64_effect_step_data 0x100000063 0x48 (by decide) 0 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x100000063 0x48 (by decide) 0 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM64R64Effect,storeResult]; rfl) rfl (fun _ e r => e.agrees.agree (.reg r)
      (by simp [movM64R64Effect]) rfl)

theorem atbb (h : Site sendCode s 0xbb) (w : DataWritable s (gpr s 6 + 0) 1) :
    ∃ t, Compiled.PutByte s t 0xbe (gpr s 6 + 0) (0x10) := by
  refine Compiled.put h 0xbe w (0x10)
    (mov_m8_imm8_effect_step_data 0x1000000bb (.base 6 .none) (by decide) (by decide) (by decide) 0x10)
    (mov_m8_imm8_effect_exact_data 0x1000000bb (.base 6 .none) (by decide) (by decide) (by decide) 0x10)
    ⟨h.rip,w⟩ rfl rfl (by rw [movM8Imm8Effect,storeResult]; rfl) rfl (fun _ e r => e.agrees.agree (.reg r)
      (by simp [movM8Imm8Effect]) rfl)

theorem atd5 (h : Site sendCode s 0xd5) (w : DataWritable s (gpr s 0 + 0) 1) :
    ∃ t, Compiled.PutByte s t 0xd7 (gpr s 0 + 0) (octet s 2) := by
  refine Compiled.put h 0xd7 w (octet s 2)
    (mov_m8_r8_effect_step_data 0x1000000d5 2 (by decide) (.base 0 .none) (by decide) (by decide) (by decide))
    (mov_m8_r8_effect_exact_data 0x1000000d5 2 (by decide) (.base 0 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM8R8Effect,storeResult]; rfl) rfl (fun _ e r => e.agrees.agree (.reg r)
      (by simp [movM8R8Effect]) rfl)

theorem at12c (h : Site sendCode s 0x12c) (w : DataWritable s (usedAddr) 4) :
    ∃ t, Compiled.PutBlock s t 0x133 (usedAddr) (dword s 15) := by
  refine Compiled.putBlock h 0x133 w (dword s 15)
    (mov_m32_r32_effect_step_data 0x10000012c 0x44 (by decide) 7 (.rip 0x1ed1) (by decide) (by decide) (by decide))
    (mov_m32_r32_effect_exact_data 0x10000012c 0x44 (by decide) 7 (.rip 0x1ed1) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM32R32Effect,storeResult]; rfl) rfl (fun _ e r => e.agrees.agree (.reg r)
      (by simp [movM32R32Effect]) rfl)

end JobChannel.Controller
