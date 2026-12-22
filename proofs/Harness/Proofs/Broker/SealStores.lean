import Harness.Proofs.Broker.CryptoCode
import Harness.Proofs.Broker.PutBlock
import X86Proofs.Instructions.Mov.Generated.M8R8.Triple
import X86Proofs.Instructions.Mov.Generated.MImm32C7.Triple
import X86Proofs.Instructions.MovStore.Triple
import X86Proofs.Instructions.Setcc.Generated.M8.Triple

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

theorem at1ae (h : Site sealCode s 0x1ae) (w : DataWritable s (0x10000305e) 1) :
    ∃ t, PutByte s t 0x1b5 (0x10000305e) (if cond s 5 then 1 else 0) := by
  refine put h 0x1b5 w (if cond s 5 then 1 else 0)
    (X86Proofs.Lift.StepEffect.atFlags fun c => (setcc_m8_effect_step_data 0x1000001ae 5 0 (.rip 0x2ea9) (by decide) (by decide) (by decide) c))
    (X86Proofs.Lift.StepExact.atFlags fun c => (setcc_m8_effect_exact_data 0x1000001ae 5 0 (.rip 0x2ea9) (by decide) (by decide) (by decide) c))
    ⟨h.rip,w⟩ rfl rfl (by rw [X86Proofs.Lift.atFlags,setccM8Effect,storeResult]; rfl) rfl (fun _ e r => e.agrees.agree (.reg r)
      (by simp [X86Proofs.Lift.atFlags,setccM8Effect]) rfl)

theorem at1bd (h : Site sealCode s 0x1bd) (w : DataWritable s (0x100003050) 4) :
    ∃ t, PutBlock s t 0x1c7 (0x100003050) (0x314a5646 : Word32) := by
  refine putBlock (n := 32) h 0x1c7 w (0x314a5646 : Word32)
    (mov_m32_imm32_effect_step_data 0x1000001bd (.rip 0x2e89) (by decide) (by decide) (by decide) 0x314a5646)
    (mov_m32_imm32_effect_exact_data 0x1000001bd (.rip 0x2e89) (by decide) (by decide) (by decide) 0x314a5646)
    ⟨h.rip,w⟩ rfl rfl (by rw [movM32Imm32Effect,storeResult]; rfl) rfl (fun _ e r => e.agrees.agree (.reg r)
      (by simp [movM32Imm32Effect]) rfl)

theorem at1c7 (h : Site sealCode s 0x1c7) (w : DataWritable s (0x100003054) 1) :
    ∃ t, PutByte s t 0x1ce (0x100003054) (1) := by
  refine put h 0x1ce w (1)
    (mov_m8_imm8_effect_step_data 0x1000001c7 (.rip 0x2e86) (by decide) (by decide) (by decide) 0x1)
    (mov_m8_imm8_effect_exact_data 0x1000001c7 (.rip 0x2e86) (by decide) (by decide) (by decide) 0x1)
    ⟨h.rip,w⟩ rfl rfl (by rw [movM8Imm8Effect,storeResult]; rfl) rfl (fun _ e r => e.agrees.agree (.reg r)
      (by simp [movM8Imm8Effect]) rfl)

theorem at1ce (h : Site sealCode s 0x1ce) (w : DataWritable s (0x100003055) 1) :
    ∃ t, PutByte s t 0x1d5 (0x100003055) (octet s 7) := by
  refine put h 0x1d5 w (octet s 7)
    (mov_m8_r8_rex_effect_step_data 0x1000001ce 0x40 (by decide) 7 (.rip 0x2e80) (by decide) (by decide) (by decide))
    (mov_m8_r8_rex_effect_exact_data 0x1000001ce 0x40 (by decide) 7 (.rip 0x2e80) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM8R8Effect,storeResult]; rfl) rfl (fun _ e r => e.agrees.agree (.reg r)
      (by simp [movM8R8Effect]) rfl)

theorem at1e2 (h : Site sealCode s 0x1e2) (w : DataWritable s (gpr s 2 + 0) 1) :
    ∃ t, PutByte s t 0x1e5 (gpr s 2 + 0) (octet s 7) := by
  refine put h 0x1e5 w (octet s 7)
    (mov_m8_r8_rex_effect_step_data 0x1000001e2 0x40 (by decide) 7 (.base 2 .none) (by decide) (by decide) (by decide))
    (mov_m8_r8_rex_effect_exact_data 0x1000001e2 0x40 (by decide) 7 (.base 2 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM8R8Effect,storeResult]; rfl) rfl (fun _ e r => e.agrees.agree (.reg r)
      (by simp [movM8R8Effect]) rfl)

theorem at1ff (h : Site sealCode s 0x1ff) (w : DataWritable s (gpr s 2 + 0) 1) :
    ∃ t, PutByte s t 0x202 (gpr s 2 + 0) (octet s 7) := by
  refine put h 0x202 w (octet s 7)
    (mov_m8_r8_rex_effect_step_data 0x1000001ff 0x40 (by decide) 7 (.base 2 .none) (by decide) (by decide) (by decide))
    (mov_m8_r8_rex_effect_exact_data 0x1000001ff 0x40 (by decide) 7 (.base 2 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM8R8Effect,storeResult]; rfl) rfl (fun _ e r => e.agrees.agree (.reg r)
      (by simp [movM8R8Effect]) rfl)

theorem at22c (h : Site sealCode s 0x22c) (w : DataWritable s (gpr s 7 + (gpr s 0 <<< 0) + 0) 1) :
    ∃ t, PutByte s t 0x230 (gpr s 7 + (gpr s 0 <<< 0) + 0) (0) := by
  refine put h 0x230 w (0)
    (mov_m8_imm8_effect_step_data 0x10000022c (.sib 7 (some 0) 0 .none) (by decide) (by decide) (by decide) 0x0)
    (mov_m8_imm8_effect_exact_data 0x10000022c (.sib 7 (some 0) 0 .none) (by decide) (by decide) (by decide) 0x0)
    ⟨h.rip,w⟩ rfl rfl (by rw [movM8Imm8Effect,storeResult]; rfl) rfl (fun _ e r => e.agrees.agree (.reg r)
      (by simp [movM8Imm8Effect]) rfl)

end Binary

end JobChannel.Broker.Linked
