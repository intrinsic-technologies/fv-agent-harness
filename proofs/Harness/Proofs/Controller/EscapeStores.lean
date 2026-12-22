import Harness.Proofs.Controller.DriveCode
import Harness.Proofs.Broker.Fill
import Harness.Proofs.Broker.PutBlock
import X86Proofs.Instructions.Mov.Generated.M8R8.Triple
import X86Proofs.Instructions.Mov.Generated.MImm32C7.Triple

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

variable [DataModel σ] {ed : Edition}

theorem atbb8 (h : Site (escapeCode ed) s 0xbb8) (w : DataWritable s (gpr s 5 + (-46#64)) 4) :
    ∃ t, Compiled.PutBlock s t 0xbbf (gpr s 5 + (-46#64)) (0x3030755c : BitVec 32) := by
  refine Compiled.putBlock h 0xbbf w (0x3030755c : BitVec 32)
    (mov_m32_imm32_effect_step_data 0x100000bb8 (.base 5 (.d8 0xd2)) (by decide) (by decide) (by decide) 0x3030755c)
    (mov_m32_imm32_effect_exact_data 0x100000bb8 (.base 5 (.d8 0xd2)) (by decide) (by decide) (by decide) 0x3030755c)
    ⟨h.rip,w⟩ rfl rfl (by rw [movM32Imm32Effect,storeResult]; rfl) rfl (fun _ e r => e.agrees.agree (.reg r)
      (by simp [movM32Imm32Effect]) rfl)

theorem atbcf (h : Site (escapeCode ed) s 0xbcf) (w : DataWritable s (gpr s 5 + (-42#64)) 1) :
    ∃ t, Compiled.PutByte s t 0xbd2 (gpr s 5 + (-42#64)) (octet s 1) := by
  refine Compiled.put h 0xbd2 w (octet s 1)
    (mov_m8_r8_effect_step_data 0x100000bcf 1 (by decide) (.base 5 (.d8 0xd6)) (by decide) (by decide) (by decide))
    (mov_m8_r8_effect_exact_data 0x100000bcf 1 (by decide) (.base 5 (.d8 0xd6)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM8R8Effect,storeResult]; rfl) rfl (fun _ e r => e.agrees.agree (.reg r)
      (by simp [movM8R8Effect]) rfl)

theorem atbd9 (h : Site (escapeCode ed) s 0xbd9) (w : DataWritable s (gpr s 5 + (-41#64)) 1) :
    ∃ t, Compiled.PutByte s t 0xbdc (gpr s 5 + (-41#64)) (octet s 0) := by
  refine Compiled.put h 0xbdc w (octet s 0)
    (mov_m8_r8_effect_step_data 0x100000bd9 0 (by decide) (.base 5 (.d8 0xd7)) (by decide) (by decide) (by decide))
    (mov_m8_r8_effect_exact_data 0x100000bd9 0 (by decide) (.base 5 (.d8 0xd7)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM8R8Effect,storeResult]; rfl) rfl (fun _ e r => e.agrees.agree (.reg r)
      (by simp [movM8R8Effect]) rfl)

end JobChannel.Controller
