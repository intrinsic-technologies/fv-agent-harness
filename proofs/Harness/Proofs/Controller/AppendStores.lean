import Harness.Proofs.Controller.Image
import Harness.Proofs.Broker.Fill
import Harness.Proofs.Broker.PutBlock
import X86Proofs.Instructions.Mov.Generated.M8R8.Triple
import X86Proofs.Instructions.Mov.Generated.MR.Triple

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

theorem at499 (h : Site appendCode s 0x499) (w : DataWritable s (gpr s 10 + (gpr s 8 <<< 0) + 0) 1) :
    ∃ t, Compiled.PutByte s t 0x49d (gpr s 10 + (gpr s 8 <<< 0) + 0) (octet s 9) := by
  refine Compiled.put h 0x49d w (octet s 9)
    (mov_m8_r8_rex_effect_step_data 0x100000499 0x47 (by decide) 1 (.sib 10 (some 8) 0 .none) (by decide) (by decide) (by decide))
    (mov_m8_r8_rex_effect_exact_data 0x100000499 0x47 (by decide) 1 (.sib 10 (some 8) 0 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM8R8Effect,storeResult]; rfl) rfl (fun _ e r => e.agrees.agree (.reg r)
      (by simp [movM8R8Effect]) rfl)

theorem at4a7 (h : Site appendCode s 0x4a7) (w : DataWritable s (usedAddr) 4) :
    ∃ t, Compiled.PutBlock s t 0x4ad (usedAddr) (dword s 1) := by
  refine Compiled.putBlock h 0x4ad w (dword s 1)
    (mov_m32_r32_low_effect_step_data 0x1000004a7 1 (.rip 0x1b57) (by decide) (by decide) (by decide))
    (mov_m32_r32_low_effect_exact_data 0x1000004a7 1 (.rip 0x1b57) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM32R32LowEffect,storeResult]; rfl) rfl (fun _ e r => e.agrees.agree (.reg r)
      (by simp [movM32R32LowEffect]) rfl)

end JobChannel.Controller
