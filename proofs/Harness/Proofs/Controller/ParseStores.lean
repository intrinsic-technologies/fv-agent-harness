import Harness.Proofs.Controller.ParseCode
import Harness.Proofs.Broker.Fill
import Harness.Proofs.Broker.PutBlock
import X86Proofs.Instructions.Mov.Generated.MR.Triple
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

theorem at541 (h : Site parseCode s 0x541) (w : DataWritable s (gpr s 1 + (gpr s 10 <<< 0) + 0) 4) :
    ∃ t, Compiled.PutBlock s t 0x545 (gpr s 1 + (gpr s 10 <<< 0) + 0) (dword s 0) := by
  refine Compiled.putBlock h 0x545 w (dword s 0)
    (mov_m32_r32_effect_step_data 0x100000541 0x42 (by decide) 0 (.sib 1 (some 10) 0 .none) (by decide) (by decide) (by decide))
    (mov_m32_r32_effect_exact_data 0x100000541 0x42 (by decide) 0 (.sib 1 (some 10) 0 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM32R32Effect,storeResult]; rfl) rfl (fun _ e r => e.agrees.agree (.reg r)
      (by simp [movM32R32Effect]) rfl)

theorem at589 (h : Site parseCode s 0x589) (w : DataWritable s (gpr s 1 + (gpr s 10 <<< 0) + 12) 4) :
    ∃ t, Compiled.PutBlock s t 0x58e (gpr s 1 + (gpr s 10 <<< 0) + 12) (dword s 13) := by
  refine Compiled.putBlock h 0x58e w (dword s 13)
    (mov_m32_r32_effect_step_data 0x100000589 0x46 (by decide) 5 (.sib 1 (some 10) 0 (.d8 0xc)) (by decide) (by decide) (by decide))
    (mov_m32_r32_effect_exact_data 0x100000589 0x46 (by decide) 5 (.sib 1 (some 10) 0 (.d8 0xc)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM32R32Effect,storeResult]; rfl) rfl (fun _ e r => e.agrees.agree (.reg r)
      (by simp [movM32R32Effect]) rfl)

theorem at591 (h : Site parseCode s 0x591) (w : DataWritable s (gpr s 1 + (gpr s 10 <<< 0) + 8) 4) :
    ∃ t, Compiled.PutBlock s t 0x596 (gpr s 1 + (gpr s 10 <<< 0) + 8) (dword s 3) := by
  refine Compiled.putBlock h 0x596 w (dword s 3)
    (mov_m32_r32_effect_step_data 0x100000591 0x42 (by decide) 3 (.sib 1 (some 10) 0 (.d8 0x8)) (by decide) (by decide) (by decide))
    (mov_m32_r32_effect_exact_data 0x100000591 0x42 (by decide) 3 (.sib 1 (some 10) 0 (.d8 0x8)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM32R32Effect,storeResult]; rfl) rfl (fun _ e r => e.agrees.agree (.reg r)
      (by simp [movM32R32Effect]) rfl)

theorem at5b8 (h : Site parseCode s 0x5b8) (w : DataWritable s (gpr s 5 + (-56#64)) 4) :
    ∃ t, Compiled.PutBlock s t 0x5bb (gpr s 5 + (-56#64)) (dword s 7) := by
  refine Compiled.putBlock h 0x5bb w (dword s 7)
    (mov_m32_r32_low_effect_step_data 0x1000005b8 7 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
    (mov_m32_r32_low_effect_exact_data 0x1000005b8 7 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM32R32LowEffect,storeResult]; rfl) rfl (fun _ e r => e.agrees.agree (.reg r)
      (by simp [movM32R32LowEffect]) rfl)

theorem at5be (h : Site parseCode s 0x5be) (w : DataWritable s (gpr s 5 + (-44#64)) 4) :
    ∃ t, Compiled.PutBlock s t 0x5c1 (gpr s 5 + (-44#64)) (dword s 6) := by
  refine Compiled.putBlock h 0x5c1 w (dword s 6)
    (mov_m32_r32_low_effect_step_data 0x1000005be 6 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide))
    (mov_m32_r32_low_effect_exact_data 0x1000005be 6 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM32R32LowEffect,storeResult]; rfl) rfl (fun _ e r => e.agrees.agree (.reg r)
      (by simp [movM32R32LowEffect]) rfl)

theorem at5c4 (h : Site parseCode s 0x5c4) (w : DataWritable s (gpr s 5 + (-48#64)) 4) :
    ∃ t, Compiled.PutBlock s t 0x5c8 (gpr s 5 + (-48#64)) (dword s 12) := by
  refine Compiled.putBlock h 0x5c8 w (dword s 12)
    (mov_m32_r32_effect_step_data 0x1000005c4 0x44 (by decide) 4 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
    (mov_m32_r32_effect_exact_data 0x1000005c4 0x44 (by decide) 4 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM32R32Effect,storeResult]; rfl) rfl (fun _ e r => e.agrees.agree (.reg r)
      (by simp [movM32R32Effect]) rfl)

theorem at619 (h : Site parseCode s 0x619) (w : DataWritable s (gpr s 1 + (gpr s 10 <<< 0) + 4) 4) :
    ∃ t, Compiled.PutBlock s t 0x61e (gpr s 1 + (gpr s 10 <<< 0) + 4) (dword s 12) := by
  refine Compiled.putBlock h 0x61e w (dword s 12)
    (mov_m32_r32_effect_step_data 0x100000619 0x46 (by decide) 4 (.sib 1 (some 10) 0 (.d8 0x4)) (by decide) (by decide) (by decide))
    (mov_m32_r32_effect_exact_data 0x100000619 0x46 (by decide) 4 (.sib 1 (some 10) 0 (.d8 0x4)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM32R32Effect,storeResult]; rfl) rfl (fun _ e r => e.agrees.agree (.reg r)
      (by simp [movM32R32Effect]) rfl)

end JobChannel.Controller
