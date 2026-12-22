import Harness.Proofs.Controller.DriveCode
import Harness.Proofs.Broker.Fill
import Harness.Proofs.Broker.PutBlock
import X86Proofs.Instructions.Mov.Generated.M8R8.Triple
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

theorem at1eb (h : Site dispatchCode s 0x1eb) (w : DataWritable s (gpr s 5 + (-48#64)) 1) :
    ∃ t, Compiled.PutByte s t 0x1ee (gpr s 5 + (-48#64)) (octet s 0) := by
  refine Compiled.put h 0x1ee w (octet s 0)
    (mov_m8_r8_effect_step_data 0x1000001eb 0 (by decide) (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
    (mov_m8_r8_effect_exact_data 0x1000001eb 0 (by decide) (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM8R8Effect,storeResult]; rfl) rfl (fun _ e r => e.agrees.agree (.reg r)
      (by simp [movM8R8Effect]) rfl)

theorem at207 (h : Site dispatchCode s 0x207) (w : DataWritable s (gpr s 5 + (-52#64)) 4) :
    ∃ t, Compiled.PutBlock s t 0x20b (gpr s 5 + (-52#64)) (dword s 15) := by
  refine Compiled.putBlock h 0x20b w (dword s 15)
    (mov_m32_r32_effect_step_data 0x100000207 0x44 (by decide) 7 (.base 5 (.d8 0xcc)) (by decide) (by decide) (by decide))
    (mov_m32_r32_effect_exact_data 0x100000207 0x44 (by decide) 7 (.base 5 (.d8 0xcc)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM32R32Effect,storeResult]; rfl) rfl (fun _ e r => e.agrees.agree (.reg r)
      (by simp [movM32R32Effect]) rfl)

theorem at239 (h : Site dispatchCode s 0x239) (w : DataWritable s (gpr s 5 + (-48#64)) 8) :
    ∃ t, Compiled.PutBlock s t 0x23d (gpr s 5 + (-48#64)) (gpr s 0) := by
  refine Compiled.putBlock h 0x23d w (gpr s 0)
    (mov_m64_r64_effect_step_data 0x100000239 0x48 (by decide) 0 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x100000239 0x48 (by decide) 0 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM64R64Effect,storeResult]; rfl) rfl (fun _ e r => e.agrees.agree (.reg r)
      (by simp [movM64R64Effect]) rfl)

theorem at2a4 (h : Site dispatchCode s 0x2a4) (w : DataWritable s (usedAddr) 4) :
    ∃ t, Compiled.PutBlock s t 0x2ab (usedAddr) (dword s 15) := by
  refine Compiled.putBlock h 0x2ab w (dword s 15)
    (mov_m32_r32_effect_step_data 0x1000002a4 0x44 (by decide) 7 (.rip 0x1d59) (by decide) (by decide) (by decide))
    (mov_m32_r32_effect_exact_data 0x1000002a4 0x44 (by decide) 7 (.rip 0x1d59) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM32R32Effect,storeResult]; rfl) rfl (fun _ e r => e.agrees.agree (.reg r)
      (by simp [movM32R32Effect]) rfl)

theorem at315 (h : Site dispatchCode s 0x315) (w : DataWritable s (gpr s 5 + (-48#64)) 8) :
    ∃ t, Compiled.PutBlock s t 0x319 (gpr s 5 + (-48#64)) (gpr s 2) := by
  refine Compiled.putBlock h 0x319 w (gpr s 2)
    (mov_m64_r64_effect_step_data 0x100000315 0x48 (by decide) 2 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x100000315 0x48 (by decide) 2 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM64R64Effect,storeResult]; rfl) rfl (fun _ e r => e.agrees.agree (.reg r)
      (by simp [movM64R64Effect]) rfl)

theorem at31e (h : Site dispatchCode s 0x31e) (w : DataWritable s (headerAddr) 1) :
    ∃ t, Compiled.PutByte s t 0x324 (headerAddr) (octet s 0) := by
  refine Compiled.put h 0x324 w (octet s 0)
    (mov_m8_r8_effect_step_data 0x10000031e 0 (by decide) (.rip 0x305d6c) (by decide) (by decide) (by decide))
    (mov_m8_r8_effect_exact_data 0x10000031e 0 (by decide) (.rip 0x305d6c) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM8R8Effect,storeResult]; rfl) rfl (fun _ e r => e.agrees.agree (.reg r)
      (by simp [movM8R8Effect]) rfl)

theorem at335 (h : Site dispatchCode s 0x335) (w : DataWritable s (gpr s 0 + 0) 1) :
    ∃ t, Compiled.PutByte s t 0x337 (gpr s 0 + 0) (octet s 2) := by
  refine Compiled.put h 0x337 w (octet s 2)
    (mov_m8_r8_effect_step_data 0x100000335 2 (by decide) (.base 0 .none) (by decide) (by decide) (by decide))
    (mov_m8_r8_effect_exact_data 0x100000335 2 (by decide) (.base 0 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM8R8Effect,storeResult]; rfl) rfl (fun _ e r => e.agrees.agree (.reg r)
      (by simp [movM8R8Effect]) rfl)

end JobChannel.Controller
