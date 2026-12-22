import Harness.Proofs.Controller.ParseCode
import Harness.Proofs.Broker.Fill
import Harness.Proofs.Broker.PutBlock
import X86Proofs.Instructions.Mov.Generated.M8R8.Triple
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

theorem at62e (h : Site parseCode s 0x62e) (w : DataWritable s (gpr s 5 + (-44#64)) 4) :
    ∃ t, Compiled.PutBlock s t 0x631 (gpr s 5 + (-44#64)) (dword s 6) := by
  refine Compiled.putBlock h 0x631 w (dword s 6)
    (mov_m32_r32_low_effect_step_data 0x10000062e 6 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide))
    (mov_m32_r32_low_effect_exact_data 0x10000062e 6 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM32R32LowEffect,storeResult]; rfl) rfl (fun _ e r => e.agrees.agree (.reg r)
      (by simp [movM32R32LowEffect]) rfl)

theorem at651 (h : Site parseCode s 0x651) (w : DataWritable s (gpr s 5 + (-56#64)) 8) :
    ∃ t, Compiled.PutBlock s t 0x655 (gpr s 5 + (-56#64)) (gpr s 13) := by
  refine Compiled.putBlock h 0x655 w (gpr s 13)
    (mov_m64_r64_effect_step_data 0x100000651 0x4c (by decide) 5 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x100000651 0x4c (by decide) 5 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM64R64Effect,storeResult]; rfl) rfl (fun _ e r => e.agrees.agree (.reg r)
      (by simp [movM64R64Effect]) rfl)

theorem at655 (h : Site parseCode s 0x655) (w : DataWritable s (gpr s 5 + (-64#64)) 8) :
    ∃ t, Compiled.PutBlock s t 0x659 (gpr s 5 + (-64#64)) (gpr s 9) := by
  refine Compiled.putBlock h 0x659 w (gpr s 9)
    (mov_m64_r64_effect_step_data 0x100000655 0x4c (by decide) 1 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x100000655 0x4c (by decide) 1 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM64R64Effect,storeResult]; rfl) rfl (fun _ e r => e.agrees.agree (.reg r)
      (by simp [movM64R64Effect]) rfl)

theorem at662 (h : Site parseCode s 0x662) (w : DataWritable s (gpr s 5 + (-72#64)) 8) :
    ∃ t, Compiled.PutBlock s t 0x666 (gpr s 5 + (-72#64)) (gpr s 2) := by
  refine Compiled.putBlock h 0x666 w (gpr s 2)
    (mov_m64_r64_effect_step_data 0x100000662 0x48 (by decide) 2 (.base 5 (.d8 0xb8)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x100000662 0x48 (by decide) 2 (.base 5 (.d8 0xb8)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM64R64Effect,storeResult]; rfl) rfl (fun _ e r => e.agrees.agree (.reg r)
      (by simp [movM64R64Effect]) rfl)

theorem at666 (h : Site parseCode s 0x666) (w : DataWritable s (gpr s 5 + (-48#64)) 4) :
    ∃ t, Compiled.PutBlock s t 0x66a (gpr s 5 + (-48#64)) (dword s 12) := by
  refine Compiled.putBlock h 0x66a w (dword s 12)
    (mov_m32_r32_effect_step_data 0x100000666 0x44 (by decide) 4 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
    (mov_m32_r32_effect_exact_data 0x100000666 0x44 (by decide) 4 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM32R32Effect,storeResult]; rfl) rfl (fun _ e r => e.agrees.agree (.reg r)
      (by simp [movM32R32Effect]) rfl)

theorem at73b (h : Site parseCode s 0x73b) (w : DataWritable s (gpr s 12 + (gpr s 8 <<< 0) + 0) 1) :
    ∃ t, Compiled.PutByte s t 0x73f (gpr s 12 + (gpr s 8 <<< 0) + 0) (octet s 2) := by
  refine Compiled.put h 0x73f w (octet s 2)
    (mov_m8_r8_rex_effect_step_data 0x10000073b 0x43 (by decide) 2 (.sib 12 (some 8) 0 .none) (by decide) (by decide) (by decide))
    (mov_m8_r8_rex_effect_exact_data 0x10000073b 0x43 (by decide) 2 (.sib 12 (some 8) 0 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM8R8Effect,storeResult]; rfl) rfl (fun _ e r => e.agrees.agree (.reg r)
      (by simp [movM8R8Effect]) rfl)

theorem at7b1 (h : Site parseCode s 0x7b1) (w : DataWritable s (seenAddr) 4) :
    ∃ t, Compiled.PutBlock s t 0x7b8 (seenAddr) (dword s 12) := by
  refine Compiled.putBlock h 0x7b8 w (dword s 12)
    (mov_m32_r32_effect_step_data 0x1000007b1 0x44 (by decide) 4 (.rip 0x1848) (by decide) (by decide) (by decide))
    (mov_m32_r32_effect_exact_data 0x1000007b1 0x44 (by decide) 4 (.rip 0x1848) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM32R32Effect,storeResult]; rfl) rfl (fun _ e r => e.agrees.agree (.reg r)
      (by simp [movM32R32Effect]) rfl)

theorem at7d1 (h : Site parseCode s 0x7d1) (w : DataWritable s (gpr s 8 + (gpr s 2 <<< 0) + 0) 1) :
    ∃ t, Compiled.PutByte s t 0x7d5 (gpr s 8 + (gpr s 2 <<< 0) + 0) (octet s 9) := by
  refine Compiled.put h 0x7d5 w (octet s 9)
    (mov_m8_r8_rex_effect_step_data 0x1000007d1 0x45 (by decide) 1 (.sib 8 (some 2) 0 .none) (by decide) (by decide) (by decide))
    (mov_m8_r8_rex_effect_exact_data 0x1000007d1 0x45 (by decide) 1 (.sib 8 (some 2) 0 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM8R8Effect,storeResult]; rfl) rfl (fun _ e r => e.agrees.agree (.reg r)
      (by simp [movM8R8Effect]) rfl)

end JobChannel.Controller
