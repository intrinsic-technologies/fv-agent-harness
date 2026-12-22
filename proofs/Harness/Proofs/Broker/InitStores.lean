import Harness.Proofs.Broker.InitCode
import Harness.Proofs.Broker.PutBlock
import X86Proofs.Instructions.Mov.Generated.M8R8.Triple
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

theorem ateb5 (h : Site initCode s 0xeb5) (w : DataWritable s (gpr s 7 + (gpr s 0 <<< 0) + 0) 1) :
    ∃ t, PutByte s t 0xeb8 (gpr s 7 + (gpr s 0 <<< 0) + 0) (octet s 1) := by
  refine put h 0xeb8 w (octet s 1)
    (mov_m8_r8_effect_step_data 0x100000eb5 1 (by decide) (.sib 7 (some 0) 0 .none) (by decide) (by decide) (by decide))
    (mov_m8_r8_effect_exact_data 0x100000eb5 1 (by decide) (.sib 7 (some 0) 0 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM8R8Effect,storeResult]; rfl) rfl (fun _ e r => e.agrees.agree (.reg r)
      (by simp [movM8R8Effect]) rfl)

theorem ated5 (h : Site initCode s 0xed5) (w : DataWritable s (gpr s 7 + (gpr s 0 <<< 0) + 48) 1) :
    ∃ t, PutByte s t 0xed9 (gpr s 7 + (gpr s 0 <<< 0) + 48) (octet s 1) := by
  refine put h 0xed9 w (octet s 1)
    (mov_m8_r8_effect_step_data 0x100000ed5 1 (by decide) (.sib 7 (some 0) 0 (.d8 0x30)) (by decide) (by decide) (by decide))
    (mov_m8_r8_effect_exact_data 0x100000ed5 1 (by decide) (.sib 7 (some 0) 0 (.d8 0x30)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM8R8Effect,storeResult]; rfl) rfl (fun _ e r => e.agrees.agree (.reg r)
      (by simp [movM8R8Effect]) rfl)

theorem atf06 (h : Site initCode s 0xf06) (w : DataWritable s (gpr s 7 + 0) 8) :
    ∃ t, PutBlock s t 0xf09 (gpr s 7 + 0) (gpr s 0) := by
  refine putBlock (n := 64) h 0xf09 w (gpr s 0)
    (mov_m64_r64_effect_step_data 0x100000f06 0x48 (by decide) 0 (.base 7 .none) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x100000f06 0x48 (by decide) 0 (.base 7 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM64R64Effect,storeResult]; rfl) rfl (fun _ e r => e.agrees.agree (.reg r)
      (by simp [movM64R64Effect]) rfl)

end Binary

end JobChannel.Broker.Linked
