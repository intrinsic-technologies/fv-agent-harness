import Harness.Proofs.Broker.WipeSites
import Harness.Proofs.Broker.Fill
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

theorem at600 (h : Site wipeCode s 0x600) (w : DataWritable s (gpr s 7 + (gpr s 0 <<< 0) + 0) 1) :
    ∃ t, PutByte s t 0x604 (gpr s 7 + (gpr s 0 <<< 0) + 0) (0) := by
  refine put h 0x604 w (0)
    (mov_m8_imm8_effect_step_data 0x100000600 (.sib 7 (some 0) 0 .none) (by decide) (by decide) (by decide) 0x0)
    (mov_m8_imm8_effect_exact_data 0x100000600 (.sib 7 (some 0) 0 .none) (by decide) (by decide) (by decide) 0x0)
    ⟨h.rip,w⟩ rfl rfl (by rw [movM8Imm8Effect,storeResult]; rfl) rfl (fun _ e r => e.agrees.agree (.reg r)
      (by simp [movM8Imm8Effect]) rfl)

end Binary

end JobChannel.Broker.Linked
