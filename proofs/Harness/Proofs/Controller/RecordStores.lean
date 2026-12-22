import Harness.Proofs.Controller.DriveCode
import Harness.Proofs.Broker.Fill
import Harness.Proofs.Broker.PutBlock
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

variable [DataModel σ] {ed : Edition}

theorem at8b2 (h : Site (recordCode ed) s 0x8b2) (w : DataWritable s (gpr s 5 + (-44#64)) 4) :
    ∃ t, Compiled.PutBlock s t 0x8b5 (gpr s 5 + (-44#64)) (dword s 2) := by
  refine Compiled.putBlock h 0x8b5 w (dword s 2)
    (mov_m32_r32_low_effect_step_data 0x1000008b2 2 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide))
    (mov_m32_r32_low_effect_exact_data 0x1000008b2 2 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM32R32LowEffect,storeResult]; rfl) rfl (fun _ e r => e.agrees.agree (.reg r)
      (by simp [movM32R32LowEffect]) rfl)

end JobChannel.Controller
