import Harness.Proofs.Controller.Frame
import Harness.Proofs.Controller.DriveCode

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

variable {img : ByteArray} {code : Region} {i j n k lo hi pos : Nat}
  {origin a b root : X86.State σ} {x y v : Word} {d data raw : Bytes} {vs : List Word}
variable [DataModel σ] [StackModel σ]

theorem restore455 (file : dispatchCode.found img) (h : FrameAt img s 0x455 n (v::vs)) :
    ∃ t, FrameAt img t 0x456 0 vs ∧ Compiled.Restored s t 3 v := by
  obtain ⟨t,r,ip,act⟩ := Compiled.popReg (h.site file) h.bank.used.1 0x456 3 1
    (pop_r64_effect_step_data 0x100000455 0x5b (by unfold PopOpcode; decide) (by decide))
    (pop_r64_effect_exact_data 0x100000455 0x5b (by unfold PopOpcode; decide)) rfl rfl rfl
  exact ⟨t,h.afterPop r ip act⟩

theorem restore456 (file : dispatchCode.found img) (h : FrameAt img s 0x456 n (v::vs)) :
    ∃ t, FrameAt img t 0x458 0 vs ∧ Compiled.Restored s t 12 v := by
  obtain ⟨t,r,ip,act⟩ := Compiled.popReg (h.site file) h.bank.used.1 0x458 12 2
    (pop_r64_rex_effect_step_data 0x100000456 0x41 0x5c (by decide) (by unfold PopOpcode; decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x100000456 0x41 0x5c (by decide) (by unfold PopOpcode; decide)) rfl rfl rfl
  exact ⟨t,h.afterPop r ip act⟩

theorem restore458 (file : dispatchCode.found img) (h : FrameAt img s 0x458 n (v::vs)) :
    ∃ t, FrameAt img t 0x45a 0 vs ∧ Compiled.Restored s t 13 v := by
  obtain ⟨t,r,ip,act⟩ := Compiled.popReg (h.site file) h.bank.used.1 0x45a 13 2
    (pop_r64_rex_effect_step_data 0x100000458 0x41 0x5d (by decide) (by unfold PopOpcode; decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x100000458 0x41 0x5d (by decide) (by unfold PopOpcode; decide)) rfl rfl rfl
  exact ⟨t,h.afterPop r ip act⟩

theorem restore45a (file : dispatchCode.found img) (h : FrameAt img s 0x45a n (v::vs)) :
    ∃ t, FrameAt img t 0x45c 0 vs ∧ Compiled.Restored s t 14 v := by
  obtain ⟨t,r,ip,act⟩ := Compiled.popReg (h.site file) h.bank.used.1 0x45c 14 2
    (pop_r64_rex_effect_step_data 0x10000045a 0x41 0x5e (by decide) (by unfold PopOpcode; decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x10000045a 0x41 0x5e (by decide) (by unfold PopOpcode; decide)) rfl rfl rfl
  exact ⟨t,h.afterPop r ip act⟩

theorem restore45c (file : dispatchCode.found img) (h : FrameAt img s 0x45c n (v::vs)) :
    ∃ t, FrameAt img t 0x45e 0 vs ∧ Compiled.Restored s t 15 v := by
  obtain ⟨t,r,ip,act⟩ := Compiled.popReg (h.site file) h.bank.used.1 0x45e 15 2
    (pop_r64_rex_effect_step_data 0x10000045c 0x41 0x5f (by decide) (by unfold PopOpcode; decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x10000045c 0x41 0x5f (by decide) (by unfold PopOpcode; decide)) rfl rfl rfl
  exact ⟨t,h.afterPop r ip act⟩

theorem restore45e (file : dispatchCode.found img) (h : FrameAt img s 0x45e n (v::vs)) :
    ∃ t, FrameAt img t 0x45f 0 vs ∧ Compiled.Restored s t 5 v := by
  obtain ⟨t,r,ip,act⟩ := Compiled.popReg (h.site file) h.bank.used.1 0x45f 5 1
    (pop_r64_effect_step_data 0x10000045e 0x5d (by unfold PopOpcode; decide) (by decide))
    (pop_r64_effect_exact_data 0x10000045e 0x5d (by unfold PopOpcode; decide)) rfl rfl rfl
  exact ⟨t,h.afterPop r ip act⟩

theorem return45f (file : dispatchCode.found img)
    (h : FrameAt img s 0x45f n (v::vs)) (low : v.toNat < memoryLimit σ) :
    ∃ t, Compiled.Retired s t ∧ t.RIP = v := by
  obtain ⟨t,step⟩ := Compiled.ret (h.site file) h.bank.used.1 (by rw [h.bank.top]; exact low) rfl rfl
  exact ⟨t,step,step.rip.trans h.bank.top⟩

end JobChannel.Controller
