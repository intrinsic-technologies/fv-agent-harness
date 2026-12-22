import Harness.Proofs.Controller.Frame
import Harness.Proofs.Controller.ParseCode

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

theorem save4da [Separate σ] (file : parseCode.found img) (h : FrameAt img s 0x4da (n+1) vs) :
    ∃ t, FrameAt img t 0x4db n (gpr s 5::vs) ∧ Compiled.Pushed s t 0x4db (gpr s 5) := by
  obtain ⟨t,p⟩ := Compiled.pushReg (h.site file) h.bank.room 0x4db 5 1
    (push_r64_effect_step_data 0x1000004da 0x55 (by unfold PushOpcode; decide))
    (push_r64_effect_exact_data 0x1000004da 0x55 (by unfold PushOpcode; decide)) rfl rfl rfl
  exact ⟨t,h.afterPush p,p⟩

theorem save4de [Separate σ] (file : parseCode.found img) (h : FrameAt img s 0x4de (n+1) vs) :
    ∃ t, FrameAt img t 0x4e0 n (gpr s 15::vs) ∧ Compiled.Pushed s t 0x4e0 (gpr s 15) := by
  obtain ⟨t,p⟩ := Compiled.pushReg (h.site file) h.bank.room 0x4e0 15 2
    (push_r64_rex_effect_step_data 0x1000004de 0x41 0x57 (by decide) (by unfold PushOpcode; decide))
    (push_r64_rex_effect_exact_data 0x1000004de 0x41 0x57 (by decide) (by unfold PushOpcode; decide)) rfl rfl rfl
  exact ⟨t,h.afterPush p,p⟩

theorem save4e0 [Separate σ] (file : parseCode.found img) (h : FrameAt img s 0x4e0 (n+1) vs) :
    ∃ t, FrameAt img t 0x4e2 n (gpr s 14::vs) ∧ Compiled.Pushed s t 0x4e2 (gpr s 14) := by
  obtain ⟨t,p⟩ := Compiled.pushReg (h.site file) h.bank.room 0x4e2 14 2
    (push_r64_rex_effect_step_data 0x1000004e0 0x41 0x56 (by decide) (by unfold PushOpcode; decide))
    (push_r64_rex_effect_exact_data 0x1000004e0 0x41 0x56 (by decide) (by unfold PushOpcode; decide)) rfl rfl rfl
  exact ⟨t,h.afterPush p,p⟩

theorem save4e2 [Separate σ] (file : parseCode.found img) (h : FrameAt img s 0x4e2 (n+1) vs) :
    ∃ t, FrameAt img t 0x4e4 n (gpr s 13::vs) ∧ Compiled.Pushed s t 0x4e4 (gpr s 13) := by
  obtain ⟨t,p⟩ := Compiled.pushReg (h.site file) h.bank.room 0x4e4 13 2
    (push_r64_rex_effect_step_data 0x1000004e2 0x41 0x55 (by decide) (by unfold PushOpcode; decide))
    (push_r64_rex_effect_exact_data 0x1000004e2 0x41 0x55 (by decide) (by unfold PushOpcode; decide)) rfl rfl rfl
  exact ⟨t,h.afterPush p,p⟩

theorem save4e4 [Separate σ] (file : parseCode.found img) (h : FrameAt img s 0x4e4 (n+1) vs) :
    ∃ t, FrameAt img t 0x4e6 n (gpr s 12::vs) ∧ Compiled.Pushed s t 0x4e6 (gpr s 12) := by
  obtain ⟨t,p⟩ := Compiled.pushReg (h.site file) h.bank.room 0x4e6 12 2
    (push_r64_rex_effect_step_data 0x1000004e4 0x41 0x54 (by decide) (by unfold PushOpcode; decide))
    (push_r64_rex_effect_exact_data 0x1000004e4 0x41 0x54 (by decide) (by unfold PushOpcode; decide)) rfl rfl rfl
  exact ⟨t,h.afterPush p,p⟩

theorem save4e6 [Separate σ] (file : parseCode.found img) (h : FrameAt img s 0x4e6 (n+1) vs) :
    ∃ t, FrameAt img t 0x4e7 n (gpr s 3::vs) ∧ Compiled.Pushed s t 0x4e7 (gpr s 3) := by
  obtain ⟨t,p⟩ := Compiled.pushReg (h.site file) h.bank.room 0x4e7 3 1
    (push_r64_effect_step_data 0x1000004e6 0x53 (by unfold PushOpcode; decide))
    (push_r64_effect_exact_data 0x1000004e6 0x53 (by unfold PushOpcode; decide)) rfl rfl rfl
  exact ⟨t,h.afterPush p,p⟩

theorem restore827 (file : parseCode.found img) (h : FrameAt img s 0x827 n (v::vs)) :
    ∃ t, FrameAt img t 0x828 0 vs ∧ Compiled.Restored s t 3 v := by
  obtain ⟨t,r,ip,act⟩ := Compiled.popReg (h.site file) h.bank.used.1 0x828 3 1
    (pop_r64_effect_step_data 0x100000827 0x5b (by unfold PopOpcode; decide) (by decide))
    (pop_r64_effect_exact_data 0x100000827 0x5b (by unfold PopOpcode; decide)) rfl rfl rfl
  exact ⟨t,h.afterPop r ip act⟩

theorem restore828 (file : parseCode.found img) (h : FrameAt img s 0x828 n (v::vs)) :
    ∃ t, FrameAt img t 0x82a 0 vs ∧ Compiled.Restored s t 12 v := by
  obtain ⟨t,r,ip,act⟩ := Compiled.popReg (h.site file) h.bank.used.1 0x82a 12 2
    (pop_r64_rex_effect_step_data 0x100000828 0x41 0x5c (by decide) (by unfold PopOpcode; decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x100000828 0x41 0x5c (by decide) (by unfold PopOpcode; decide)) rfl rfl rfl
  exact ⟨t,h.afterPop r ip act⟩

theorem restore82a (file : parseCode.found img) (h : FrameAt img s 0x82a n (v::vs)) :
    ∃ t, FrameAt img t 0x82c 0 vs ∧ Compiled.Restored s t 13 v := by
  obtain ⟨t,r,ip,act⟩ := Compiled.popReg (h.site file) h.bank.used.1 0x82c 13 2
    (pop_r64_rex_effect_step_data 0x10000082a 0x41 0x5d (by decide) (by unfold PopOpcode; decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x10000082a 0x41 0x5d (by decide) (by unfold PopOpcode; decide)) rfl rfl rfl
  exact ⟨t,h.afterPop r ip act⟩

theorem restore82c (file : parseCode.found img) (h : FrameAt img s 0x82c n (v::vs)) :
    ∃ t, FrameAt img t 0x82e 0 vs ∧ Compiled.Restored s t 14 v := by
  obtain ⟨t,r,ip,act⟩ := Compiled.popReg (h.site file) h.bank.used.1 0x82e 14 2
    (pop_r64_rex_effect_step_data 0x10000082c 0x41 0x5e (by decide) (by unfold PopOpcode; decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x10000082c 0x41 0x5e (by decide) (by unfold PopOpcode; decide)) rfl rfl rfl
  exact ⟨t,h.afterPop r ip act⟩

theorem restore82e (file : parseCode.found img) (h : FrameAt img s 0x82e n (v::vs)) :
    ∃ t, FrameAt img t 0x830 0 vs ∧ Compiled.Restored s t 15 v := by
  obtain ⟨t,r,ip,act⟩ := Compiled.popReg (h.site file) h.bank.used.1 0x830 15 2
    (pop_r64_rex_effect_step_data 0x10000082e 0x41 0x5f (by decide) (by unfold PopOpcode; decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x10000082e 0x41 0x5f (by decide) (by unfold PopOpcode; decide)) rfl rfl rfl
  exact ⟨t,h.afterPop r ip act⟩

theorem restore830 (file : parseCode.found img) (h : FrameAt img s 0x830 n (v::vs)) :
    ∃ t, FrameAt img t 0x831 0 vs ∧ Compiled.Restored s t 5 v := by
  obtain ⟨t,r,ip,act⟩ := Compiled.popReg (h.site file) h.bank.used.1 0x831 5 1
    (pop_r64_effect_step_data 0x100000830 0x5d (by unfold PopOpcode; decide) (by decide))
    (pop_r64_effect_exact_data 0x100000830 0x5d (by unfold PopOpcode; decide)) rfl rfl rfl
  exact ⟨t,h.afterPop r ip act⟩

theorem return831 (file : parseCode.found img)
    (h : FrameAt img s 0x831 n (v::vs)) (low : v.toNat < memoryLimit σ) :
    ∃ t, Compiled.Retired s t ∧ t.RIP = v := by
  obtain ⟨t,step⟩ := Compiled.ret (h.site file) h.bank.used.1 (by rw [h.bank.top]; exact low) rfl rfl
  exact ⟨t,step,step.rip.trans h.bank.top⟩

end JobChannel.Controller
