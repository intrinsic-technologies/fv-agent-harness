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

variable {ed : Edition}

theorem saveb80 [Separate σ] (file : (escapeCode ed).found img) (h : FrameAt img s 0xb80 (n+1) vs) :
    ∃ t, FrameAt img t 0xb81 n (gpr s 5::vs) ∧ Compiled.Pushed s t 0xb81 (gpr s 5) := by
  obtain ⟨t,p⟩ := Compiled.pushReg (h.site file) h.bank.room 0xb81 5 1
    (push_r64_effect_step_data 0x100000b80 0x55 (by unfold PushOpcode; decide))
    (push_r64_effect_exact_data 0x100000b80 0x55 (by unfold PushOpcode; decide)) rfl rfl rfl
  exact ⟨t,h.afterPush p,p⟩

theorem saveb84 [Separate σ] (file : (escapeCode ed).found img) (h : FrameAt img s 0xb84 (n+1) vs) :
    ∃ t, FrameAt img t 0xb86 n (gpr s 15::vs) ∧ Compiled.Pushed s t 0xb86 (gpr s 15) := by
  obtain ⟨t,p⟩ := Compiled.pushReg (h.site file) h.bank.room 0xb86 15 2
    (push_r64_rex_effect_step_data 0x100000b84 0x41 0x57 (by decide) (by unfold PushOpcode; decide))
    (push_r64_rex_effect_exact_data 0x100000b84 0x41 0x57 (by decide) (by unfold PushOpcode; decide)) rfl rfl rfl
  exact ⟨t,h.afterPush p,p⟩

theorem saveb86 [Separate σ] (file : (escapeCode ed).found img) (h : FrameAt img s 0xb86 (n+1) vs) :
    ∃ t, FrameAt img t 0xb88 n (gpr s 14::vs) ∧ Compiled.Pushed s t 0xb88 (gpr s 14) := by
  obtain ⟨t,p⟩ := Compiled.pushReg (h.site file) h.bank.room 0xb88 14 2
    (push_r64_rex_effect_step_data 0x100000b86 0x41 0x56 (by decide) (by unfold PushOpcode; decide))
    (push_r64_rex_effect_exact_data 0x100000b86 0x41 0x56 (by decide) (by unfold PushOpcode; decide)) rfl rfl rfl
  exact ⟨t,h.afterPush p,p⟩

theorem saveb88 [Separate σ] (file : (escapeCode ed).found img) (h : FrameAt img s 0xb88 (n+1) vs) :
    ∃ t, FrameAt img t 0xb8a n (gpr s 13::vs) ∧ Compiled.Pushed s t 0xb8a (gpr s 13) := by
  obtain ⟨t,p⟩ := Compiled.pushReg (h.site file) h.bank.room 0xb8a 13 2
    (push_r64_rex_effect_step_data 0x100000b88 0x41 0x55 (by decide) (by unfold PushOpcode; decide))
    (push_r64_rex_effect_exact_data 0x100000b88 0x41 0x55 (by decide) (by unfold PushOpcode; decide)) rfl rfl rfl
  exact ⟨t,h.afterPush p,p⟩

theorem saveb8a [Separate σ] (file : (escapeCode ed).found img) (h : FrameAt img s 0xb8a (n+1) vs) :
    ∃ t, FrameAt img t 0xb8c n (gpr s 12::vs) ∧ Compiled.Pushed s t 0xb8c (gpr s 12) := by
  obtain ⟨t,p⟩ := Compiled.pushReg (h.site file) h.bank.room 0xb8c 12 2
    (push_r64_rex_effect_step_data 0x100000b8a 0x41 0x54 (by decide) (by unfold PushOpcode; decide))
    (push_r64_rex_effect_exact_data 0x100000b8a 0x41 0x54 (by decide) (by unfold PushOpcode; decide)) rfl rfl rfl
  exact ⟨t,h.afterPush p,p⟩

theorem saveb8c [Separate σ] (file : (escapeCode ed).found img) (h : FrameAt img s 0xb8c (n+1) vs) :
    ∃ t, FrameAt img t 0xb8d n (gpr s 3::vs) ∧ Compiled.Pushed s t 0xb8d (gpr s 3) := by
  obtain ⟨t,p⟩ := Compiled.pushReg (h.site file) h.bank.room 0xb8d 3 1
    (push_r64_effect_step_data 0x100000b8c 0x53 (by unfold PushOpcode; decide))
    (push_r64_effect_exact_data 0x100000b8c 0x53 (by unfold PushOpcode; decide)) rfl rfl rfl
  exact ⟨t,h.afterPush p,p⟩

theorem saveb8d [Separate σ] (file : (escapeCode ed).found img) (h : FrameAt img s 0xb8d (n+1) vs) :
    ∃ t, FrameAt img t 0xb8e n (gpr s 0::vs) ∧ Compiled.Pushed s t 0xb8e (gpr s 0) := by
  obtain ⟨t,p⟩ := Compiled.pushReg (h.site file) h.bank.room 0xb8e 0 1
    (push_r64_effect_step_data 0x100000b8d 0x50 (by unfold PushOpcode; decide))
    (push_r64_effect_exact_data 0x100000b8d 0x50 (by unfold PushOpcode; decide)) rfl rfl rfl
  exact ⟨t,h.afterPush p,p⟩

theorem restorec49 (file : (escapeCode ed).found img) (h : FrameAt img s 0xc49 n (v::vs)) :
    ∃ t, FrameAt img t 0xc4a 0 vs ∧ Compiled.Restored s t 3 v := by
  obtain ⟨t,r,ip,act⟩ := Compiled.popReg (h.site file) h.bank.used.1 0xc4a 3 1
    (pop_r64_effect_step_data 0x100000c49 0x5b (by unfold PopOpcode; decide) (by decide))
    (pop_r64_effect_exact_data 0x100000c49 0x5b (by unfold PopOpcode; decide)) rfl rfl rfl
  exact ⟨t,h.afterPop r ip act⟩

theorem restorec4a (file : (escapeCode ed).found img) (h : FrameAt img s 0xc4a n (v::vs)) :
    ∃ t, FrameAt img t 0xc4c 0 vs ∧ Compiled.Restored s t 12 v := by
  obtain ⟨t,r,ip,act⟩ := Compiled.popReg (h.site file) h.bank.used.1 0xc4c 12 2
    (pop_r64_rex_effect_step_data 0x100000c4a 0x41 0x5c (by decide) (by unfold PopOpcode; decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x100000c4a 0x41 0x5c (by decide) (by unfold PopOpcode; decide)) rfl rfl rfl
  exact ⟨t,h.afterPop r ip act⟩

theorem restorec4c (file : (escapeCode ed).found img) (h : FrameAt img s 0xc4c n (v::vs)) :
    ∃ t, FrameAt img t 0xc4e 0 vs ∧ Compiled.Restored s t 13 v := by
  obtain ⟨t,r,ip,act⟩ := Compiled.popReg (h.site file) h.bank.used.1 0xc4e 13 2
    (pop_r64_rex_effect_step_data 0x100000c4c 0x41 0x5d (by decide) (by unfold PopOpcode; decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x100000c4c 0x41 0x5d (by decide) (by unfold PopOpcode; decide)) rfl rfl rfl
  exact ⟨t,h.afterPop r ip act⟩

theorem restorec4e (file : (escapeCode ed).found img) (h : FrameAt img s 0xc4e n (v::vs)) :
    ∃ t, FrameAt img t 0xc50 0 vs ∧ Compiled.Restored s t 14 v := by
  obtain ⟨t,r,ip,act⟩ := Compiled.popReg (h.site file) h.bank.used.1 0xc50 14 2
    (pop_r64_rex_effect_step_data 0x100000c4e 0x41 0x5e (by decide) (by unfold PopOpcode; decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x100000c4e 0x41 0x5e (by decide) (by unfold PopOpcode; decide)) rfl rfl rfl
  exact ⟨t,h.afterPop r ip act⟩

theorem restorec50 (file : (escapeCode ed).found img) (h : FrameAt img s 0xc50 n (v::vs)) :
    ∃ t, FrameAt img t 0xc52 0 vs ∧ Compiled.Restored s t 15 v := by
  obtain ⟨t,r,ip,act⟩ := Compiled.popReg (h.site file) h.bank.used.1 0xc52 15 2
    (pop_r64_rex_effect_step_data 0x100000c50 0x41 0x5f (by decide) (by unfold PopOpcode; decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x100000c50 0x41 0x5f (by decide) (by unfold PopOpcode; decide)) rfl rfl rfl
  exact ⟨t,h.afterPop r ip act⟩

theorem restorec52 (file : (escapeCode ed).found img) (h : FrameAt img s 0xc52 n (v::vs)) :
    ∃ t, FrameAt img t 0xc53 0 vs ∧ Compiled.Restored s t 5 v := by
  obtain ⟨t,r,ip,act⟩ := Compiled.popReg (h.site file) h.bank.used.1 0xc53 5 1
    (pop_r64_effect_step_data 0x100000c52 0x5d (by unfold PopOpcode; decide) (by decide))
    (pop_r64_effect_exact_data 0x100000c52 0x5d (by unfold PopOpcode; decide)) rfl rfl rfl
  exact ⟨t,h.afterPop r ip act⟩

theorem returnc53 (file : (escapeCode ed).found img)
    (h : FrameAt img s 0xc53 n (v::vs)) (low : v.toNat < memoryLimit σ) :
    ∃ t, Compiled.Retired s t ∧ t.RIP = v := by
  obtain ⟨t,step⟩ := Compiled.ret (h.site file) h.bank.used.1 (by rw [h.bank.top]; exact low) rfl rfl
  exact ⟨t,step,step.rip.trans h.bank.top⟩

end JobChannel.Controller
