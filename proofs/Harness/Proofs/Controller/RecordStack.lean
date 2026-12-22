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

theorem save840 [Separate σ] (file : (recordCode ed).found img) (h : FrameAt img s 0x840 (n+1) vs) :
    ∃ t, FrameAt img t 0x841 n (gpr s 5::vs) ∧ Compiled.Pushed s t 0x841 (gpr s 5) := by
  obtain ⟨t,p⟩ := Compiled.pushReg (h.site file) h.bank.room 0x841 5 1
    (push_r64_effect_step_data 0x100000840 0x55 (by unfold PushOpcode; decide))
    (push_r64_effect_exact_data 0x100000840 0x55 (by unfold PushOpcode; decide)) rfl rfl rfl
  exact ⟨t,h.afterPush p,p⟩

theorem save844 [Separate σ] (file : (recordCode ed).found img) (h : FrameAt img s 0x844 (n+1) vs) :
    ∃ t, FrameAt img t 0x846 n (gpr s 15::vs) ∧ Compiled.Pushed s t 0x846 (gpr s 15) := by
  obtain ⟨t,p⟩ := Compiled.pushReg (h.site file) h.bank.room 0x846 15 2
    (push_r64_rex_effect_step_data 0x100000844 0x41 0x57 (by decide) (by unfold PushOpcode; decide))
    (push_r64_rex_effect_exact_data 0x100000844 0x41 0x57 (by decide) (by unfold PushOpcode; decide)) rfl rfl rfl
  exact ⟨t,h.afterPush p,p⟩

theorem save846 [Separate σ] (file : (recordCode ed).found img) (h : FrameAt img s 0x846 (n+1) vs) :
    ∃ t, FrameAt img t 0x848 n (gpr s 14::vs) ∧ Compiled.Pushed s t 0x848 (gpr s 14) := by
  obtain ⟨t,p⟩ := Compiled.pushReg (h.site file) h.bank.room 0x848 14 2
    (push_r64_rex_effect_step_data 0x100000846 0x41 0x56 (by decide) (by unfold PushOpcode; decide))
    (push_r64_rex_effect_exact_data 0x100000846 0x41 0x56 (by decide) (by unfold PushOpcode; decide)) rfl rfl rfl
  exact ⟨t,h.afterPush p,p⟩

theorem save848 [Separate σ] (file : (recordCode ed).found img) (h : FrameAt img s 0x848 (n+1) vs) :
    ∃ t, FrameAt img t 0x84a n (gpr s 13::vs) ∧ Compiled.Pushed s t 0x84a (gpr s 13) := by
  obtain ⟨t,p⟩ := Compiled.pushReg (h.site file) h.bank.room 0x84a 13 2
    (push_r64_rex_effect_step_data 0x100000848 0x41 0x55 (by decide) (by unfold PushOpcode; decide))
    (push_r64_rex_effect_exact_data 0x100000848 0x41 0x55 (by decide) (by unfold PushOpcode; decide)) rfl rfl rfl
  exact ⟨t,h.afterPush p,p⟩

theorem save84a [Separate σ] (file : (recordCode ed).found img) (h : FrameAt img s 0x84a (n+1) vs) :
    ∃ t, FrameAt img t 0x84c n (gpr s 12::vs) ∧ Compiled.Pushed s t 0x84c (gpr s 12) := by
  obtain ⟨t,p⟩ := Compiled.pushReg (h.site file) h.bank.room 0x84c 12 2
    (push_r64_rex_effect_step_data 0x10000084a 0x41 0x54 (by decide) (by unfold PushOpcode; decide))
    (push_r64_rex_effect_exact_data 0x10000084a 0x41 0x54 (by decide) (by unfold PushOpcode; decide)) rfl rfl rfl
  exact ⟨t,h.afterPush p,p⟩

theorem save84c [Separate σ] (file : (recordCode ed).found img) (h : FrameAt img s 0x84c (n+1) vs) :
    ∃ t, FrameAt img t 0x84d n (gpr s 3::vs) ∧ Compiled.Pushed s t 0x84d (gpr s 3) := by
  obtain ⟨t,p⟩ := Compiled.pushReg (h.site file) h.bank.room 0x84d 3 1
    (push_r64_effect_step_data 0x10000084c 0x53 (by unfold PushOpcode; decide))
    (push_r64_effect_exact_data 0x10000084c 0x53 (by unfold PushOpcode; decide)) rfl rfl rfl
  exact ⟨t,h.afterPush p,p⟩

theorem save84d [Separate σ] (file : (recordCode ed).found img) (h : FrameAt img s 0x84d (n+1) vs) :
    ∃ t, FrameAt img t 0x84e n (gpr s 0::vs) ∧ Compiled.Pushed s t 0x84e (gpr s 0) := by
  obtain ⟨t,p⟩ := Compiled.pushReg (h.site file) h.bank.room 0x84e 0 1
    (push_r64_effect_step_data 0x10000084d 0x50 (by unfold PushOpcode; decide))
    (push_r64_effect_exact_data 0x10000084d 0x50 (by unfold PushOpcode; decide)) rfl rfl rfl
  exact ⟨t,h.afterPush p,p⟩

theorem restore8a0 (file : (recordCode ed).found img) (h : FrameAt img s 0x8a0 n (v::vs)) :
    ∃ t, FrameAt img t 0x8a1 0 vs ∧ Compiled.Restored s t 3 v := by
  obtain ⟨t,r,ip,act⟩ := Compiled.popReg (h.site file) h.bank.used.1 0x8a1 3 1
    (pop_r64_effect_step_data 0x1000008a0 0x5b (by unfold PopOpcode; decide) (by decide))
    (pop_r64_effect_exact_data 0x1000008a0 0x5b (by unfold PopOpcode; decide)) rfl rfl rfl
  exact ⟨t,h.afterPop r ip act⟩

theorem restore8a1 (file : (recordCode ed).found img) (h : FrameAt img s 0x8a1 n (v::vs)) :
    ∃ t, FrameAt img t 0x8a3 0 vs ∧ Compiled.Restored s t 12 v := by
  obtain ⟨t,r,ip,act⟩ := Compiled.popReg (h.site file) h.bank.used.1 0x8a3 12 2
    (pop_r64_rex_effect_step_data 0x1000008a1 0x41 0x5c (by decide) (by unfold PopOpcode; decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x1000008a1 0x41 0x5c (by decide) (by unfold PopOpcode; decide)) rfl rfl rfl
  exact ⟨t,h.afterPop r ip act⟩

theorem restore8a3 (file : (recordCode ed).found img) (h : FrameAt img s 0x8a3 n (v::vs)) :
    ∃ t, FrameAt img t 0x8a5 0 vs ∧ Compiled.Restored s t 13 v := by
  obtain ⟨t,r,ip,act⟩ := Compiled.popReg (h.site file) h.bank.used.1 0x8a5 13 2
    (pop_r64_rex_effect_step_data 0x1000008a3 0x41 0x5d (by decide) (by unfold PopOpcode; decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x1000008a3 0x41 0x5d (by decide) (by unfold PopOpcode; decide)) rfl rfl rfl
  exact ⟨t,h.afterPop r ip act⟩

theorem restore8a5 (file : (recordCode ed).found img) (h : FrameAt img s 0x8a5 n (v::vs)) :
    ∃ t, FrameAt img t 0x8a7 0 vs ∧ Compiled.Restored s t 14 v := by
  obtain ⟨t,r,ip,act⟩ := Compiled.popReg (h.site file) h.bank.used.1 0x8a7 14 2
    (pop_r64_rex_effect_step_data 0x1000008a5 0x41 0x5e (by decide) (by unfold PopOpcode; decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x1000008a5 0x41 0x5e (by decide) (by unfold PopOpcode; decide)) rfl rfl rfl
  exact ⟨t,h.afterPop r ip act⟩

theorem restore8a7 (file : (recordCode ed).found img) (h : FrameAt img s 0x8a7 n (v::vs)) :
    ∃ t, FrameAt img t 0x8a9 0 vs ∧ Compiled.Restored s t 15 v := by
  obtain ⟨t,r,ip,act⟩ := Compiled.popReg (h.site file) h.bank.used.1 0x8a9 15 2
    (pop_r64_rex_effect_step_data 0x1000008a7 0x41 0x5f (by decide) (by unfold PopOpcode; decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x1000008a7 0x41 0x5f (by decide) (by unfold PopOpcode; decide)) rfl rfl rfl
  exact ⟨t,h.afterPop r ip act⟩

theorem restore8a9 (file : (recordCode ed).found img) (h : FrameAt img s 0x8a9 n (v::vs)) :
    ∃ t, FrameAt img t 0x8aa 0 vs ∧ Compiled.Restored s t 5 v := by
  obtain ⟨t,r,ip,act⟩ := Compiled.popReg (h.site file) h.bank.used.1 0x8aa 5 1
    (pop_r64_effect_step_data 0x1000008a9 0x5d (by unfold PopOpcode; decide) (by decide))
    (pop_r64_effect_exact_data 0x1000008a9 0x5d (by unfold PopOpcode; decide)) rfl rfl rfl
  exact ⟨t,h.afterPop r ip act⟩

theorem restore9e0 (file : (recordCode ed).found img) (h : FrameAt img s 0x9e0 n (v::vs)) :
    ∃ t, FrameAt img t 0x9e1 0 vs ∧ Compiled.Restored s t 3 v := by
  obtain ⟨t,r,ip,act⟩ := Compiled.popReg (h.site file) h.bank.used.1 0x9e1 3 1
    (pop_r64_effect_step_data 0x1000009e0 0x5b (by unfold PopOpcode; decide) (by decide))
    (pop_r64_effect_exact_data 0x1000009e0 0x5b (by unfold PopOpcode; decide)) rfl rfl rfl
  exact ⟨t,h.afterPop r ip act⟩

theorem restore9e1 (file : (recordCode ed).found img) (h : FrameAt img s 0x9e1 n (v::vs)) :
    ∃ t, FrameAt img t 0x9e3 0 vs ∧ Compiled.Restored s t 12 v := by
  obtain ⟨t,r,ip,act⟩ := Compiled.popReg (h.site file) h.bank.used.1 0x9e3 12 2
    (pop_r64_rex_effect_step_data 0x1000009e1 0x41 0x5c (by decide) (by unfold PopOpcode; decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x1000009e1 0x41 0x5c (by decide) (by unfold PopOpcode; decide)) rfl rfl rfl
  exact ⟨t,h.afterPop r ip act⟩

theorem restore9e3 (file : (recordCode ed).found img) (h : FrameAt img s 0x9e3 n (v::vs)) :
    ∃ t, FrameAt img t 0x9e5 0 vs ∧ Compiled.Restored s t 13 v := by
  obtain ⟨t,r,ip,act⟩ := Compiled.popReg (h.site file) h.bank.used.1 0x9e5 13 2
    (pop_r64_rex_effect_step_data 0x1000009e3 0x41 0x5d (by decide) (by unfold PopOpcode; decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x1000009e3 0x41 0x5d (by decide) (by unfold PopOpcode; decide)) rfl rfl rfl
  exact ⟨t,h.afterPop r ip act⟩

theorem restore9e5 (file : (recordCode ed).found img) (h : FrameAt img s 0x9e5 n (v::vs)) :
    ∃ t, FrameAt img t 0x9e7 0 vs ∧ Compiled.Restored s t 14 v := by
  obtain ⟨t,r,ip,act⟩ := Compiled.popReg (h.site file) h.bank.used.1 0x9e7 14 2
    (pop_r64_rex_effect_step_data 0x1000009e5 0x41 0x5e (by decide) (by unfold PopOpcode; decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x1000009e5 0x41 0x5e (by decide) (by unfold PopOpcode; decide)) rfl rfl rfl
  exact ⟨t,h.afterPop r ip act⟩

theorem restore9e7 (file : (recordCode ed).found img) (h : FrameAt img s 0x9e7 n (v::vs)) :
    ∃ t, FrameAt img t 0x9e9 0 vs ∧ Compiled.Restored s t 15 v := by
  obtain ⟨t,r,ip,act⟩ := Compiled.popReg (h.site file) h.bank.used.1 0x9e9 15 2
    (pop_r64_rex_effect_step_data 0x1000009e7 0x41 0x5f (by decide) (by unfold PopOpcode; decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x1000009e7 0x41 0x5f (by decide) (by unfold PopOpcode; decide)) rfl rfl rfl
  exact ⟨t,h.afterPop r ip act⟩

theorem restore9e9 (file : (recordCode ed).found img) (h : FrameAt img s 0x9e9 n (v::vs)) :
    ∃ t, FrameAt img t 0x9ea 0 vs ∧ Compiled.Restored s t 5 v := by
  obtain ⟨t,r,ip,act⟩ := Compiled.popReg (h.site file) h.bank.used.1 0x9ea 5 1
    (pop_r64_effect_step_data 0x1000009e9 0x5d (by unfold PopOpcode; decide) (by decide))
    (pop_r64_effect_exact_data 0x1000009e9 0x5d (by unfold PopOpcode; decide)) rfl rfl rfl
  exact ⟨t,h.afterPop r ip act⟩

theorem return9ea (file : (recordCode ed).found img)
    (h : FrameAt img s 0x9ea n (v::vs)) (low : v.toNat < memoryLimit σ) :
    ∃ t, Compiled.Retired s t ∧ t.RIP = v := by
  obtain ⟨t,step⟩ := Compiled.ret (h.site file) h.bank.used.1 (by rw [h.bank.top]; exact low) rfl rfl
  exact ⟨t,step,step.rip.trans h.bank.top⟩

end JobChannel.Controller
