import Harness.Proofs.Controller.FirstCode
import Harness.Proofs.Controller.Frame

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
variable {ed : Edition}
variable [DataModel σ] [StackModel σ]

theorem save20 [Separate σ] (file : prologue.found img) (h : FrameAt img s 0x20 (n+1) vs) :
    ∃ t, FrameAt img t 0x21 n (gpr s 5::vs) ∧ Compiled.Pushed s t 0x21 (gpr s 5) := by
  obtain ⟨t,p⟩ := Compiled.pushReg (h.site file) h.bank.room 0x21 5 1
    (push_r64_effect_step_data 0x100000020 0x55 (by unfold PushOpcode; decide))
    (push_r64_effect_exact_data 0x100000020 0x55 (by unfold PushOpcode; decide)) rfl rfl rfl
  exact ⟨t,h.afterPush p,p⟩

theorem save24 [Separate σ] (file : prologue.found img) (h : FrameAt img s 0x24 (n+1) vs) :
    ∃ t, FrameAt img t 0x26 n (gpr s 15::vs) ∧ Compiled.Pushed s t 0x26 (gpr s 15) := by
  obtain ⟨t,p⟩ := Compiled.pushReg (h.site file) h.bank.room 0x26 15 2
    (push_r64_rex_effect_step_data 0x100000024 0x41 0x57 (by decide) (by unfold PushOpcode; decide))
    (push_r64_rex_effect_exact_data 0x100000024 0x41 0x57 (by decide) (by unfold PushOpcode; decide)) rfl rfl rfl
  exact ⟨t,h.afterPush p,p⟩

theorem save26 [Separate σ] (file : prologue.found img) (h : FrameAt img s 0x26 (n+1) vs) :
    ∃ t, FrameAt img t 0x28 n (gpr s 14::vs) ∧ Compiled.Pushed s t 0x28 (gpr s 14) := by
  obtain ⟨t,p⟩ := Compiled.pushReg (h.site file) h.bank.room 0x28 14 2
    (push_r64_rex_effect_step_data 0x100000026 0x41 0x56 (by decide) (by unfold PushOpcode; decide))
    (push_r64_rex_effect_exact_data 0x100000026 0x41 0x56 (by decide) (by unfold PushOpcode; decide)) rfl rfl rfl
  exact ⟨t,h.afterPush p,p⟩

theorem save28 [Separate σ] (file : prologue.found img) (h : FrameAt img s 0x28 (n+1) vs) :
    ∃ t, FrameAt img t 0x2a n (gpr s 13::vs) ∧ Compiled.Pushed s t 0x2a (gpr s 13) := by
  obtain ⟨t,p⟩ := Compiled.pushReg (h.site file) h.bank.room 0x2a 13 2
    (push_r64_rex_effect_step_data 0x100000028 0x41 0x55 (by decide) (by unfold PushOpcode; decide))
    (push_r64_rex_effect_exact_data 0x100000028 0x41 0x55 (by decide) (by unfold PushOpcode; decide)) rfl rfl rfl
  exact ⟨t,h.afterPush p,p⟩

theorem save2a [Separate σ] (file : prologue.found img) (h : FrameAt img s 0x2a (n+1) vs) :
    ∃ t, FrameAt img t 0x2c n (gpr s 12::vs) ∧ Compiled.Pushed s t 0x2c (gpr s 12) := by
  obtain ⟨t,p⟩ := Compiled.pushReg (h.site file) h.bank.room 0x2c 12 2
    (push_r64_rex_effect_step_data 0x10000002a 0x41 0x54 (by decide) (by unfold PushOpcode; decide))
    (push_r64_rex_effect_exact_data 0x10000002a 0x41 0x54 (by decide) (by unfold PushOpcode; decide)) rfl rfl rfl
  exact ⟨t,h.afterPush p,p⟩

theorem save2c [Separate σ] (file : prologue.found img) (h : FrameAt img s 0x2c (n+1) vs) :
    ∃ t, FrameAt img t 0x2d n (gpr s 3::vs) ∧ Compiled.Pushed s t 0x2d (gpr s 3) := by
  obtain ⟨t,p⟩ := Compiled.pushReg (h.site file) h.bank.room 0x2d 3 1
    (push_r64_effect_step_data 0x10000002c 0x53 (by unfold PushOpcode; decide))
    (push_r64_effect_exact_data 0x10000002c 0x53 (by unfold PushOpcode; decide)) rfl rfl rfl
  exact ⟨t,h.afterPush p,p⟩

theorem invoke51 [Separate σ] (file : prefixCode.found img)
    (h : FrameAt img s 0x51 (n+1) vs) :
    ∃ t, FrameAt img t 0x460 n (pcAt 0x56::vs) ∧ Compiled.Pushed s t 0x460 (pcAt 0x56) := by
  obtain ⟨t,p⟩ := Compiled.direct (h.site file) h.bank.room 0x460 0x56 0x40a
    rfl rfl rfl rfl (by decide)
  exact ⟨t,h.afterPush p,p⟩

theorem invoke9b [Separate σ] (file : sendCode.found img)
    (h : FrameAt img s 0x9b (n+1) vs) :
    ∃ t, FrameAt img t 0x460 n (pcAt 0xa0::vs) ∧ Compiled.Pushed s t 0x460 (pcAt 0xa0) := by
  obtain ⟨t,p⟩ := Compiled.direct (h.site file) h.bank.room 0x460 0xa0 0x3c0
    rfl rfl rfl rfl (by decide)
  exact ⟨t,h.afterPush p,p⟩

theorem invokeee [Separate σ] (file : sendCode.found img)
    (h : FrameAt img s 0xee (n+1) vs) :
    ∃ t, FrameAt img t 0xb00 n (pcAt 0xf3::vs) ∧ Compiled.Pushed s t 0xb00 (pcAt 0xf3) := by
  obtain ⟨t,p⟩ := Compiled.direct (h.site file) h.bank.room 0xb00 0xf3 0xa0d
    rfl rfl rfl rfl (by decide)
  exact ⟨t,h.afterPush p,p⟩

theorem invoke11f [Separate σ] (file : sendCode.found img)
    (h : FrameAt img s 0x11f (n+1) vs) :
    ∃ t, FrameAt img t 0xb00 n (pcAt 0x124::vs) ∧ Compiled.Pushed s t 0xb00 (pcAt 0x124) := by
  obtain ⟨t,p⟩ := Compiled.direct (h.site file) h.bank.room 0xb00 0x124 0x9dc
    rfl rfl rfl rfl (by decide)
  exact ⟨t,h.afterPush p,p⟩

theorem invoke141 [Separate σ] (file : sendCode.found img)
    (h : FrameAt img s 0x141 (n+1) vs) :
    ∃ t, FrameAt img t 0xb00 n (pcAt 0x146::vs) ∧ Compiled.Pushed s t 0xb00 (pcAt 0x146) := by
  obtain ⟨t,p⟩ := Compiled.direct (h.site file) h.bank.room 0xb00 0x146 0x9ba
    rfl rfl rfl rfl (by decide)
  exact ⟨t,h.afterPush p,p⟩

end JobChannel.Controller
