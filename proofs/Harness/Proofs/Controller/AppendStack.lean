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
variable [DataModel σ] [StackModel σ]

theorem save460 [Separate σ] (file : appendCode.found img) (h : FrameAt img s 0x460 (n+1) vs) :
    ∃ t, FrameAt img t 0x461 n (gpr s 5::vs) ∧ Compiled.Pushed s t 0x461 (gpr s 5) := by
  obtain ⟨t,p⟩ := Compiled.pushReg (h.site file) h.bank.room 0x461 5 1
    (push_r64_effect_step_data 0x100000460 0x55 (by unfold PushOpcode; decide))
    (push_r64_effect_exact_data 0x100000460 0x55 (by unfold PushOpcode; decide)) rfl rfl rfl
  exact ⟨t,h.afterPush p,p⟩

theorem restore4b2 (file : appendCode.found img) (h : FrameAt img s 0x4b2 n (v::vs)) :
    ∃ t, FrameAt img t 0x4b3 0 vs ∧ Compiled.Restored s t 5 v := by
  obtain ⟨t,r,ip,act⟩ := Compiled.popReg (h.site file) h.bank.used.1 0x4b3 5 1
    (pop_r64_effect_step_data 0x1000004b2 0x5d (by unfold PopOpcode; decide) (by decide))
    (pop_r64_effect_exact_data 0x1000004b2 0x5d (by unfold PopOpcode; decide)) rfl rfl rfl
  exact ⟨t,h.afterPop r ip act⟩

theorem return4b3 (file : appendCode.found img)
    (h : FrameAt img s 0x4b3 n (v::vs)) (low : v.toNat < memoryLimit σ) :
    ∃ t, Compiled.Retired s t ∧ t.RIP = v := by
  obtain ⟨t,step⟩ := Compiled.ret (h.site file) h.bank.used.1 (by rw [h.bank.top]; exact low) rfl rfl
  exact ⟨t,step,step.rip.trans h.bank.top⟩

end JobChannel.Controller
