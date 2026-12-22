import Harness.Proofs.Broker.WipeCode
import Harness.Proofs.Broker.Pop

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

variable [DataModel σ] [StackModel σ] [Separate σ] {img : ByteArray}
  {n : Nat} {vs : List Word}
variable {v : Word}

theorem save5f0 (f : wipeCode.found img) (p : Position img s 0x5f0 (n+1) vs) :
    ∃ t, Position img t 0x5f1 n (gpr s 5::vs) ∧ Descent s t 1 :=
  pushReg (c := wipeCode) p f 0x5f1 5 1
    (push_r64_effect_step_data 0x1000005f0 0x55 (by unfold PushOpcode; decide))
    (push_r64_effect_exact_data 0x1000005f0 0x55 (by unfold PushOpcode; decide)) rfl rfl rfl

omit [Separate σ] in
theorem restore60c (f : wipeCode.found img) (p : Position img s 0x60c n (v::vs)) :
    ∃ t, Position img t 0x60d 0 vs ∧ Restored s t 5 v :=
  popReg (c := wipeCode) p f 0x60d 5 1
    (pop_r64_effect_step_data 0x10000060c 0x5d (by unfold PopOpcode; decide) (by decide))
    (pop_r64_effect_exact_data 0x10000060c 0x5d (by unfold PopOpcode; decide)) rfl rfl rfl

end Binary

end JobChannel.Broker.Linked
