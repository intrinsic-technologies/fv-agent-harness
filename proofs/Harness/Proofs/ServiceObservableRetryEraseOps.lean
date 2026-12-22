import Harness.Proofs.ServiceElfSteps
import X86Proofs.Instructions.Branch.Triple
import X86Proofs.Instructions.Call.Triple
import X86Proofs.Instructions.Cmp.Generated.RR.Triple
import X86Proofs.Instructions.Inc.Generated.R.Triple
import X86Proofs.Instructions.Mov.Triple
import X86Proofs.Instructions.MovStore.Triple
import X86Proofs.Instructions.Pop.Triple
import X86Proofs.Instructions.Push.Triple
import X86Proofs.Instructions.Test.Generated.RR.Triple
import X86Proofs.Instructions.Xor.Generated.RR.Triple

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Ops
open JobChannel.Startup
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs X86Proofs.Lift
open ToolsArgs (Instruction certifyAt)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]

noncomputable def op18cc [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x18cc [0x55]
    (push_r64_effect_step_data 0x1000018cc 0x55 (by decide))
    (push_r64_effect_exact_data 0x1000018cc 0x55 (by decide))

theorem pinned18cc [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op18cc wide).off (op18cc wide).raw := by
  change Slice image 0x18cc [0x55]
  exact sectionAt (by decide +kernel)

noncomputable def op18cd (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x18cd [0x48, 0x89, 0xE5]
    (mov_r64_r64_effect_step 0x1000018cd 0x48 0xe5 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000018cd 0x48 0xe5 (by decide) (by decide))

theorem pinned18cd (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op18cd wide).off (op18cd wide).raw := by
  change Slice image 0x18cd [0x48, 0x89, 0xE5]
  exact sectionAt (by decide +kernel)

noncomputable def op18d0 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x18d0 [0x48, 0x85, 0xF6]
    (test_r64_r64_effect_step 0x1000018d0 0x48 0xf6 (by decide) (by decide))
    (test_r64_r64_effect_exact 0x1000018d0 0x48 0xf6 (by decide) (by decide))

theorem pinned18d0 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op18d0 wide).off (op18d0 wide).raw := by
  change Slice image 0x18d0 [0x48, 0x85, 0xF6]
  exact sectionAt (by decide +kernel)

noncomputable def op18d3 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x18d3 [0x74, 0x0E]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000018d3)
      (jcc_rel8_effect_step 0x1000018d3 4 0xe) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000018d3)
      (jcc_rel8_effect_exact 0x1000018d3 4 0xe) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned18d3 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op18d3 wide).off (op18d3 wide).raw := by
  change Slice image 0x18d3 [0x74, 0x0E]
  exact sectionAt (by decide +kernel)

noncomputable def op18d5 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x18d5 [0x31, 0xC0]
    (xor_r32_r32_effect_step 0x1000018d5 0xc0 (by decide))
    (xor_r32_r32_effect_exact 0x1000018d5 0xc0 (by decide))

theorem pinned18d5 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op18d5 wide).off (op18d5 wide).raw := by
  change Slice image 0x18d5 [0x31, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op18d7 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x18d7 [0xC6, 0x04, 0x07, 0x00]
    (mov_m8_imm8_effect_step_data 0x1000018d7 (.sib 7 (some 0) 0 .none) (by decide) (by decide) (by decide) 0x0)
    (mov_m8_imm8_effect_exact_data 0x1000018d7 (.sib 7 (some 0) 0 .none) (by decide) (by decide) (by decide) 0x0)

theorem pinned18d7 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op18d7 wide).off (op18d7 wide).raw := by
  change Slice image 0x18d7 [0xC6, 0x04, 0x07, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op18db (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x18db [0x48, 0xFF, 0xC0]
    (inc_r64_effect_step 0x1000018db 0x48 0xc0 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x1000018db 0x48 0xc0 (by decide) (by decide) (by decide))

theorem pinned18db (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op18db wide).off (op18db wide).raw := by
  change Slice image 0x18db [0x48, 0xFF, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op18de (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x18de [0x48, 0x39, 0xC6]
    (cmp_r64_r64_effect_step 0x1000018de 0x48 0xc6 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x1000018de 0x48 0xc6 (by decide) (by decide))

theorem pinned18de (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op18de wide).off (op18de wide).raw := by
  change Slice image 0x18de [0x48, 0x39, 0xC6]
  exact sectionAt (by decide +kernel)

noncomputable def op18e1 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x18e1 [0x75, 0xF4]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000018e1)
      (jcc_rel8_effect_step 0x1000018e1 5 0xf4) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000018e1)
      (jcc_rel8_effect_exact 0x1000018e1 5 0xf4) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned18e1 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op18e1 wide).off (op18e1 wide).raw := by
  change Slice image 0x18e1 [0x75, 0xF4]
  exact sectionAt (by decide +kernel)

noncomputable def op18e3 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x18e3 [0x5D]
    (pop_r64_effect_step_data 0x1000018e3 0x5d (by decide) (by decide))
    (pop_r64_effect_exact_data 0x1000018e3 0x5d (by decide))

theorem pinned18e3 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op18e3 wide).off (op18e3 wide).raw := by
  change Slice image 0x18e3 [0x5D]
  exact sectionAt (by decide +kernel)

noncomputable def op18e4 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x18e4 [0xC3]
    (ret_effect_step_data 0x1000018e4)
    (ret_effect_exact_data 0x1000018e4)

theorem pinned18e4 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op18e4 wide).off (op18e4 wide).raw := by
  change Slice image 0x18e4 [0xC3]
  exact sectionAt (by decide +kernel)

end JobChannel.HTTPS.Agent.ServiceElf.Ops
