import Harness.Proofs.ServiceElfSteps
import X86Proofs.Instructions.Branch.Triple
import X86Proofs.Instructions.Mov.Triple
import X86Proofs.Instructions.Pop.Triple
import X86Proofs.Instructions.Push.Triple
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

noncomputable def op1ebaa [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1ebaa [0x55]
    (push_r64_effect_step_data 0x10001ebaa 0x55 (by decide))
    (push_r64_effect_exact_data 0x10001ebaa 0x55 (by decide))

theorem pinned1ebaa [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1ebaa wide).off (op1ebaa wide).raw := by
  change Slice image 0x1ebaa [0x55]
  exact sectionAt (by decide +kernel)

noncomputable def op1ebab (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1ebab [0x48, 0x89, 0xE5]
    (mov_r64_r64_effect_step 0x10001ebab 0x48 0xe5 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x10001ebab 0x48 0xe5 (by decide) (by decide))

theorem pinned1ebab (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1ebab wide).off (op1ebab wide).raw := by
  change Slice image 0x1ebab [0x48, 0x89, 0xE5]
  exact sectionAt (by decide +kernel)

noncomputable def op1ebae (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1ebae [0xBA, 0x90, 0x01, 0x00, 0x00]
    (mov_r32_imm32_effect_step 0x10001ebae 0xba (by decide) 0x190)
    (mov_r32_imm32_effect_exact 0x10001ebae 0xba (by decide) 0x190)

theorem pinned1ebae (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1ebae wide).off (op1ebae wide).raw := by
  change Slice image 0x1ebae [0xBA, 0x90, 0x01, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1ebb3 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1ebb3 [0x31, 0xF6]
    (xor_r32_r32_effect_step 0x10001ebb3 0xf6 (by decide))
    (xor_r32_r32_effect_exact 0x10001ebb3 0xf6 (by decide))

theorem pinned1ebb3 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1ebb3 wide).off (op1ebb3 wide).raw := by
  change Slice image 0x1ebb3 [0x31, 0xF6]
  exact sectionAt (by decide +kernel)

noncomputable def op1ebb5 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1ebb5 [0x5D]
    (pop_r64_effect_step_data 0x10001ebb5 0x5d (by decide) (by decide))
    (pop_r64_effect_exact_data 0x10001ebb5 0x5d (by decide))

theorem pinned1ebb5 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1ebb5 wide).off (op1ebb5 wide).raw := by
  change Slice image 0x1ebb5 [0x5D]
  exact sectionAt (by decide +kernel)

noncomputable def op1ebb6 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1ebb6 [0xE9, 0xC7, 0x14, 0xFE, 0xFF]
    (jmp_rel32_effect_step_data 0x10001ebb6 0xfffe14c7 (Nat.lt_of_lt_of_le (by decide) wide))
    (jmp_rel32_effect_exact_data 0x10001ebb6 0xfffe14c7 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned1ebb6 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1ebb6 wide).off (op1ebb6 wide).raw := by
  change Slice image 0x1ebb6 [0xE9, 0xC7, 0x14, 0xFE, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op1f26f [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1f26f [0x55]
    (push_r64_effect_step_data 0x10001f26f 0x55 (by decide))
    (push_r64_effect_exact_data 0x10001f26f 0x55 (by decide))

theorem pinned1f26f [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1f26f wide).off (op1f26f wide).raw := by
  change Slice image 0x1f26f [0x55]
  exact sectionAt (by decide +kernel)

noncomputable def op1f270 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1f270 [0x48, 0x89, 0xE5]
    (mov_r64_r64_effect_step 0x10001f270 0x48 0xe5 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x10001f270 0x48 0xe5 (by decide) (by decide))

theorem pinned1f270 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1f270 wide).off (op1f270 wide).raw := by
  change Slice image 0x1f270 [0x48, 0x89, 0xE5]
  exact sectionAt (by decide +kernel)

noncomputable def op1f273 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1f273 [0xBA, 0xD0, 0x00, 0x00, 0x00]
    (mov_r32_imm32_effect_step 0x10001f273 0xba (by decide) 0xd0)
    (mov_r32_imm32_effect_exact 0x10001f273 0xba (by decide) 0xd0)

theorem pinned1f273 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1f273 wide).off (op1f273 wide).raw := by
  change Slice image 0x1f273 [0xBA, 0xD0, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1f278 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1f278 [0x31, 0xF6]
    (xor_r32_r32_effect_step 0x10001f278 0xf6 (by decide))
    (xor_r32_r32_effect_exact 0x10001f278 0xf6 (by decide))

theorem pinned1f278 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1f278 wide).off (op1f278 wide).raw := by
  change Slice image 0x1f278 [0x31, 0xF6]
  exact sectionAt (by decide +kernel)

noncomputable def op1f27a [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1f27a [0x5D]
    (pop_r64_effect_step_data 0x10001f27a 0x5d (by decide) (by decide))
    (pop_r64_effect_exact_data 0x10001f27a 0x5d (by decide))

theorem pinned1f27a [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1f27a wide).off (op1f27a wide).raw := by
  change Slice image 0x1f27a [0x5D]
  exact sectionAt (by decide +kernel)

noncomputable def op1f27b [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1f27b [0xE9, 0x02, 0x0E, 0xFE, 0xFF]
    (jmp_rel32_effect_step_data 0x10001f27b 0xfffe0e02 (Nat.lt_of_lt_of_le (by decide) wide))
    (jmp_rel32_effect_exact_data 0x10001f27b 0xfffe0e02 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned1f27b [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1f27b wide).off (op1f27b wide).raw := by
  change Slice image 0x1f27b [0xE9, 0x02, 0x0E, 0xFE, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op260f5 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x260f5 [0x55]
    (push_r64_effect_step_data 0x1000260f5 0x55 (by decide))
    (push_r64_effect_exact_data 0x1000260f5 0x55 (by decide))

theorem pinned260f5 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op260f5 wide).off (op260f5 wide).raw := by
  change Slice image 0x260f5 [0x55]
  exact sectionAt (by decide +kernel)

noncomputable def op260f6 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x260f6 [0x48, 0x89, 0xE5]
    (mov_r64_r64_effect_step 0x1000260f6 0x48 0xe5 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000260f6 0x48 0xe5 (by decide) (by decide))

theorem pinned260f6 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op260f6 wide).off (op260f6 wide).raw := by
  change Slice image 0x260f6 [0x48, 0x89, 0xE5]
  exact sectionAt (by decide +kernel)

noncomputable def op260f9 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x260f9 [0xBA, 0xE8, 0x02, 0x00, 0x00]
    (mov_r32_imm32_effect_step 0x1000260f9 0xba (by decide) 0x2e8)
    (mov_r32_imm32_effect_exact 0x1000260f9 0xba (by decide) 0x2e8)

theorem pinned260f9 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op260f9 wide).off (op260f9 wide).raw := by
  change Slice image 0x260f9 [0xBA, 0xE8, 0x02, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op260fe (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x260fe [0x31, 0xF6]
    (xor_r32_r32_effect_step 0x1000260fe 0xf6 (by decide))
    (xor_r32_r32_effect_exact 0x1000260fe 0xf6 (by decide))

theorem pinned260fe (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op260fe wide).off (op260fe wide).raw := by
  change Slice image 0x260fe [0x31, 0xF6]
  exact sectionAt (by decide +kernel)

noncomputable def op26100 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x26100 [0x5D]
    (pop_r64_effect_step_data 0x100026100 0x5d (by decide) (by decide))
    (pop_r64_effect_exact_data 0x100026100 0x5d (by decide))

theorem pinned26100 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op26100 wide).off (op26100 wide).raw := by
  change Slice image 0x26100 [0x5D]
  exact sectionAt (by decide +kernel)

noncomputable def op26101 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x26101 [0xE9, 0x7C, 0x9F, 0xFD, 0xFF]
    (jmp_rel32_effect_step_data 0x100026101 0xfffd9f7c (Nat.lt_of_lt_of_le (by decide) wide))
    (jmp_rel32_effect_exact_data 0x100026101 0xfffd9f7c (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned26101 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op26101 wide).off (op26101 wide).raw := by
  change Slice image 0x26101 [0xE9, 0x7C, 0x9F, 0xFD, 0xFF]
  exact sectionAt (by decide +kernel)

end JobChannel.HTTPS.Agent.ServiceElf.Ops
