import Harness.Proofs.ServiceElfSteps
import X86Proofs.Instructions.Call.Triple
import X86Proofs.Instructions.Mov.Triple
import X86Proofs.Instructions.Pop.Triple
import X86Proofs.Instructions.Push.Triple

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

noncomputable def opee6 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xee6 [0x55]
    (push_r64_effect_step_data 0x100000ee6 0x55 (by decide))
    (push_r64_effect_exact_data 0x100000ee6 0x55 (by decide))

theorem pinnedee6 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opee6 wide).off (opee6 wide).raw := by
  change Slice image 0xee6 [0x55]
  exact sectionAt (by decide +kernel)

noncomputable def opee7 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xee7 [0x48, 0x89, 0xE5]
    (mov_r64_r64_effect_step 0x100000ee7 0x48 0xe5 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100000ee7 0x48 0xe5 (by decide) (by decide))

theorem pinnedee7 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opee7 wide).off (opee7 wide).raw := by
  change Slice image 0xee7 [0x48, 0x89, 0xE5]
  exact sectionAt (by decide +kernel)

noncomputable def opeea (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xeea [0x48, 0x89, 0xF8]
    (mov_r64_r64_effect_step 0x100000eea 0x48 0xf8 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100000eea 0x48 0xf8 (by decide) (by decide))

theorem pinnedeea (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opeea wide).off (opeea wide).raw := by
  change Slice image 0xeea [0x48, 0x89, 0xF8]
  exact sectionAt (by decide +kernel)

noncomputable def opeed (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xeed [0x48, 0x89, 0xF7]
    (mov_r64_r64_effect_step 0x100000eed 0x48 0xf7 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100000eed 0x48 0xf7 (by decide) (by decide))

theorem pinnedeed (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opeed wide).off (opeed wide).raw := by
  change Slice image 0xeed [0x48, 0x89, 0xF7]
  exact sectionAt (by decide +kernel)

noncomputable def opef0 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xef0 [0x48, 0x89, 0xD6]
    (mov_r64_r64_effect_step 0x100000ef0 0x48 0xd6 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100000ef0 0x48 0xd6 (by decide) (by decide))

theorem pinnedef0 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opef0 wide).off (opef0 wide).raw := by
  change Slice image 0xef0 [0x48, 0x89, 0xD6]
  exact sectionAt (by decide +kernel)

omit [Bindings] in
theorem pinnedef3 : Slice image 0xef3 [0x0F, 0x05] :=
  sectionAt (by decide +kernel)

noncomputable def opef5 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xef5 [0x5D]
    (pop_r64_effect_step_data 0x100000ef5 0x5d (by decide) (by decide))
    (pop_r64_effect_exact_data 0x100000ef5 0x5d (by decide))

theorem pinnedef5 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opef5 wide).off (opef5 wide).raw := by
  change Slice image 0xef5 [0x5D]
  exact sectionAt (by decide +kernel)

noncomputable def opef6 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xef6 [0xC3]
    (ret_effect_step_data 0x100000ef6)
    (ret_effect_exact_data 0x100000ef6)

theorem pinnedef6 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opef6 wide).off (opef6 wide).raw := by
  change Slice image 0xef6 [0xC3]
  exact sectionAt (by decide +kernel)

end JobChannel.HTTPS.Agent.ServiceElf.Ops
