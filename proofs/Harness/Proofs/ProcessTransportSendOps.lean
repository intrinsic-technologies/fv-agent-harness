import Harness.Proofs.ProcessTransportCallOps
import Harness.Proofs.ServiceElfSteps
import X86Proofs.Instructions.Add.Generated.Imm8.Triple
import X86Proofs.Instructions.Add.Generated.MR.Triple
import X86Proofs.Instructions.Add.Generated.RR.Triple
import X86Proofs.Instructions.And.Generated.Imm8.Triple
import X86Proofs.Instructions.And.Generated.RM.Triple
import X86Proofs.Instructions.And.Generated.RR.Triple
import X86Proofs.Instructions.Branch.Triple
import X86Proofs.Instructions.Bswap.Generated.R.Triple
import X86Proofs.Instructions.Call.Triple
import X86Proofs.Instructions.Cmov.Generated.RR.Triple
import X86Proofs.Instructions.Cmp.Generated.AccImm32.Triple
import X86Proofs.Instructions.Cmp.Generated.Imm32.Triple
import X86Proofs.Instructions.Cmp.Generated.Imm8.Triple
import X86Proofs.Instructions.Cmp.Generated.RR.Triple
import X86Proofs.Instructions.Inc.Generated.M.Triple
import X86Proofs.Instructions.Inc.Generated.R.Triple
import X86Proofs.Instructions.Lea.Generated.RM.Triple
import X86Proofs.Instructions.Lea.Triple
import X86Proofs.Instructions.Mov.Generated.M8R8.Triple
import X86Proofs.Instructions.Mov.Generated.MImm32C7.Triple
import X86Proofs.Instructions.Mov.Generated.MR.Triple
import X86Proofs.Instructions.Mov.Generated.RM.Triple
import X86Proofs.Instructions.Mov.Triple
import X86Proofs.Instructions.MovLoad.Triple
import X86Proofs.Instructions.MovStore.Triple
import X86Proofs.Instructions.Movzx.Generated.RM16.Triple
import X86Proofs.Instructions.Movzx.Generated.RM8.Triple
import X86Proofs.Instructions.Movzx.Generated.RR16.Triple
import X86Proofs.Instructions.Not.Generated.R.Triple
import X86Proofs.Instructions.Pop.Triple
import X86Proofs.Instructions.Push.Triple
import X86Proofs.Instructions.Rol.Generated.R.Triple
import X86Proofs.Instructions.Sar.Generated.R.Triple
import X86Proofs.Instructions.Shl.Generated.R.Triple
import X86Proofs.Instructions.Shl.Generated.R8.Triple
import X86Proofs.Instructions.Shr.Generated.R.Triple
import X86Proofs.Instructions.Sub.Generated.Imm8.Triple
import X86Proofs.Instructions.Sub.Generated.RM.Triple
import X86Proofs.Instructions.Test.Generated.R8Imm8.Triple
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

noncomputable def op3f4 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x3f4 [0x55]
    (push_r64_effect_step_data 0x1000003f4 0x55 (by decide))
    (push_r64_effect_exact_data 0x1000003f4 0x55 (by decide))

theorem pinned3f4 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op3f4 wide).off (op3f4 wide).raw := by
  change Slice image 0x3f4 [0x55]
  exact sectionAt (by decide +kernel)

noncomputable def op3f5 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x3f5 [0x48, 0x89, 0xE5]
    (mov_r64_r64_effect_step 0x1000003f5 0x48 0xe5 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000003f5 0x48 0xe5 (by decide) (by decide))

theorem pinned3f5 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op3f5 wide).off (op3f5 wide).raw := by
  change Slice image 0x3f5 [0x48, 0x89, 0xE5]
  exact sectionAt (by decide +kernel)

noncomputable def op3f8 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x3f8 [0x41, 0x57]
    (push_r64_rex_effect_step_data 0x1000003f8 0x41 0x57 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x1000003f8 0x41 0x57 (by decide) (by decide))

theorem pinned3f8 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op3f8 wide).off (op3f8 wide).raw := by
  change Slice image 0x3f8 [0x41, 0x57]
  exact sectionAt (by decide +kernel)

noncomputable def op3fa [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x3fa [0x41, 0x56]
    (push_r64_rex_effect_step_data 0x1000003fa 0x41 0x56 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x1000003fa 0x41 0x56 (by decide) (by decide))

theorem pinned3fa [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op3fa wide).off (op3fa wide).raw := by
  change Slice image 0x3fa [0x41, 0x56]
  exact sectionAt (by decide +kernel)

noncomputable def op3fc [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x3fc [0x41, 0x55]
    (push_r64_rex_effect_step_data 0x1000003fc 0x41 0x55 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x1000003fc 0x41 0x55 (by decide) (by decide))

theorem pinned3fc [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op3fc wide).off (op3fc wide).raw := by
  change Slice image 0x3fc [0x41, 0x55]
  exact sectionAt (by decide +kernel)

noncomputable def op3fe [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x3fe [0x41, 0x54]
    (push_r64_rex_effect_step_data 0x1000003fe 0x41 0x54 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x1000003fe 0x41 0x54 (by decide) (by decide))

theorem pinned3fe [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op3fe wide).off (op3fe wide).raw := by
  change Slice image 0x3fe [0x41, 0x54]
  exact sectionAt (by decide +kernel)

noncomputable def op400 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x400 [0x53]
    (push_r64_effect_step_data 0x100000400 0x53 (by decide))
    (push_r64_effect_exact_data 0x100000400 0x53 (by decide))

theorem pinned400 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op400 wide).off (op400 wide).raw := by
  change Slice image 0x400 [0x53]
  exact sectionAt (by decide +kernel)

noncomputable def op401 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x401 [0x48, 0x83, 0xEC, 0x28]
    (sub_r64_imm8_effect_step 0x100000401 0x48 0xec 0x28 (by decide) (by decide) (by decide))
    (sub_r64_imm8_effect_exact 0x100000401 0x48 0xec 0x28 (by decide) (by decide) (by decide))

theorem pinned401 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op401 wide).off (op401 wide).raw := by
  change Slice image 0x401 [0x48, 0x83, 0xEC, 0x28]
  exact sectionAt (by decide +kernel)

noncomputable def op405 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x405 [0x89, 0xF3]
    (mov_r32_r32_effect_step 0x100000405 0xf3 (by decide))
    (mov_r32_r32_effect_exact 0x100000405 0xf3 (by decide))

theorem pinned405 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op405 wide).off (op405 wide).raw := by
  change Slice image 0x405 [0x89, 0xF3]
  exact sectionAt (by decide +kernel)

noncomputable def op407 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x407 [0x83, 0xE3, 0x02]
    (and_r32_imm8_effect_step 0x100000407 0xe3 0x2 (by decide) (by decide))
    (and_r32_imm8_effect_exact 0x100000407 0xe3 0x2 (by decide) (by decide))

theorem pinned407 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op407 wide).off (op407 wide).raw := by
  change Slice image 0x407 [0x83, 0xE3, 0x02]
  exact sectionAt (by decide +kernel)

noncomputable def op40a (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x40a [0x4C, 0x8D, 0x24, 0x59]
    (lea_r64_effect_step 0x10000040a 0x4c (by decide) 4 (.sib 1 (some 3) 1 .none) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x10000040a 0x4c (by decide) 4 (.sib 1 (some 3) 1 .none) (by decide) (by decide) (by decide))

theorem pinned40a (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op40a wide).off (op40a wide).raw := by
  change Slice image 0x40a [0x4C, 0x8D, 0x24, 0x59]
  exact sectionAt (by decide +kernel)

noncomputable def op40e (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x40e [0x49, 0x83, 0xC4, 0x14]
    (add_r64_imm8_effect_step 0x10000040e 0x49 0xc4 0x14 (by decide) (by decide) (by decide))
    (add_r64_imm8_effect_exact 0x10000040e 0x49 0xc4 0x14 (by decide) (by decide) (by decide))

theorem pinned40e (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op40e wide).off (op40e wide).raw := by
  change Slice image 0x40e [0x49, 0x83, 0xC4, 0x14]
  exact sectionAt (by decide +kernel)

noncomputable def op412 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x412 [0x49, 0x81, 0xFC, 0xC9, 0x05, 0x00, 0x00]
    (cmp_r64_imm32_effect_step 0x100000412 0x49 0xfc 0x5c9 (by decide) (by decide) (by decide))
    (cmp_r64_imm32_effect_exact 0x100000412 0x49 0xfc 0x5c9 (by decide) (by decide) (by decide))

theorem pinned412 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op412 wide).off (op412 wide).raw := by
  change Slice image 0x412 [0x49, 0x81, 0xFC, 0xC9, 0x05, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op419 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x419 [0x72, 0x22]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000419)
      (jcc_rel8_effect_step 0x100000419 2 0x22) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000419)
      (jcc_rel8_effect_exact 0x100000419 2 0x22) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned419 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op419 wide).off (op419 wide).raw := by
  change Slice image 0x419 [0x72, 0x22]
  exact sectionAt (by decide +kernel)

noncomputable def op41b (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x41b [0x48, 0x8D, 0x05, 0xCA, 0x70, 0x02, 0x00]
    (lea_r64_effect_step 0x10000041b 0x48 (by decide) 0 (.rip 0x270ca) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x10000041b 0x48 (by decide) 0 (.rip 0x270ca) (by decide) (by decide) (by decide))

theorem pinned41b (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op41b wide).off (op41b wide).raw := by
  change Slice image 0x41b [0x48, 0x8D, 0x05, 0xCA, 0x70, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op422 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x422 [0x48, 0x89, 0x05, 0xD7, 0xDB, 0x02, 0x00]
    (mov_m64_r64_effect_step_data 0x100000422 0x48 (by decide) 0 (.rip 0x2dbd7) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x100000422 0x48 (by decide) 0 (.rip 0x2dbd7) (by decide) (by decide) (by decide))

theorem pinned422 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op422 wide).off (op422 wide).raw := by
  change Slice image 0x422 [0x48, 0x89, 0x05, 0xD7, 0xDB, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op429 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x429 [0xC7, 0x05, 0x91, 0xEE, 0x02, 0x00, 0x04, 0x00, 0x00, 0x00]
    (mov_m32_imm32_effect_step_data 0x100000429 (.rip 0x2ee91) (by decide) (by decide) (by decide) 0x4)
    (mov_m32_imm32_effect_exact_data 0x100000429 (.rip 0x2ee91) (by decide) (by decide) (by decide) 0x4)

theorem pinned429 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op429 wide).off (op429 wide).raw := by
  change Slice image 0x429 [0xC7, 0x05, 0x91, 0xEE, 0x02, 0x00, 0x04, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op433 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x433 [0xB8, 0xFF, 0xFF, 0xFF, 0xFF]
    (mov_r32_imm32_effect_step 0x100000433 0xb8 (by decide) 0xffffffff)
    (mov_r32_imm32_effect_exact 0x100000433 0xb8 (by decide) 0xffffffff)

theorem pinned433 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op433 wide).off (op433 wide).raw := by
  change Slice image 0x433 [0xB8, 0xFF, 0xFF, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op438 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x438 [0xE9, 0xF9, 0x02, 0x00, 0x00]
    (jmp_rel32_effect_step_data 0x100000438 0x2f9 (Nat.lt_of_lt_of_le (by decide) wide))
    (jmp_rel32_effect_exact_data 0x100000438 0x2f9 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned438 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op438 wide).off (op438 wide).raw := by
  change Slice image 0x438 [0xE9, 0xF9, 0x02, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op43d (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x43d [0x41, 0x89, 0xF5]
    (mov_r32_r32_rex_effect_step 0x10000043d 0x41 0xf5 (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x10000043d 0x41 0xf5 (by decide) (by decide))

theorem pinned43d (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op43d wide).off (op43d wide).raw := by
  change Slice image 0x43d [0x41, 0x89, 0xF5]
  exact sectionAt (by decide +kernel)

noncomputable def op440 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x440 [0x89, 0x7D, 0xCC]
    (mov_m32_r32_low_effect_step_data 0x100000440 7 (.base 5 (.d8 0xcc)) (by decide) (by decide) (by decide))
    (mov_m32_r32_low_effect_exact_data 0x100000440 7 (.base 5 (.d8 0xcc)) (by decide) (by decide) (by decide))

theorem pinned440 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op440 wide).off (op440 wide).raw := by
  change Slice image 0x440 [0x89, 0x7D, 0xCC]
  exact sectionAt (by decide +kernel)

noncomputable def op443 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x443 [0x48, 0x89, 0x55, 0xB8]
    (mov_m64_r64_effect_step_data 0x100000443 0x48 (by decide) 2 (.base 5 (.d8 0xb8)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x100000443 0x48 (by decide) 2 (.base 5 (.d8 0xb8)) (by decide) (by decide) (by decide))

theorem pinned443 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op443 wide).off (op443 wide).raw := by
  change Slice image 0x443 [0x48, 0x89, 0x55, 0xB8]
  exact sectionAt (by decide +kernel)

noncomputable def op447 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x447 [0x48, 0x8D, 0x04, 0x1B]
    (lea_r64_effect_step 0x100000447 0x48 (by decide) 0 (.sib 3 (some 3) 0 .none) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100000447 0x48 (by decide) 0 (.sib 3 (some 3) 0 .none) (by decide) (by decide) (by decide))

theorem pinned447 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op447 wide).off (op447 wide).raw := by
  change Slice image 0x447 [0x48, 0x8D, 0x04, 0x1B]
  exact sectionAt (by decide +kernel)

noncomputable def op44b [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x44b [0x48, 0x89, 0x45, 0xC0]
    (mov_m64_r64_effect_step_data 0x10000044b 0x48 (by decide) 0 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x10000044b 0x48 (by decide) 0 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide))

theorem pinned44b [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op44b wide).off (op44b wide).raw := by
  change Slice image 0x44b [0x48, 0x89, 0x45, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op44f (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x44f [0x48, 0x8D, 0x44, 0x1B, 0x14]
    (lea_r64_effect_step 0x10000044f 0x48 (by decide) 0 (.sib 3 (some 3) 0 (.d8 0x14)) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x10000044f 0x48 (by decide) 0 (.sib 3 (some 3) 0 (.d8 0x14)) (by decide) (by decide) (by decide))

theorem pinned44f (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op44f wide).off (op44f wide).raw := by
  change Slice image 0x44f [0x48, 0x8D, 0x44, 0x1B, 0x14]
  exact sectionAt (by decide +kernel)

noncomputable def op454 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x454 [0x48, 0x89, 0x45, 0xB0]
    (mov_m64_r64_effect_step_data 0x100000454 0x48 (by decide) 0 (.base 5 (.d8 0xb0)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x100000454 0x48 (by decide) 0 (.base 5 (.d8 0xb0)) (by decide) (by decide) (by decide))

theorem pinned454 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op454 wide).off (op454 wide).raw := by
  change Slice image 0x454 [0x48, 0x89, 0x45, 0xB0]
  exact sectionAt (by decide +kernel)

noncomputable def op458 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x458 [0x48, 0x89, 0x4D, 0xD0]
    (mov_m64_r64_effect_step_data 0x100000458 0x48 (by decide) 1 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x100000458 0x48 (by decide) 1 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))

theorem pinned458 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op458 wide).off (op458 wide).raw := by
  change Slice image 0x458 [0x48, 0x89, 0x4D, 0xD0]
  exact sectionAt (by decide +kernel)

noncomputable def op45c (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x45c [0x4C, 0x8D, 0x74, 0x59, 0x36]
    (lea_r64_effect_step 0x10000045c 0x4c (by decide) 6 (.sib 1 (some 3) 1 (.d8 0x36)) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x10000045c 0x4c (by decide) 6 (.sib 1 (some 3) 1 (.d8 0x36)) (by decide) (by decide) (by decide))

theorem pinned45c (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op45c wide).off (op45c wide).raw := by
  change Slice image 0x45c [0x4C, 0x8D, 0x74, 0x59, 0x36]
  exact sectionAt (by decide +kernel)

noncomputable def op461 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x461 [0x4C, 0x8D, 0x3D, 0xB8, 0xEE, 0x05, 0x00]
    (lea_r64_effect_step 0x100000461 0x4c (by decide) 7 (.rip 0x5eeb8) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100000461 0x4c (by decide) 7 (.rip 0x5eeb8) (by decide) (by decide) (by decide))

theorem pinned461 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op461 wide).off (op461 wide).raw := by
  change Slice image 0x461 [0x4C, 0x8D, 0x3D, 0xB8, 0xEE, 0x05, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op468 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x468 [0x48, 0x8D, 0x35, 0x17, 0xEE, 0x02, 0x00]
    (lea_r64_effect_step 0x100000468 0x48 (by decide) 6 (.rip 0x2ee17) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100000468 0x48 (by decide) 6 (.rip 0x2ee17) (by decide) (by decide) (by decide))

theorem pinned468 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op468 wide).off (op468 wide).raw := by
  change Slice image 0x468 [0x48, 0x8D, 0x35, 0x17, 0xEE, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op46f (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x46f [0xBA, 0x06, 0x00, 0x00, 0x00]
    (mov_r32_imm32_effect_step 0x10000046f 0xba (by decide) 0x6)
    (mov_r32_imm32_effect_exact 0x10000046f 0xba (by decide) 0x6)

theorem pinned46f (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op46f wide).off (op46f wide).raw := by
  change Slice image 0x46f [0xBA, 0x06, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op474 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x474 [0x4C, 0x89, 0xFF]
    (mov_r64_r64_effect_step 0x100000474 0x4c 0xff (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100000474 0x4c 0xff (by decide) (by decide))

theorem pinned474 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op474 wide).off (op474 wide).raw := by
  change Slice image 0x474 [0x4C, 0x89, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op477 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x477 [0xE8, 0xA3, 0xFB, 0xFF, 0xFF]
    (call_rel32_effect_step_data 0x100000477 0xfffffba3 (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x100000477 0xfffffba3 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned477 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op477 wide).off (op477 wide).raw := by
  change Slice image 0x477 [0xE8, 0xA3, 0xFB, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op47c (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x47c [0x48, 0x8D, 0x35, 0xFD, 0xED, 0x02, 0x00]
    (lea_r64_effect_step 0x10000047c 0x48 (by decide) 6 (.rip 0x2edfd) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x10000047c 0x48 (by decide) 6 (.rip 0x2edfd) (by decide) (by decide) (by decide))

theorem pinned47c (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op47c wide).off (op47c wide).raw := by
  change Slice image 0x47c [0x48, 0x8D, 0x35, 0xFD, 0xED, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op483 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x483 [0x48, 0x8D, 0x3D, 0x9C, 0xEE, 0x05, 0x00]
    (lea_r64_effect_step 0x100000483 0x48 (by decide) 7 (.rip 0x5ee9c) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100000483 0x48 (by decide) 7 (.rip 0x5ee9c) (by decide) (by decide) (by decide))

theorem pinned483 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op483 wide).off (op483 wide).raw := by
  change Slice image 0x483 [0x48, 0x8D, 0x3D, 0x9C, 0xEE, 0x05, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op48a (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x48a [0xBA, 0x06, 0x00, 0x00, 0x00]
    (mov_r32_imm32_effect_step 0x10000048a 0xba (by decide) 0x6)
    (mov_r32_imm32_effect_exact 0x10000048a 0xba (by decide) 0x6)

theorem pinned48a (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op48a wide).off (op48a wide).raw := by
  change Slice image 0x48a [0xBA, 0x06, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op48f [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x48f [0xE8, 0x8B, 0xFB, 0xFF, 0xFF]
    (call_rel32_effect_step_data 0x10000048f 0xfffffb8b (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x10000048f 0xfffffb8b (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned48f [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op48f wide).off (op48f wide).raw := by
  change Slice image 0x48f [0xE8, 0x8B, 0xFB, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op494 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x494 [0xC7, 0x05, 0x8E, 0xEE, 0x05, 0x00, 0x08, 0x00, 0x45, 0x00]
    (mov_m32_imm32_effect_step_data 0x100000494 (.rip 0x5ee8e) (by decide) (by decide) (by decide) 0x450008)
    (mov_m32_imm32_effect_exact_data 0x100000494 (.rip 0x5ee8e) (by decide) (by decide) (by decide) 0x450008)

theorem pinned494 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op494 wide).off (op494 wide).raw := by
  change Slice image 0x494 [0xC7, 0x05, 0x8E, 0xEE, 0x05, 0x00, 0x08, 0x00, 0x45, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op49e (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x49e [0x41, 0x8D, 0x44, 0x24, 0x14]
    (lea_r32_rex_effect_step 0x10000049e 0x41 (by decide) 0 (.sib 12 none 0 (.d8 0x14)) (by decide) (by decide) (by decide))
    (lea_r32_rex_effect_exact 0x10000049e 0x41 (by decide) 0 (.sib 12 none 0 (.d8 0x14)) (by decide) (by decide) (by decide))

theorem pinned49e (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op49e wide).off (op49e wide).raw := by
  change Slice image 0x49e [0x41, 0x8D, 0x44, 0x24, 0x14]
  exact sectionAt (by decide +kernel)

noncomputable def op4a3 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4a3 [0x88, 0x25, 0x87, 0xEE, 0x05, 0x00]
    (mov_m8_r8_norex_effect_step_data 0x1000004a3 4 (.rip 0x5ee87) (by decide) (by decide) (by decide))
    (mov_m8_r8_norex_effect_exact_data 0x1000004a3 4 (.rip 0x5ee87) (by decide) (by decide) (by decide))

theorem pinned4a3 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4a3 wide).off (op4a3 wide).raw := by
  change Slice image 0x4a3 [0x88, 0x25, 0x87, 0xEE, 0x05, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op4a9 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4a9 [0x88, 0x05, 0x82, 0xEE, 0x05, 0x00]
    (mov_m8_r8_effect_step_data 0x1000004a9 0 (by decide) (.rip 0x5ee82) (by decide) (by decide) (by decide))
    (mov_m8_r8_effect_exact_data 0x1000004a9 0 (by decide) (.rip 0x5ee82) (by decide) (by decide) (by decide))

theorem pinned4a9 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4a9 wide).off (op4a9 wide).raw := by
  change Slice image 0x4a9 [0x88, 0x05, 0x82, 0xEE, 0x05, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op4af [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4af [0x48, 0x8B, 0x05, 0x22, 0xEE, 0x02, 0x00]
    (mov_r64_m64_effect_step_data 0x1000004af 0x48 (by decide) 0 (.rip 0x2ee22) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x1000004af 0x48 (by decide) 0 (.rip 0x2ee22) (by decide) (by decide) (by decide))

theorem pinned4af [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4af wide).off (op4af wide).raw := by
  change Slice image 0x4af [0x48, 0x8B, 0x05, 0x22, 0xEE, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op4b6 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4b6 [0x88, 0x25, 0x76, 0xEE, 0x05, 0x00]
    (mov_m8_r8_norex_effect_step_data 0x1000004b6 4 (.rip 0x5ee76) (by decide) (by decide) (by decide))
    (mov_m8_r8_norex_effect_exact_data 0x1000004b6 4 (.rip 0x5ee76) (by decide) (by decide) (by decide))

theorem pinned4b6 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4b6 wide).off (op4b6 wide).raw := by
  change Slice image 0x4b6 [0x88, 0x25, 0x76, 0xEE, 0x05, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op4bc [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4bc [0x88, 0x05, 0x71, 0xEE, 0x05, 0x00]
    (mov_m8_r8_effect_step_data 0x1000004bc 0 (by decide) (.rip 0x5ee71) (by decide) (by decide) (by decide))
    (mov_m8_r8_effect_exact_data 0x1000004bc 0 (by decide) (.rip 0x5ee71) (by decide) (by decide) (by decide))

theorem pinned4bc [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4bc wide).off (op4bc wide).raw := by
  change Slice image 0x4bc [0x88, 0x05, 0x71, 0xEE, 0x05, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op4c2 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4c2 [0xC7, 0x05, 0x68, 0xEE, 0x05, 0x00, 0x40, 0x00, 0x40, 0x06]
    (mov_m32_imm32_effect_step_data 0x1000004c2 (.rip 0x5ee68) (by decide) (by decide) (by decide) 0x6400040)
    (mov_m32_imm32_effect_exact_data 0x1000004c2 (.rip 0x5ee68) (by decide) (by decide) (by decide) 0x6400040)

theorem pinned4c2 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4c2 wide).off (op4c2 wide).raw := by
  change Slice image 0x4c2 [0xC7, 0x05, 0x68, 0xEE, 0x05, 0x00, 0x40, 0x00, 0x40, 0x06]
  exact sectionAt (by decide +kernel)

noncomputable def op4cc [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4cc [0x66, 0xC7, 0x05, 0x63, 0xEE, 0x05, 0x00, 0x00, 0x00]
    (mov_m16_imm16_effect_step_data 0x1000004cc (.rip 0x5ee63) (by decide) (by decide) (by decide) 0x0)
    (mov_m16_imm16_effect_exact_data 0x1000004cc (.rip 0x5ee63) (by decide) (by decide) (by decide) 0x0)

theorem pinned4cc [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4cc wide).off (op4cc wide).raw := by
  change Slice image 0x4cc [0x66, 0xC7, 0x05, 0x63, 0xEE, 0x05, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op4d5 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4d5 [0x44, 0x8B, 0x0D, 0xB0, 0xED, 0x02, 0x00]
    (mov_r32_m32_effect_step_data 0x1000004d5 0x44 (by decide) 1 (.rip 0x2edb0) (by decide) (by decide) (by decide))
    (mov_r32_m32_effect_exact_data 0x1000004d5 0x44 (by decide) 1 (.rip 0x2edb0) (by decide) (by decide) (by decide))

theorem pinned4d5 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4d5 wide).off (op4d5 wide).raw := by
  change Slice image 0x4d5 [0x44, 0x8B, 0x0D, 0xB0, 0xED, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op4dc (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4dc [0x44, 0x89, 0xC8]
    (mov_r32_r32_rex_effect_step 0x1000004dc 0x44 0xc8 (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x1000004dc 0x44 0xc8 (by decide) (by decide))

theorem pinned4dc (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4dc wide).off (op4dc wide).raw := by
  change Slice image 0x4dc [0x44, 0x89, 0xC8]
  exact sectionAt (by decide +kernel)

noncomputable def op4df (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4df [0xC1, 0xE8, 0x10]
    (shr_r32_imm8_effect_step 0x1000004df 0xe8 0x10 (by decide) (by decide))
    (shr_r32_imm8_effect_exact 0x1000004df 0xe8 0x10 (by decide) (by decide))

theorem pinned4df (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4df wide).off (op4df wide).raw := by
  change Slice image 0x4df [0xC1, 0xE8, 0x10]
  exact sectionAt (by decide +kernel)

noncomputable def op4e2 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4e2 [0x44, 0x89, 0xC9]
    (mov_r32_r32_rex_effect_step 0x1000004e2 0x44 0xc9 (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x1000004e2 0x44 0xc9 (by decide) (by decide))

theorem pinned4e2 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4e2 wide).off (op4e2 wide).raw := by
  change Slice image 0x4e2 [0x44, 0x89, 0xC9]
  exact sectionAt (by decide +kernel)

noncomputable def op4e5 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4e5 [0x0F, 0xC9]
    (bswap_r32_effect_step 0x1000004e5 0xc9 (by decide))
    (bswap_r32_effect_exact 0x1000004e5 0xc9 (by decide))

theorem pinned4e5 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4e5 wide).off (op4e5 wide).raw := by
  change Slice image 0x4e5 [0x0F, 0xC9]
  exact sectionAt (by decide +kernel)

noncomputable def op4e7 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4e7 [0x89, 0x0D, 0x4D, 0xEE, 0x05, 0x00]
    (mov_m32_r32_low_effect_step_data 0x1000004e7 1 (.rip 0x5ee4d) (by decide) (by decide) (by decide))
    (mov_m32_r32_low_effect_exact_data 0x1000004e7 1 (.rip 0x5ee4d) (by decide) (by decide) (by decide))

theorem pinned4e7 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4e7 wide).off (op4e7 wide).raw := by
  change Slice image 0x4e7 [0x89, 0x0D, 0x4D, 0xEE, 0x05, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op4ed [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4ed [0x44, 0x8B, 0x15, 0x9C, 0xED, 0x02, 0x00]
    (mov_r32_m32_effect_step_data 0x1000004ed 0x44 (by decide) 2 (.rip 0x2ed9c) (by decide) (by decide) (by decide))
    (mov_r32_m32_effect_exact_data 0x1000004ed 0x44 (by decide) 2 (.rip 0x2ed9c) (by decide) (by decide) (by decide))

theorem pinned4ed [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4ed wide).off (op4ed wide).raw := by
  change Slice image 0x4ed [0x44, 0x8B, 0x15, 0x9C, 0xED, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op4f4 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4f4 [0x44, 0x89, 0xD6]
    (mov_r32_r32_rex_effect_step 0x1000004f4 0x44 0xd6 (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x1000004f4 0x44 0xd6 (by decide) (by decide))

theorem pinned4f4 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4f4 wide).off (op4f4 wide).raw := by
  change Slice image 0x4f4 [0x44, 0x89, 0xD6]
  exact sectionAt (by decide +kernel)

noncomputable def op4f7 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4f7 [0xC1, 0xEE, 0x10]
    (shr_r32_imm8_effect_step 0x1000004f7 0xee 0x10 (by decide) (by decide))
    (shr_r32_imm8_effect_exact 0x1000004f7 0xee 0x10 (by decide) (by decide))

theorem pinned4f7 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4f7 wide).off (op4f7 wide).raw := by
  change Slice image 0x4f7 [0xC1, 0xEE, 0x10]
  exact sectionAt (by decide +kernel)

noncomputable def op4fa (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4fa [0x44, 0x89, 0xD1]
    (mov_r32_r32_rex_effect_step 0x1000004fa 0x44 0xd1 (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x1000004fa 0x44 0xd1 (by decide) (by decide))

theorem pinned4fa (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4fa wide).off (op4fa wide).raw := by
  change Slice image 0x4fa [0x44, 0x89, 0xD1]
  exact sectionAt (by decide +kernel)

noncomputable def op4fd (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4fd [0x0F, 0xC9]
    (bswap_r32_effect_step 0x1000004fd 0xc9 (by decide))
    (bswap_r32_effect_exact 0x1000004fd 0xc9 (by decide))

theorem pinned4fd (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4fd wide).off (op4fd wide).raw := by
  change Slice image 0x4fd [0x0F, 0xC9]
  exact sectionAt (by decide +kernel)

noncomputable def op4ff [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4ff [0x89, 0x0D, 0x39, 0xEE, 0x05, 0x00]
    (mov_m32_r32_low_effect_step_data 0x1000004ff 1 (.rip 0x5ee39) (by decide) (by decide) (by decide))
    (mov_m32_r32_low_effect_exact_data 0x1000004ff 1 (.rip 0x5ee39) (by decide) (by decide) (by decide))

theorem pinned4ff [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4ff wide).off (op4ff wide).raw := by
  change Slice image 0x4ff [0x89, 0x0D, 0x39, 0xEE, 0x05, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op505 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x505 [0x31, 0xFF]
    (xor_r32_r32_effect_step 0x100000505 0xff (by decide))
    (xor_r32_r32_effect_exact 0x100000505 0xff (by decide))

theorem pinned505 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op505 wide).off (op505 wide).raw := by
  change Slice image 0x505 [0x31, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op507 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x507 [0x49, 0xC7, 0xC0, 0xFE, 0xFF, 0xFF, 0xFF]
    (mov_r64_imm32_effect_step 0x100000507 0x49 0xc0 (by decide) (by decide) (by decide) 0xfffffffe)
    (mov_r64_imm32_effect_exact 0x100000507 0x49 0xc0 (by decide) (by decide) (by decide) 0xfffffffe)

theorem pinned507 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op507 wide).off (op507 wide).raw := by
  change Slice image 0x507 [0x49, 0xC7, 0xC0, 0xFE, 0xFF, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op50e [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x50e [0x43, 0x0F, 0xB7, 0x4C, 0x38, 0x10]
    (movzx_r32_m16_rex_effect_step_data 0x10000050e 0x43 (by decide) 1 (.sib 8 (some 15) 0 (.d8 0x10)) (by decide) (by decide) (by decide))
    (movzx_r32_m16_rex_effect_exact_data 0x10000050e 0x43 (by decide) 1 (.sib 8 (some 15) 0 (.d8 0x10)) (by decide) (by decide) (by decide))

theorem pinned50e [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op50e wide).off (op50e wide).raw := by
  change Slice image 0x50e [0x43, 0x0F, 0xB7, 0x4C, 0x38, 0x10]
  exact sectionAt (by decide +kernel)

noncomputable def op514 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x514 [0x66, 0xC1, 0xC1, 0x08]
    (rol_r16_imm8_effect_step 0x100000514 0xc1 0x8 (by decide) (by decide))
    (rol_r16_imm8_effect_exact 0x100000514 0xc1 0x8 (by decide) (by decide))

theorem pinned514 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op514 wide).off (op514 wide).raw := by
  change Slice image 0x514 [0x66, 0xC1, 0xC1, 0x08]
  exact sectionAt (by decide +kernel)

noncomputable def op518 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x518 [0x0F, 0xB7, 0xC9]
    (movzx_r32_r16_effect_step 0x100000518 0xc9 (by decide))
    (movzx_r32_r16_effect_exact 0x100000518 0xc9 (by decide))

theorem pinned518 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op518 wide).off (op518 wide).raw := by
  change Slice image 0x518 [0x0F, 0xB7, 0xC9]
  exact sectionAt (by decide +kernel)

noncomputable def op51b (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x51b [0x01, 0xCF]
    (add_r32_r32_effect_step 0x10000051b 0xcf (by decide))
    (add_r32_r32_effect_exact 0x10000051b 0xcf (by decide))

theorem pinned51b (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op51b wide).off (op51b wide).raw := by
  change Slice image 0x51b [0x01, 0xCF]
  exact sectionAt (by decide +kernel)

noncomputable def op51d (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x51d [0x49, 0x83, 0xC0, 0x02]
    (add_r64_imm8_effect_step 0x10000051d 0x49 0xc0 0x2 (by decide) (by decide) (by decide))
    (add_r64_imm8_effect_exact 0x10000051d 0x49 0xc0 0x2 (by decide) (by decide) (by decide))

theorem pinned51d (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op51d wide).off (op51d wide).raw := by
  change Slice image 0x51d [0x49, 0x83, 0xC0, 0x02]
  exact sectionAt (by decide +kernel)

noncomputable def op521 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x521 [0x49, 0x83, 0xF8, 0x12]
    (cmp_r64_imm8_effect_step 0x100000521 0x49 0xf8 0x12 (by decide) (by decide) (by decide))
    (cmp_r64_imm8_effect_exact 0x100000521 0x49 0xf8 0x12 (by decide) (by decide) (by decide))

theorem pinned521 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op521 wide).off (op521 wide).raw := by
  change Slice image 0x521 [0x49, 0x83, 0xF8, 0x12]
  exact sectionAt (by decide +kernel)

noncomputable def op525 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x525 [0x72, 0xE7]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000525)
      (jcc_rel8_effect_step 0x100000525 2 0xe7) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000525)
      (jcc_rel8_effect_exact 0x100000525 2 0xe7) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned525 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op525 wide).off (op525 wide).raw := by
  change Slice image 0x525 [0x72, 0xE7]
  exact sectionAt (by decide +kernel)

noncomputable def op527 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x527 [0x81, 0xFF, 0x00, 0x00, 0x01, 0x00]
    (cmp_r32_imm32_effect_step 0x100000527 0xff 0x10000 (by decide) (by decide))
    (cmp_r32_imm32_effect_exact 0x100000527 0xff 0x10000 (by decide) (by decide))

theorem pinned527 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op527 wide).off (op527 wide).raw := by
  change Slice image 0x527 [0x81, 0xFF, 0x00, 0x00, 0x01, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op52d [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x52d [0x72, 0x15]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000052d)
      (jcc_rel8_effect_step 0x10000052d 2 0x15) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000052d)
      (jcc_rel8_effect_exact 0x10000052d 2 0x15) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned52d [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op52d wide).off (op52d wide).raw := by
  change Slice image 0x52d [0x72, 0x15]
  exact sectionAt (by decide +kernel)

noncomputable def op52f (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x52f [0xB9, 0xFF, 0xFF, 0x00, 0x00]
    (mov_r32_imm32_effect_step 0x10000052f 0xb9 (by decide) 0xffff)
    (mov_r32_imm32_effect_exact 0x10000052f 0xb9 (by decide) 0xffff)

theorem pinned52f (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op52f wide).off (op52f wide).raw := by
  change Slice image 0x52f [0xB9, 0xFF, 0xFF, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op534 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x534 [0x41, 0x89, 0xF8]
    (mov_r32_r32_rex_effect_step 0x100000534 0x41 0xf8 (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x100000534 0x41 0xf8 (by decide) (by decide))

theorem pinned534 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op534 wide).off (op534 wide).raw := by
  change Slice image 0x534 [0x41, 0x89, 0xF8]
  exact sectionAt (by decide +kernel)

noncomputable def op537 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x537 [0x41, 0xC1, 0xE8, 0x10]
    (shr_r32_imm8_rex_effect_step 0x100000537 0x41 0xe8 0x10 (by decide) (by decide) (by decide))
    (shr_r32_imm8_rex_effect_exact 0x100000537 0x41 0xe8 0x10 (by decide) (by decide) (by decide))

theorem pinned537 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op537 wide).off (op537 wide).raw := by
  change Slice image 0x537 [0x41, 0xC1, 0xE8, 0x10]
  exact sectionAt (by decide +kernel)

noncomputable def op53b (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x53b [0x21, 0xCF]
    (and_r32_r32_effect_step 0x10000053b 0xcf (by decide))
    (and_r32_r32_effect_exact 0x10000053b 0xcf (by decide))

theorem pinned53b (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op53b wide).off (op53b wide).raw := by
  change Slice image 0x53b [0x21, 0xCF]
  exact sectionAt (by decide +kernel)

noncomputable def op53d (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x53d [0x44, 0x01, 0xC7]
    (add_r32_r32_rex_effect_step 0x10000053d 0x44 0xc7 (by decide) (by decide))
    (add_r32_r32_rex_effect_exact 0x10000053d 0x44 0xc7 (by decide) (by decide))

theorem pinned53d (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op53d wide).off (op53d wide).raw := by
  change Slice image 0x53d [0x44, 0x01, 0xC7]
  exact sectionAt (by decide +kernel)

noncomputable def op540 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x540 [0x39, 0xCF]
    (cmp_r32_r32_effect_step 0x100000540 0xcf (by decide))
    (cmp_r32_r32_effect_exact 0x100000540 0xcf (by decide))

theorem pinned540 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op540 wide).off (op540 wide).raw := by
  change Slice image 0x540 [0x39, 0xCF]
  exact sectionAt (by decide +kernel)

noncomputable def op542 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x542 [0x77, 0xF0]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000542)
      (jcc_rel8_effect_step 0x100000542 7 0xf0) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000542)
      (jcc_rel8_effect_exact 0x100000542 7 0xf0) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned542 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op542 wide).off (op542 wide).raw := by
  change Slice image 0x542 [0x77, 0xF0]
  exact sectionAt (by decide +kernel)

noncomputable def op544 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x544 [0xF7, 0xD7]
    (not_r32_effect_step 0x100000544 0xd7 (by decide) (by decide))
    (not_r32_effect_exact 0x100000544 0xd7 (by decide) (by decide))

theorem pinned544 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op544 wide).off (op544 wide).raw := by
  change Slice image 0x544 [0xF7, 0xD7]
  exact sectionAt (by decide +kernel)

noncomputable def op546 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x546 [0x66, 0xC1, 0xC7, 0x08]
    (rol_r16_imm8_effect_step 0x100000546 0xc7 0x8 (by decide) (by decide))
    (rol_r16_imm8_effect_exact 0x100000546 0xc7 0x8 (by decide) (by decide))

theorem pinned546 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op546 wide).off (op546 wide).raw := by
  change Slice image 0x546 [0x66, 0xC1, 0xC7, 0x08]
  exact sectionAt (by decide +kernel)

noncomputable def op54a [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x54a [0x0F, 0xB7, 0x0D, 0x47, 0xED, 0x02, 0x00]
    (movzx_r32_m16_effect_step_data 0x10000054a 1 (.rip 0x2ed47) (by decide) (by decide) (by decide))
    (movzx_r32_m16_effect_exact_data 0x10000054a 1 (.rip 0x2ed47) (by decide) (by decide) (by decide))

theorem pinned54a [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op54a wide).off (op54a wide).raw := by
  change Slice image 0x54a [0x0F, 0xB7, 0x0D, 0x47, 0xED, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op551 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x551 [0x66, 0xC1, 0xC1, 0x08]
    (rol_r16_imm8_effect_step 0x100000551 0xc1 0x8 (by decide) (by decide))
    (rol_r16_imm8_effect_exact 0x100000551 0xc1 0x8 (by decide) (by decide))

theorem pinned551 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op551 wide).off (op551 wide).raw := by
  change Slice image 0x551 [0x66, 0xC1, 0xC1, 0x08]
  exact sectionAt (by decide +kernel)

noncomputable def op555 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x555 [0x66, 0x89, 0x3D, 0xDC, 0xED, 0x05, 0x00]
    (mov_m16_r16_effect_step_data 0x100000555 7 (.rip 0x5eddc) (by decide) (by decide) (by decide))
    (mov_m16_r16_effect_exact_data 0x100000555 7 (.rip 0x5eddc) (by decide) (by decide) (by decide))

theorem pinned555 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op555 wide).off (op555 wide).raw := by
  change Slice image 0x555 [0x66, 0x89, 0x3D, 0xDC, 0xED, 0x05, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op55c [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x55c [0x66, 0x89, 0x0D, 0xDF, 0xED, 0x05, 0x00]
    (mov_m16_r16_effect_step_data 0x10000055c 1 (.rip 0x5eddf) (by decide) (by decide) (by decide))
    (mov_m16_r16_effect_exact_data 0x10000055c 1 (.rip 0x5eddf) (by decide) (by decide) (by decide))

theorem pinned55c [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op55c wide).off (op55c wide).raw := by
  change Slice image 0x55c [0x66, 0x89, 0x0D, 0xDF, 0xED, 0x05, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op563 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x563 [0x0F, 0xB7, 0x0D, 0x2A, 0xED, 0x02, 0x00]
    (movzx_r32_m16_effect_step_data 0x100000563 1 (.rip 0x2ed2a) (by decide) (by decide) (by decide))
    (movzx_r32_m16_effect_exact_data 0x100000563 1 (.rip 0x2ed2a) (by decide) (by decide) (by decide))

theorem pinned563 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op563 wide).off (op563 wide).raw := by
  change Slice image 0x563 [0x0F, 0xB7, 0x0D, 0x2A, 0xED, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op56a [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x56a [0x88, 0x2D, 0xD4, 0xED, 0x05, 0x00]
    (mov_m8_r8_norex_effect_step_data 0x10000056a 5 (.rip 0x5edd4) (by decide) (by decide) (by decide))
    (mov_m8_r8_norex_effect_exact_data 0x10000056a 5 (.rip 0x5edd4) (by decide) (by decide) (by decide))

theorem pinned56a [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op56a wide).off (op56a wide).raw := by
  change Slice image 0x56a [0x88, 0x2D, 0xD4, 0xED, 0x05, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op570 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x570 [0x88, 0x0D, 0xCF, 0xED, 0x05, 0x00]
    (mov_m8_r8_effect_step_data 0x100000570 1 (by decide) (.rip 0x5edcf) (by decide) (by decide) (by decide))
    (mov_m8_r8_effect_exact_data 0x100000570 1 (by decide) (.rip 0x5edcf) (by decide) (by decide) (by decide))

theorem pinned570 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op570 wide).off (op570 wide).raw := by
  change Slice image 0x570 [0x88, 0x0D, 0xCF, 0xED, 0x05, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op576 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x576 [0x8B, 0x55, 0xCC]
    (mov_r32_m32_low_effect_step_data 0x100000576 2 (.base 5 (.d8 0xcc)) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x100000576 2 (.base 5 (.d8 0xcc)) (by decide) (by decide) (by decide))

theorem pinned576 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op576 wide).off (op576 wide).raw := by
  change Slice image 0x576 [0x8B, 0x55, 0xCC]
  exact sectionAt (by decide +kernel)

noncomputable def op579 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x579 [0x89, 0xD1]
    (mov_r32_r32_effect_step 0x100000579 0xd1 (by decide))
    (mov_r32_r32_effect_exact 0x100000579 0xd1 (by decide))

theorem pinned579 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op579 wide).off (op579 wide).raw := by
  change Slice image 0x579 [0x89, 0xD1]
  exact sectionAt (by decide +kernel)

noncomputable def op57b (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x57b [0xC1, 0xE9, 0x18]
    (shr_r32_imm8_effect_step 0x10000057b 0xe9 0x18 (by decide) (by decide))
    (shr_r32_imm8_effect_exact 0x10000057b 0xe9 0x18 (by decide) (by decide))

theorem pinned57b (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op57b wide).off (op57b wide).raw := by
  change Slice image 0x57b [0xC1, 0xE9, 0x18]
  exact sectionAt (by decide +kernel)

noncomputable def op57e [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x57e [0x88, 0x0D, 0xC2, 0xED, 0x05, 0x00]
    (mov_m8_r8_effect_step_data 0x10000057e 1 (by decide) (.rip 0x5edc2) (by decide) (by decide) (by decide))
    (mov_m8_r8_effect_exact_data 0x10000057e 1 (by decide) (.rip 0x5edc2) (by decide) (by decide) (by decide))

theorem pinned57e [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op57e wide).off (op57e wide).raw := by
  change Slice image 0x57e [0x88, 0x0D, 0xC2, 0xED, 0x05, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op584 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x584 [0x89, 0xD1]
    (mov_r32_r32_effect_step 0x100000584 0xd1 (by decide))
    (mov_r32_r32_effect_exact 0x100000584 0xd1 (by decide))

theorem pinned584 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op584 wide).off (op584 wide).raw := by
  change Slice image 0x584 [0x89, 0xD1]
  exact sectionAt (by decide +kernel)

noncomputable def op586 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x586 [0xC1, 0xE9, 0x10]
    (shr_r32_imm8_effect_step 0x100000586 0xe9 0x10 (by decide) (by decide))
    (shr_r32_imm8_effect_exact 0x100000586 0xe9 0x10 (by decide) (by decide))

theorem pinned586 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op586 wide).off (op586 wide).raw := by
  change Slice image 0x586 [0xC1, 0xE9, 0x10]
  exact sectionAt (by decide +kernel)

noncomputable def op589 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x589 [0x88, 0x0D, 0xB8, 0xED, 0x05, 0x00]
    (mov_m8_r8_effect_step_data 0x100000589 1 (by decide) (.rip 0x5edb8) (by decide) (by decide) (by decide))
    (mov_m8_r8_effect_exact_data 0x100000589 1 (by decide) (.rip 0x5edb8) (by decide) (by decide) (by decide))

theorem pinned589 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op589 wide).off (op589 wide).raw := by
  change Slice image 0x589 [0x88, 0x0D, 0xB8, 0xED, 0x05, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op58f [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x58f [0x88, 0x35, 0xB3, 0xED, 0x05, 0x00]
    (mov_m8_r8_norex_effect_step_data 0x10000058f 6 (.rip 0x5edb3) (by decide) (by decide) (by decide))
    (mov_m8_r8_norex_effect_exact_data 0x10000058f 6 (.rip 0x5edb3) (by decide) (by decide) (by decide))

theorem pinned58f [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op58f wide).off (op58f wide).raw := by
  change Slice image 0x58f [0x88, 0x35, 0xB3, 0xED, 0x05, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op595 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x595 [0x88, 0x15, 0xAE, 0xED, 0x05, 0x00]
    (mov_m8_r8_effect_step_data 0x100000595 2 (by decide) (.rip 0x5edae) (by decide) (by decide) (by decide))
    (mov_m8_r8_effect_exact_data 0x100000595 2 (by decide) (.rip 0x5edae) (by decide) (by decide) (by decide))

theorem pinned595 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op595 wide).off (op595 wide).raw := by
  change Slice image 0x595 [0x88, 0x15, 0xAE, 0xED, 0x05, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op59b (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x59b [0x44, 0x89, 0xE9]
    (mov_r32_r32_rex_effect_step 0x10000059b 0x44 0xe9 (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x10000059b 0x44 0xe9 (by decide) (by decide))

theorem pinned59b (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op59b wide).off (op59b wide).raw := by
  change Slice image 0x59b [0x44, 0x89, 0xE9]
  exact sectionAt (by decide +kernel)

noncomputable def op59e (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x59e [0xC1, 0xE1, 0x1B]
    (shl_r32_imm8_effect_step 0x10000059e 0xe1 0x1b (by decide) (by decide))
    (shl_r32_imm8_effect_exact 0x10000059e 0xe1 0x1b (by decide) (by decide))

theorem pinned59e (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op59e wide).off (op59e wide).raw := by
  change Slice image 0x59e [0xC1, 0xE1, 0x1B]
  exact sectionAt (by decide +kernel)

noncomputable def op5a1 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x5a1 [0xC1, 0xF9, 0x1F]
    (sar_r32_imm8_effect_step 0x1000005a1 0xf9 0x1f (by decide) (by decide))
    (sar_r32_imm8_effect_exact 0x1000005a1 0xf9 0x1f (by decide) (by decide))

theorem pinned5a1 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op5a1 wide).off (op5a1 wide).raw := by
  change Slice image 0x5a1 [0xC1, 0xF9, 0x1F]
  exact sectionAt (by decide +kernel)

noncomputable def op5a4 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x5a4 [0x23, 0x0D, 0x62, 0xF3, 0x05, 0x00]
    (and_r32_m32_effect_step_data 0x1000005a4 1 (.rip 0x5f362) (by decide) (by decide) (by decide))
    (and_r32_m32_effect_exact_data 0x1000005a4 1 (.rip 0x5f362) (by decide) (by decide) (by decide))

theorem pinned5a4 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op5a4 wide).off (op5a4 wide).raw := by
  change Slice image 0x5a4 [0x23, 0x0D, 0x62, 0xF3, 0x05, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op5aa (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x5aa [0x89, 0xCF]
    (mov_r32_r32_effect_step 0x1000005aa 0xcf (by decide))
    (mov_r32_r32_effect_exact 0x1000005aa 0xcf (by decide))

theorem pinned5aa (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op5aa wide).off (op5aa wide).raw := by
  change Slice image 0x5aa [0x89, 0xCF]
  exact sectionAt (by decide +kernel)

noncomputable def op5ac (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x5ac [0xC1, 0xEF, 0x18]
    (shr_r32_imm8_effect_step 0x1000005ac 0xef 0x18 (by decide) (by decide))
    (shr_r32_imm8_effect_exact 0x1000005ac 0xef 0x18 (by decide) (by decide))

theorem pinned5ac (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op5ac wide).off (op5ac wide).raw := by
  change Slice image 0x5ac [0xC1, 0xEF, 0x18]
  exact sectionAt (by decide +kernel)

noncomputable def op5af [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x5af [0x40, 0x88, 0x3D, 0x94, 0xED, 0x05, 0x00]
    (mov_m8_r8_rex_effect_step_data 0x1000005af 0x40 (by decide) 7 (.rip 0x5ed94) (by decide) (by decide) (by decide))
    (mov_m8_r8_rex_effect_exact_data 0x1000005af 0x40 (by decide) 7 (.rip 0x5ed94) (by decide) (by decide) (by decide))

theorem pinned5af [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op5af wide).off (op5af wide).raw := by
  change Slice image 0x5af [0x40, 0x88, 0x3D, 0x94, 0xED, 0x05, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op5b6 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x5b6 [0x89, 0xCF]
    (mov_r32_r32_effect_step 0x1000005b6 0xcf (by decide))
    (mov_r32_r32_effect_exact 0x1000005b6 0xcf (by decide))

theorem pinned5b6 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op5b6 wide).off (op5b6 wide).raw := by
  change Slice image 0x5b6 [0x89, 0xCF]
  exact sectionAt (by decide +kernel)

noncomputable def op5b8 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x5b8 [0xC1, 0xEF, 0x10]
    (shr_r32_imm8_effect_step 0x1000005b8 0xef 0x10 (by decide) (by decide))
    (shr_r32_imm8_effect_exact 0x1000005b8 0xef 0x10 (by decide) (by decide))

theorem pinned5b8 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op5b8 wide).off (op5b8 wide).raw := by
  change Slice image 0x5b8 [0xC1, 0xEF, 0x10]
  exact sectionAt (by decide +kernel)

noncomputable def op5bb [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x5bb [0x40, 0x88, 0x3D, 0x89, 0xED, 0x05, 0x00]
    (mov_m8_r8_rex_effect_step_data 0x1000005bb 0x40 (by decide) 7 (.rip 0x5ed89) (by decide) (by decide) (by decide))
    (mov_m8_r8_rex_effect_exact_data 0x1000005bb 0x40 (by decide) 7 (.rip 0x5ed89) (by decide) (by decide) (by decide))

theorem pinned5bb [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op5bb wide).off (op5bb wide).raw := by
  change Slice image 0x5bb [0x40, 0x88, 0x3D, 0x89, 0xED, 0x05, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op5c2 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x5c2 [0x88, 0x2D, 0x84, 0xED, 0x05, 0x00]
    (mov_m8_r8_norex_effect_step_data 0x1000005c2 5 (.rip 0x5ed84) (by decide) (by decide) (by decide))
    (mov_m8_r8_norex_effect_exact_data 0x1000005c2 5 (.rip 0x5ed84) (by decide) (by decide) (by decide))

theorem pinned5c2 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op5c2 wide).off (op5c2 wide).raw := by
  change Slice image 0x5c2 [0x88, 0x2D, 0x84, 0xED, 0x05, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op5c8 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x5c8 [0x88, 0x0D, 0x7F, 0xED, 0x05, 0x00]
    (mov_m8_r8_effect_step_data 0x1000005c8 1 (by decide) (.rip 0x5ed7f) (by decide) (by decide) (by decide))
    (mov_m8_r8_effect_exact_data 0x1000005c8 1 (by decide) (.rip 0x5ed7f) (by decide) (by decide) (by decide))

theorem pinned5c8 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op5c8 wide).off (op5c8 wide).raw := by
  change Slice image 0x5c8 [0x88, 0x0D, 0x7F, 0xED, 0x05, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op5ce [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x5ce [0x48, 0x8B, 0x4D, 0xB0]
    (mov_r64_m64_effect_step_data 0x1000005ce 0x48 (by decide) 1 (.base 5 (.d8 0xb0)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x1000005ce 0x48 (by decide) 1 (.base 5 (.d8 0xb0)) (by decide) (by decide) (by decide))

theorem pinned5ce [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op5ce wide).off (op5ce wide).raw := by
  change Slice image 0x5ce [0x48, 0x8B, 0x4D, 0xB0]
  exact sectionAt (by decide +kernel)

noncomputable def op5d2 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x5d2 [0xC0, 0xE1, 0x02]
    (shl_r8_imm8_effect_step 0x1000005d2 0xe1 0x2 (by decide) (by decide) (by decide))
    (shl_r8_imm8_effect_exact 0x1000005d2 0xe1 0x2 (by decide) (by decide) (by decide))

theorem pinned5d2 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op5d2 wide).off (op5d2 wide).raw := by
  change Slice image 0x5d2 [0xC0, 0xE1, 0x02]
  exact sectionAt (by decide +kernel)

noncomputable def op5d5 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x5d5 [0x88, 0x0D, 0x73, 0xED, 0x05, 0x00]
    (mov_m8_r8_effect_step_data 0x1000005d5 1 (by decide) (.rip 0x5ed73) (by decide) (by decide) (by decide))
    (mov_m8_r8_effect_exact_data 0x1000005d5 1 (by decide) (.rip 0x5ed73) (by decide) (by decide) (by decide))

theorem pinned5d5 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op5d5 wide).off (op5d5 wide).raw := by
  change Slice image 0x5d5 [0x88, 0x0D, 0x73, 0xED, 0x05, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op5db [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x5db [0x44, 0x88, 0x2D, 0x6D, 0xED, 0x05, 0x00]
    (mov_m8_r8_rex_effect_step_data 0x1000005db 0x44 (by decide) 5 (.rip 0x5ed6d) (by decide) (by decide) (by decide))
    (mov_m8_r8_rex_effect_exact_data 0x1000005db 0x44 (by decide) 5 (.rip 0x5ed6d) (by decide) (by decide) (by decide))

theorem pinned5db [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op5db wide).off (op5db wide).raw := by
  change Slice image 0x5db [0x44, 0x88, 0x2D, 0x6D, 0xED, 0x05, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op5e2 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x5e2 [0xB9, 0x00, 0x00, 0x01, 0x00]
    (mov_r32_imm32_effect_step 0x1000005e2 0xb9 (by decide) 0x10000)
    (mov_r32_imm32_effect_exact 0x1000005e2 0xb9 (by decide) 0x10000)

theorem pinned5e2 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op5e2 wide).off (op5e2 wide).raw := by
  change Slice image 0x5e2 [0xB9, 0x00, 0x00, 0x01, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op5e7 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x5e7 [0x48, 0x2B, 0x0D, 0xBA, 0xEC, 0x02, 0x00]
    (sub_r64_m64_effect_step_data 0x1000005e7 0x48 (by decide) 1 (.rip 0x2ecba) (by decide) (by decide) (by decide))
    (sub_r64_m64_effect_exact_data 0x1000005e7 0x48 (by decide) 1 (.rip 0x2ecba) (by decide) (by decide) (by decide))

theorem pinned5e7 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op5e7 wide).off (op5e7 wide).raw := by
  change Slice image 0x5e7 [0x48, 0x2B, 0x0D, 0xBA, 0xEC, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op5ee (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x5ee [0xBF, 0x00, 0x40, 0x00, 0x00]
    (mov_r32_imm32_effect_step 0x1000005ee 0xbf (by decide) 0x4000)
    (mov_r32_imm32_effect_exact 0x1000005ee 0xbf (by decide) 0x4000)

theorem pinned5ee (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op5ee wide).off (op5ee wide).raw := by
  change Slice image 0x5ee [0xBF, 0x00, 0x40, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op5f3 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x5f3 [0x48, 0x39, 0xF9]
    (cmp_r64_r64_effect_step 0x1000005f3 0x48 0xf9 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x1000005f3 0x48 0xf9 (by decide) (by decide))

theorem pinned5f3 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op5f3 wide).off (op5f3 wide).raw := by
  change Slice image 0x5f3 [0x48, 0x39, 0xF9]
  exact sectionAt (by decide +kernel)

noncomputable def op5f6 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x5f6 [0x48, 0x0F, 0x43, 0xCF]
    (StepEffect.atFlags fun c => (cmov_r64_r64_effect_step 0x1000005f6 3 0x48 (by decide) 0xcf (by decide) c))
    (StepExact.atFlags fun c => (cmov_r64_r64_effect_exact 0x1000005f6 3 0x48 (by decide) 0xcf (by decide) c))

theorem pinned5f6 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op5f6 wide).off (op5f6 wide).raw := by
  change Slice image 0x5f6 [0x48, 0x0F, 0x43, 0xCF]
  exact sectionAt (by decide +kernel)

noncomputable def op5fa [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x5fa [0x88, 0x2D, 0x50, 0xED, 0x05, 0x00]
    (mov_m8_r8_norex_effect_step_data 0x1000005fa 5 (.rip 0x5ed50) (by decide) (by decide) (by decide))
    (mov_m8_r8_norex_effect_exact_data 0x1000005fa 5 (.rip 0x5ed50) (by decide) (by decide) (by decide))

theorem pinned5fa [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op5fa wide).off (op5fa wide).raw := by
  change Slice image 0x5fa [0x88, 0x2D, 0x50, 0xED, 0x05, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op600 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x600 [0x88, 0x0D, 0x4B, 0xED, 0x05, 0x00]
    (mov_m8_r8_effect_step_data 0x100000600 1 (by decide) (.rip 0x5ed4b) (by decide) (by decide) (by decide))
    (mov_m8_r8_effect_exact_data 0x100000600 1 (by decide) (.rip 0x5ed4b) (by decide) (by decide) (by decide))

theorem pinned600 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op600 wide).off (op600 wide).raw := by
  change Slice image 0x600 [0x88, 0x0D, 0x4B, 0xED, 0x05, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op606 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x606 [0xC7, 0x05, 0x42, 0xED, 0x05, 0x00, 0x00, 0x00, 0x00, 0x00]
    (mov_m32_imm32_effect_step_data 0x100000606 (.rip 0x5ed42) (by decide) (by decide) (by decide) 0x0)
    (mov_m32_imm32_effect_exact_data 0x100000606 (.rip 0x5ed42) (by decide) (by decide) (by decide) 0x0)

theorem pinned606 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op606 wide).off (op606 wide).raw := by
  change Slice image 0x606 [0xC7, 0x05, 0x42, 0xED, 0x05, 0x00, 0x00, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op610 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x610 [0x85, 0xDB]
    (test_r32_r32_effect_step 0x100000610 0xdb (by decide))
    (test_r32_r32_effect_exact 0x100000610 0xdb (by decide))

theorem pinned610 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op610 wide).off (op610 wide).raw := by
  change Slice image 0x610 [0x85, 0xDB]
  exact sectionAt (by decide +kernel)

noncomputable def op612 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x612 [0x74, 0x0A]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000612)
      (jcc_rel8_effect_step 0x100000612 4 0xa) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000612)
      (jcc_rel8_effect_exact 0x100000612 4 0xa) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned612 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op612 wide).off (op612 wide).raw := by
  change Slice image 0x612 [0x74, 0x0A]
  exact sectionAt (by decide +kernel)

noncomputable def op614 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x614 [0xC7, 0x05, 0x38, 0xED, 0x05, 0x00, 0x02, 0x04, 0x05, 0xB4]
    (mov_m32_imm32_effect_step_data 0x100000614 (.rip 0x5ed38) (by decide) (by decide) (by decide) 0xb4050402)
    (mov_m32_imm32_effect_exact_data 0x100000614 (.rip 0x5ed38) (by decide) (by decide) (by decide) 0xb4050402)

theorem pinned614 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op614 wide).off (op614 wide).raw := by
  change Slice image 0x614 [0xC7, 0x05, 0x38, 0xED, 0x05, 0x00, 0x02, 0x04, 0x05, 0xB4]
  exact sectionAt (by decide +kernel)

noncomputable def op61e [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x61e [0x48, 0x8B, 0x55, 0xD0]
    (mov_r64_m64_effect_step_data 0x10000061e 0x48 (by decide) 2 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x10000061e 0x48 (by decide) 2 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))

theorem pinned61e [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op61e wide).off (op61e wide).raw := by
  change Slice image 0x61e [0x48, 0x8B, 0x55, 0xD0]
  exact sectionAt (by decide +kernel)

noncomputable def op622 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x622 [0x48, 0x85, 0xD2]
    (test_r64_r64_effect_step 0x100000622 0x48 0xd2 (by decide) (by decide))
    (test_r64_r64_effect_exact 0x100000622 0x48 0xd2 (by decide) (by decide))

theorem pinned622 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op622 wide).off (op622 wide).raw := by
  change Slice image 0x622 [0x48, 0x85, 0xD2]
  exact sectionAt (by decide +kernel)

noncomputable def op625 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x625 [0x74, 0x33]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000625)
      (jcc_rel8_effect_step 0x100000625 4 0x33) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000625)
      (jcc_rel8_effect_exact 0x100000625 4 0x33) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned625 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op625 wide).off (op625 wide).raw := by
  change Slice image 0x625 [0x74, 0x33]
  exact sectionAt (by decide +kernel)

noncomputable def op627 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x627 [0x48, 0x8B, 0x45, 0xC0]
    (mov_r64_m64_effect_step_data 0x100000627 0x48 (by decide) 0 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x100000627 0x48 (by decide) 0 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide))

theorem pinned627 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op627 wide).off (op627 wide).raw := by
  change Slice image 0x627 [0x48, 0x8B, 0x45, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op62b (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x62b [0x4A, 0x8D, 0x3C, 0x38]
    (lea_r64_effect_step 0x10000062b 0x4a (by decide) 7 (.sib 0 (some 15) 0 .none) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x10000062b 0x4a (by decide) 7 (.sib 0 (some 15) 0 .none) (by decide) (by decide) (by decide))

theorem pinned62b (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op62b wide).off (op62b wide).raw := by
  change Slice image 0x62b [0x4A, 0x8D, 0x3C, 0x38]
  exact sectionAt (by decide +kernel)

noncomputable def op62f (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x62f [0x48, 0x83, 0xC7, 0x36]
    (add_r64_imm8_effect_step 0x10000062f 0x48 0xc7 0x36 (by decide) (by decide) (by decide))
    (add_r64_imm8_effect_exact 0x10000062f 0x48 0xc7 0x36 (by decide) (by decide) (by decide))

theorem pinned62f (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op62f wide).off (op62f wide).raw := by
  change Slice image 0x62f [0x48, 0x83, 0xC7, 0x36]
  exact sectionAt (by decide +kernel)

noncomputable def op633 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x633 [0x48, 0x8B, 0x75, 0xB8]
    (mov_r64_m64_effect_step_data 0x100000633 0x48 (by decide) 6 (.base 5 (.d8 0xb8)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x100000633 0x48 (by decide) 6 (.base 5 (.d8 0xb8)) (by decide) (by decide) (by decide))

theorem pinned633 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op633 wide).off (op633 wide).raw := by
  change Slice image 0x633 [0x48, 0x8B, 0x75, 0xB8]
  exact sectionAt (by decide +kernel)

noncomputable def op637 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x637 [0xE8, 0xE3, 0xF9, 0xFF, 0xFF]
    (call_rel32_effect_step_data 0x100000637 0xfffff9e3 (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x100000637 0xfffff9e3 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned637 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op637 wide).off (op637 wide).raw := by
  change Slice image 0x637 [0xE8, 0xE3, 0xF9, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op63c [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x63c [0x48, 0x8B, 0x55, 0xD0]
    (mov_r64_m64_effect_step_data 0x10000063c 0x48 (by decide) 2 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x10000063c 0x48 (by decide) 2 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))

theorem pinned63c [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op63c wide).off (op63c wide).raw := by
  change Slice image 0x63c [0x48, 0x8B, 0x55, 0xD0]
  exact sectionAt (by decide +kernel)

noncomputable def op640 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x640 [0x44, 0x8B, 0x0D, 0x45, 0xEC, 0x02, 0x00]
    (mov_r32_m32_effect_step_data 0x100000640 0x44 (by decide) 1 (.rip 0x2ec45) (by decide) (by decide) (by decide))
    (mov_r32_m32_effect_exact_data 0x100000640 0x44 (by decide) 1 (.rip 0x2ec45) (by decide) (by decide) (by decide))

theorem pinned640 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op640 wide).off (op640 wide).raw := by
  change Slice image 0x640 [0x44, 0x8B, 0x0D, 0x45, 0xEC, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op647 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x647 [0x44, 0x8B, 0x15, 0x42, 0xEC, 0x02, 0x00]
    (mov_r32_m32_effect_step_data 0x100000647 0x44 (by decide) 2 (.rip 0x2ec42) (by decide) (by decide) (by decide))
    (mov_r32_m32_effect_exact_data 0x100000647 0x44 (by decide) 2 (.rip 0x2ec42) (by decide) (by decide) (by decide))

theorem pinned647 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op647 wide).off (op647 wide).raw := by
  change Slice image 0x647 [0x44, 0x8B, 0x15, 0x42, 0xEC, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op64e (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x64e [0x44, 0x89, 0xC8]
    (mov_r32_r32_rex_effect_step 0x10000064e 0x44 0xc8 (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x10000064e 0x44 0xc8 (by decide) (by decide))

theorem pinned64e (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op64e wide).off (op64e wide).raw := by
  change Slice image 0x64e [0x44, 0x89, 0xC8]
  exact sectionAt (by decide +kernel)

noncomputable def op651 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x651 [0xC1, 0xE8, 0x10]
    (shr_r32_imm8_effect_step 0x100000651 0xe8 0x10 (by decide) (by decide))
    (shr_r32_imm8_effect_exact 0x100000651 0xe8 0x10 (by decide) (by decide))

theorem pinned651 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op651 wide).off (op651 wide).raw := by
  change Slice image 0x651 [0xC1, 0xE8, 0x10]
  exact sectionAt (by decide +kernel)

noncomputable def op654 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x654 [0x44, 0x89, 0xD6]
    (mov_r32_r32_rex_effect_step 0x100000654 0x44 0xd6 (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x100000654 0x44 0xd6 (by decide) (by decide))

theorem pinned654 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op654 wide).off (op654 wide).raw := by
  change Slice image 0x654 [0x44, 0x89, 0xD6]
  exact sectionAt (by decide +kernel)

noncomputable def op657 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x657 [0xC1, 0xEE, 0x10]
    (shr_r32_imm8_effect_step 0x100000657 0xee 0x10 (by decide) (by decide))
    (shr_r32_imm8_effect_exact 0x100000657 0xee 0x10 (by decide) (by decide))

theorem pinned657 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op657 wide).off (op657 wide).raw := by
  change Slice image 0x657 [0xC1, 0xEE, 0x10]
  exact sectionAt (by decide +kernel)

noncomputable def op65a (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x65a [0xB9, 0xFF, 0xFF, 0x00, 0x00]
    (mov_r32_imm32_effect_step 0x10000065a 0xb9 (by decide) 0xffff)
    (mov_r32_imm32_effect_exact 0x10000065a 0xb9 (by decide) 0xffff)

theorem pinned65a (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op65a wide).off (op65a wide).raw := by
  change Slice image 0x65a [0xB9, 0xFF, 0xFF, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op65f (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x65f [0x41, 0x21, 0xC9]
    (and_r32_r32_rex_effect_step 0x10000065f 0x41 0xc9 (by decide) (by decide))
    (and_r32_r32_rex_effect_exact 0x10000065f 0x41 0xc9 (by decide) (by decide))

theorem pinned65f (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op65f wide).off (op65f wide).raw := by
  change Slice image 0x65f [0x41, 0x21, 0xC9]
  exact sectionAt (by decide +kernel)

noncomputable def op662 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x662 [0x41, 0x21, 0xCA]
    (and_r32_r32_rex_effect_step 0x100000662 0x41 0xca (by decide) (by decide))
    (and_r32_r32_rex_effect_exact 0x100000662 0x41 0xca (by decide) (by decide))

theorem pinned662 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op662 wide).off (op662 wide).raw := by
  change Slice image 0x662 [0x41, 0x21, 0xCA]
  exact sectionAt (by decide +kernel)

noncomputable def op665 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x665 [0x44, 0x01, 0xE0]
    (add_r32_r32_rex_effect_step 0x100000665 0x44 0xe0 (by decide) (by decide))
    (add_r32_r32_rex_effect_exact 0x100000665 0x44 0xe0 (by decide) (by decide))

theorem pinned665 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op665 wide).off (op665 wide).raw := by
  change Slice image 0x665 [0x44, 0x01, 0xE0]
  exact sectionAt (by decide +kernel)

noncomputable def op668 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x668 [0x01, 0xF0]
    (add_r32_r32_effect_step 0x100000668 0xf0 (by decide))
    (add_r32_r32_effect_exact 0x100000668 0xf0 (by decide))

theorem pinned668 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op668 wide).off (op668 wide).raw := by
  change Slice image 0x668 [0x01, 0xF0]
  exact sectionAt (by decide +kernel)

noncomputable def op66a (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x66a [0x44, 0x01, 0xC8]
    (add_r32_r32_rex_effect_step 0x10000066a 0x44 0xc8 (by decide) (by decide))
    (add_r32_r32_rex_effect_exact 0x10000066a 0x44 0xc8 (by decide) (by decide))

theorem pinned66a (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op66a wide).off (op66a wide).raw := by
  change Slice image 0x66a [0x44, 0x01, 0xC8]
  exact sectionAt (by decide +kernel)

noncomputable def op66d (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x66d [0x44, 0x01, 0xD0]
    (add_r32_r32_rex_effect_step 0x10000066d 0x44 0xd0 (by decide) (by decide))
    (add_r32_r32_rex_effect_exact 0x10000066d 0x44 0xd0 (by decide) (by decide))

theorem pinned66d (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op66d wide).off (op66d wide).raw := by
  change Slice image 0x66d [0x44, 0x01, 0xD0]
  exact sectionAt (by decide +kernel)

noncomputable def op670 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x670 [0x83, 0xC0, 0x06]
    (add_r32_imm8_effect_step 0x100000670 0xc0 0x6 (by decide) (by decide))
    (add_r32_imm8_effect_exact 0x100000670 0xc0 0x6 (by decide) (by decide))

theorem pinned670 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op670 wide).off (op670 wide).raw := by
  change Slice image 0x670 [0x83, 0xC0, 0x06]
  exact sectionAt (by decide +kernel)

noncomputable def op673 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x673 [0xB9, 0x23, 0x00, 0x00, 0x00]
    (mov_r32_imm32_effect_step 0x100000673 0xb9 (by decide) 0x23)
    (mov_r32_imm32_effect_exact 0x100000673 0xb9 (by decide) 0x23)

theorem pinned673 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op673 wide).off (op673 wide).raw := by
  change Slice image 0x673 [0xB9, 0x23, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op678 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x678 [0x42, 0x0F, 0xB7, 0x74, 0x39, 0xFF]
    (movzx_r32_m16_rex_effect_step_data 0x100000678 0x42 (by decide) 6 (.sib 1 (some 15) 0 (.d8 0xff)) (by decide) (by decide) (by decide))
    (movzx_r32_m16_rex_effect_exact_data 0x100000678 0x42 (by decide) 6 (.sib 1 (some 15) 0 (.d8 0xff)) (by decide) (by decide) (by decide))

theorem pinned678 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op678 wide).off (op678 wide).raw := by
  change Slice image 0x678 [0x42, 0x0F, 0xB7, 0x74, 0x39, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op67e (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x67e [0x66, 0xC1, 0xC6, 0x08]
    (rol_r16_imm8_effect_step 0x10000067e 0xc6 0x8 (by decide) (by decide))
    (rol_r16_imm8_effect_exact 0x10000067e 0xc6 0x8 (by decide) (by decide))

theorem pinned67e (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op67e wide).off (op67e wide).raw := by
  change Slice image 0x67e [0x66, 0xC1, 0xC6, 0x08]
  exact sectionAt (by decide +kernel)

noncomputable def op682 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x682 [0x0F, 0xB7, 0xF6]
    (movzx_r32_r16_effect_step 0x100000682 0xf6 (by decide))
    (movzx_r32_r16_effect_exact 0x100000682 0xf6 (by decide))

theorem pinned682 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op682 wide).off (op682 wide).raw := by
  change Slice image 0x682 [0x0F, 0xB7, 0xF6]
  exact sectionAt (by decide +kernel)

noncomputable def op685 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x685 [0x01, 0xF0]
    (add_r32_r32_effect_step 0x100000685 0xf0 (by decide))
    (add_r32_r32_effect_exact 0x100000685 0xf0 (by decide))

theorem pinned685 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op685 wide).off (op685 wide).raw := by
  change Slice image 0x685 [0x01, 0xF0]
  exact sectionAt (by decide +kernel)

noncomputable def op687 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x687 [0x48, 0x8D, 0x71, 0x02]
    (lea_r64_effect_step 0x100000687 0x48 (by decide) 6 (.base 1 (.d8 0x2)) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100000687 0x48 (by decide) 6 (.base 1 (.d8 0x2)) (by decide) (by decide) (by decide))

theorem pinned687 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op687 wide).off (op687 wide).raw := by
  change Slice image 0x687 [0x48, 0x8D, 0x71, 0x02]
  exact sectionAt (by decide +kernel)

noncomputable def op68b (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x68b [0x48, 0x83, 0xC1, 0xE0]
    (add_r64_imm8_effect_step 0x10000068b 0x48 0xc1 0xe0 (by decide) (by decide) (by decide))
    (add_r64_imm8_effect_exact 0x10000068b 0x48 0xc1 0xe0 (by decide) (by decide) (by decide))

theorem pinned68b (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op68b wide).off (op68b wide).raw := by
  change Slice image 0x68b [0x48, 0x83, 0xC1, 0xE0]
  exact sectionAt (by decide +kernel)

noncomputable def op68f (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x68f [0x4C, 0x39, 0xE1]
    (cmp_r64_r64_effect_step 0x10000068f 0x4c 0xe1 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x10000068f 0x4c 0xe1 (by decide) (by decide))

theorem pinned68f (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op68f wide).off (op68f wide).raw := by
  change Slice image 0x68f [0x4C, 0x39, 0xE1]
  exact sectionAt (by decide +kernel)

noncomputable def op692 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x692 [0x48, 0x89, 0xF1]
    (mov_r64_r64_effect_step 0x100000692 0x48 0xf1 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100000692 0x48 0xf1 (by decide) (by decide))

theorem pinned692 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op692 wide).off (op692 wide).raw := by
  change Slice image 0x692 [0x48, 0x89, 0xF1]
  exact sectionAt (by decide +kernel)

noncomputable def op695 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x695 [0x72, 0xE1]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000695)
      (jcc_rel8_effect_step 0x100000695 2 0xe1) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000695)
      (jcc_rel8_effect_exact 0x100000695 2 0xe1) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned695 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op695 wide).off (op695 wide).raw := by
  change Slice image 0x695 [0x72, 0xE1]
  exact sectionAt (by decide +kernel)

noncomputable def op697 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x697 [0xF6, 0xC2, 0x01]
    (test_r8_imm8_low_effect_step 0x100000697 0xc2 0x1 (by decide) (by decide) (by decide))
    (test_r8_imm8_low_effect_exact 0x100000697 0xc2 0x1 (by decide) (by decide) (by decide))

theorem pinned697 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op697 wide).off (op697 wide).raw := by
  change Slice image 0x697 [0xF6, 0xC2, 0x01]
  exact sectionAt (by decide +kernel)

noncomputable def op69a [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x69a [0x74, 0x0B]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000069a)
      (jcc_rel8_effect_step 0x10000069a 4 0xb) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000069a)
      (jcc_rel8_effect_exact 0x10000069a 4 0xb) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned69a [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op69a wide).off (op69a wide).raw := by
  change Slice image 0x69a [0x74, 0x0B]
  exact sectionAt (by decide +kernel)

noncomputable def op69c [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x69c [0x43, 0x0F, 0xB6, 0x4C, 0x3C, 0x21]
    (movzx_r32_m8_rex_effect_step_data 0x10000069c 0x43 (by decide) 1 (.sib 12 (some 15) 0 (.d8 0x21)) (by decide) (by decide) (by decide))
    (movzx_r32_m8_rex_effect_exact_data 0x10000069c 0x43 (by decide) 1 (.sib 12 (some 15) 0 (.d8 0x21)) (by decide) (by decide) (by decide))

theorem pinned69c [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op69c wide).off (op69c wide).raw := by
  change Slice image 0x69c [0x43, 0x0F, 0xB6, 0x4C, 0x3C, 0x21]
  exact sectionAt (by decide +kernel)

noncomputable def op6a2 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x6a2 [0xC1, 0xE1, 0x08]
    (shl_r32_imm8_effect_step 0x1000006a2 0xe1 0x8 (by decide) (by decide))
    (shl_r32_imm8_effect_exact 0x1000006a2 0xe1 0x8 (by decide) (by decide))

theorem pinned6a2 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op6a2 wide).off (op6a2 wide).raw := by
  change Slice image 0x6a2 [0xC1, 0xE1, 0x08]
  exact sectionAt (by decide +kernel)

noncomputable def op6a5 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x6a5 [0x01, 0xC8]
    (add_r32_r32_effect_step 0x1000006a5 0xc8 (by decide))
    (add_r32_r32_effect_exact 0x1000006a5 0xc8 (by decide))

theorem pinned6a5 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op6a5 wide).off (op6a5 wide).raw := by
  change Slice image 0x6a5 [0x01, 0xC8]
  exact sectionAt (by decide +kernel)

noncomputable def op6a7 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x6a7 [0x3D, 0x00, 0x00, 0x01, 0x00]
    (cmp_eax_imm32_effect_step 0x1000006a7 0x10000)
    (cmp_eax_imm32_effect_exact 0x1000006a7 0x10000)

theorem pinned6a7 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op6a7 wide).off (op6a7 wide).raw := by
  change Slice image 0x6a7 [0x3D, 0x00, 0x00, 0x01, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op6ac [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x6ac [0x72, 0x12]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000006ac)
      (jcc_rel8_effect_step 0x1000006ac 2 0x12) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000006ac)
      (jcc_rel8_effect_exact 0x1000006ac 2 0x12) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned6ac [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op6ac wide).off (op6ac wide).raw := by
  change Slice image 0x6ac [0x72, 0x12]
  exact sectionAt (by decide +kernel)

noncomputable def op6ae (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x6ae [0xB9, 0xFF, 0xFF, 0x00, 0x00]
    (mov_r32_imm32_effect_step 0x1000006ae 0xb9 (by decide) 0xffff)
    (mov_r32_imm32_effect_exact 0x1000006ae 0xb9 (by decide) 0xffff)

theorem pinned6ae (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op6ae wide).off (op6ae wide).raw := by
  change Slice image 0x6ae [0xB9, 0xFF, 0xFF, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op6b3 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x6b3 [0x89, 0xC2]
    (mov_r32_r32_effect_step 0x1000006b3 0xc2 (by decide))
    (mov_r32_r32_effect_exact 0x1000006b3 0xc2 (by decide))

theorem pinned6b3 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op6b3 wide).off (op6b3 wide).raw := by
  change Slice image 0x6b3 [0x89, 0xC2]
  exact sectionAt (by decide +kernel)

noncomputable def op6b5 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x6b5 [0xC1, 0xEA, 0x10]
    (shr_r32_imm8_effect_step 0x1000006b5 0xea 0x10 (by decide) (by decide))
    (shr_r32_imm8_effect_exact 0x1000006b5 0xea 0x10 (by decide) (by decide))

theorem pinned6b5 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op6b5 wide).off (op6b5 wide).raw := by
  change Slice image 0x6b5 [0xC1, 0xEA, 0x10]
  exact sectionAt (by decide +kernel)

noncomputable def op6b8 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x6b8 [0x21, 0xC8]
    (and_r32_r32_effect_step 0x1000006b8 0xc8 (by decide))
    (and_r32_r32_effect_exact 0x1000006b8 0xc8 (by decide))

theorem pinned6b8 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op6b8 wide).off (op6b8 wide).raw := by
  change Slice image 0x6b8 [0x21, 0xC8]
  exact sectionAt (by decide +kernel)

noncomputable def op6ba (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x6ba [0x01, 0xD0]
    (add_r32_r32_effect_step 0x1000006ba 0xd0 (by decide))
    (add_r32_r32_effect_exact 0x1000006ba 0xd0 (by decide))

theorem pinned6ba (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op6ba wide).off (op6ba wide).raw := by
  change Slice image 0x6ba [0x01, 0xD0]
  exact sectionAt (by decide +kernel)

noncomputable def op6bc (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x6bc [0x39, 0xC8]
    (cmp_r32_r32_effect_step 0x1000006bc 0xc8 (by decide))
    (cmp_r32_r32_effect_exact 0x1000006bc 0xc8 (by decide))

theorem pinned6bc (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op6bc wide).off (op6bc wide).raw := by
  change Slice image 0x6bc [0x39, 0xC8]
  exact sectionAt (by decide +kernel)

noncomputable def op6be [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x6be [0x77, 0xF3]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000006be)
      (jcc_rel8_effect_step 0x1000006be 7 0xf3) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000006be)
      (jcc_rel8_effect_exact 0x1000006be 7 0xf3) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned6be [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op6be wide).off (op6be wide).raw := by
  change Slice image 0x6be [0x77, 0xF3]
  exact sectionAt (by decide +kernel)

noncomputable def op6c0 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x6c0 [0xF7, 0xD0]
    (not_r32_effect_step 0x1000006c0 0xd0 (by decide) (by decide))
    (not_r32_effect_exact 0x1000006c0 0xd0 (by decide) (by decide))

theorem pinned6c0 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op6c0 wide).off (op6c0 wide).raw := by
  change Slice image 0x6c0 [0xF7, 0xD0]
  exact sectionAt (by decide +kernel)

noncomputable def op6c2 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x6c2 [0x66, 0xC1, 0xC0, 0x08]
    (rol_r16_imm8_effect_step 0x1000006c2 0xc0 0x8 (by decide) (by decide))
    (rol_r16_imm8_effect_exact 0x1000006c2 0xc0 0x8 (by decide) (by decide))

theorem pinned6c2 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op6c2 wide).off (op6c2 wide).raw := by
  change Slice image 0x6c2 [0x66, 0xC1, 0xC0, 0x08]
  exact sectionAt (by decide +kernel)

noncomputable def op6c6 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x6c6 [0x66, 0x89, 0x05, 0x85, 0xEC, 0x05, 0x00]
    (mov_m16_r16_effect_step_data 0x1000006c6 0 (.rip 0x5ec85) (by decide) (by decide) (by decide))
    (mov_m16_r16_effect_exact_data 0x1000006c6 0 (.rip 0x5ec85) (by decide) (by decide) (by decide))

theorem pinned6c6 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op6c6 wide).off (op6c6 wide).raw := by
  change Slice image 0x6c6 [0x66, 0x89, 0x05, 0x85, 0xEC, 0x05, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op6cd (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x6cd [0x31, 0xDB]
    (xor_r32_r32_effect_step 0x1000006cd 0xdb (by decide))
    (xor_r32_r32_effect_exact 0x1000006cd 0xdb (by decide))

theorem pinned6cd (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op6cd wide).off (op6cd wide).raw := by
  change Slice image 0x6cd [0x31, 0xDB]
  exact sectionAt (by decide +kernel)

noncomputable def op6cf (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x6cf [0x4C, 0x8D, 0x3D, 0x4A, 0xEC, 0x05, 0x00]
    (lea_r64_effect_step 0x1000006cf 0x4c (by decide) 7 (.rip 0x5ec4a) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000006cf 0x4c (by decide) 7 (.rip 0x5ec4a) (by decide) (by decide) (by decide))

theorem pinned6cf (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op6cf wide).off (op6cf wide).raw := by
  change Slice image 0x6cf [0x4C, 0x8D, 0x3D, 0x4A, 0xEC, 0x05, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op6d6 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x6d6 [0xF6, 0xC3, 0x3F]
    (test_r8_imm8_low_effect_step 0x1000006d6 0xc3 0x3f (by decide) (by decide) (by decide))
    (test_r8_imm8_low_effect_exact 0x1000006d6 0xc3 0x3f (by decide) (by decide) (by decide))

theorem pinned6d6 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op6d6 wide).off (op6d6 wide).raw := by
  change Slice image 0x6d6 [0xF6, 0xC3, 0x3F]
  exact sectionAt (by decide +kernel)

noncomputable def op6d9 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x6d9 [0x75, 0x09]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000006d9)
      (jcc_rel8_effect_step 0x1000006d9 5 0x9) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000006d9)
      (jcc_rel8_effect_exact 0x1000006d9 5 0x9) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned6d9 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op6d9 wide).off (op6d9 wide).raw := by
  change Slice image 0x6d9 [0x75, 0x09]
  exact sectionAt (by decide +kernel)

noncomputable def op6db [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x6db [0xE8, 0xCA, 0x0B, 0x00, 0x00]
    (call_rel32_effect_step_data 0x1000006db 0xbca (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x1000006db 0xbca (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned6db [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op6db wide).off (op6db wide).raw := by
  change Slice image 0x6db [0xE8, 0xCA, 0x0B, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op6e0 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x6e0 [0x85, 0xC0]
    (test_r32_r32_effect_step 0x1000006e0 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x1000006e0 0xc0 (by decide))

theorem pinned6e0 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op6e0 wide).off (op6e0 wide).raw := by
  change Slice image 0x6e0 [0x85, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op6e2 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x6e2 [0x74, 0x6D]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000006e2)
      (jcc_rel8_effect_step 0x1000006e2 4 0x6d) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000006e2)
      (jcc_rel8_effect_exact 0x1000006e2 4 0x6d) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned6e2 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op6e2 wide).off (op6e2 wide).raw := by
  change Slice image 0x6e2 [0x74, 0x6D]
  exact sectionAt (by decide +kernel)

noncomputable def op6e4 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x6e4 [0xBF, 0x22, 0x00, 0x00, 0x00]
    (mov_r32_imm32_effect_step 0x1000006e4 0xbf (by decide) 0x22)
    (mov_r32_imm32_effect_exact 0x1000006e4 0xbf (by decide) 0x22)

theorem pinned6e4 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op6e4 wide).off (op6e4 wide).raw := by
  change Slice image 0x6e4 [0xBF, 0x22, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op6e9 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x6e9 [0x4C, 0x89, 0xFE]
    (mov_r64_r64_effect_step 0x1000006e9 0x4c 0xfe (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000006e9 0x4c 0xfe (by decide) (by decide))

theorem pinned6e9 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op6e9 wide).off (op6e9 wide).raw := by
  change Slice image 0x6e9 [0x4C, 0x89, 0xFE]
  exact sectionAt (by decide +kernel)

noncomputable def op6ec (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x6ec [0x4C, 0x89, 0xF2]
    (mov_r64_r64_effect_step 0x1000006ec 0x4c 0xf2 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000006ec 0x4c 0xf2 (by decide) (by decide))

theorem pinned6ec (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op6ec wide).off (op6ec wide).raw := by
  change Slice image 0x6ec [0x4C, 0x89, 0xF2]
  exact sectionAt (by decide +kernel)

noncomputable def op6ef [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x6ef [0xE8, 0xF2, 0x07, 0x00, 0x00]
    (call_rel32_effect_step_data 0x1000006ef 0x7f2 (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x1000006ef 0x7f2 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned6ef [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op6ef wide).off (op6ef wide).raw := by
  change Slice image 0x6ef [0xE8, 0xF2, 0x07, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op6f4 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x6f4 [0x4C, 0x39, 0xF0]
    (cmp_r64_r64_effect_step 0x1000006f4 0x4c 0xf0 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x1000006f4 0x4c 0xf0 (by decide) (by decide))

theorem pinned6f4 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op6f4 wide).off (op6f4 wide).raw := by
  change Slice image 0x6f4 [0x4C, 0x39, 0xF0]
  exact sectionAt (by decide +kernel)

noncomputable def op6f7 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x6f7 [0x74, 0x29]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000006f7)
      (jcc_rel8_effect_step 0x1000006f7 4 0x29) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000006f7)
      (jcc_rel8_effect_exact 0x1000006f7 4 0x29) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned6f7 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op6f7 wide).off (op6f7 wide).raw := by
  change Slice image 0x6f7 [0x74, 0x29]
  exact sectionAt (by decide +kernel)

noncomputable def op6f9 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x6f9 [0x81, 0xFB, 0x3F, 0x42, 0x0F, 0x00]
    (cmp_r32_imm32_effect_step 0x1000006f9 0xfb 0xf423f (by decide) (by decide))
    (cmp_r32_imm32_effect_exact 0x1000006f9 0xfb 0xf423f (by decide) (by decide))

theorem pinned6f9 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op6f9 wide).off (op6f9 wide).raw := by
  change Slice image 0x6f9 [0x81, 0xFB, 0x3F, 0x42, 0x0F, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op6ff [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x6ff [0x77, 0x08]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000006ff)
      (jcc_rel8_effect_step 0x1000006ff 7 0x8) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000006ff)
      (jcc_rel8_effect_exact 0x1000006ff 7 0x8) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned6ff [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op6ff wide).off (op6ff wide).raw := by
  change Slice image 0x6ff [0x77, 0x08]
  exact sectionAt (by decide +kernel)

noncomputable def op701 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x701 [0xFF, 0xC3]
    (inc_r32_effect_step 0x100000701 0xc3 (by decide) (by decide))
    (inc_r32_effect_exact 0x100000701 0xc3 (by decide) (by decide))

theorem pinned701 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op701 wide).off (op701 wide).raw := by
  change Slice image 0x701 [0xFF, 0xC3]
  exact sectionAt (by decide +kernel)

noncomputable def op703 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x703 [0x48, 0x83, 0xF8, 0xF5]
    (cmp_r64_imm8_effect_step 0x100000703 0x48 0xf8 0xf5 (by decide) (by decide) (by decide))
    (cmp_r64_imm8_effect_exact 0x100000703 0x48 0xf8 0xf5 (by decide) (by decide) (by decide))

theorem pinned703 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op703 wide).off (op703 wide).raw := by
  change Slice image 0x703 [0x48, 0x83, 0xF8, 0xF5]
  exact sectionAt (by decide +kernel)

noncomputable def op707 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x707 [0x74, 0xCD]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000707)
      (jcc_rel8_effect_step 0x100000707 4 0xcd) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000707)
      (jcc_rel8_effect_exact 0x100000707 4 0xcd) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned707 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op707 wide).off (op707 wide).raw := by
  change Slice image 0x707 [0x74, 0xCD]
  exact sectionAt (by decide +kernel)

noncomputable def op709 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x709 [0x48, 0x83, 0xF8, 0xF3]
    (cmp_r64_imm8_effect_step 0x100000709 0x48 0xf8 0xf3 (by decide) (by decide) (by decide))
    (cmp_r64_imm8_effect_exact 0x100000709 0x48 0xf8 0xf3 (by decide) (by decide) (by decide))

theorem pinned709 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op709 wide).off (op709 wide).raw := by
  change Slice image 0x709 [0x48, 0x83, 0xF8, 0xF3]
  exact sectionAt (by decide +kernel)

noncomputable def op70d [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x70d [0x75, 0x36]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000070d)
      (jcc_rel8_effect_step 0x10000070d 5 0x36) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000070d)
      (jcc_rel8_effect_exact 0x10000070d 5 0x36) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned70d [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op70d wide).off (op70d wide).raw := by
  change Slice image 0x70d [0x75, 0x36]
  exact sectionAt (by decide +kernel)

noncomputable def op70f [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x70f [0x48, 0xFF, 0x05, 0xFA, 0xEB, 0x02, 0x00]
    (inc_m64_effect_step_data 0x10000070f 0x48 (by decide) (.rip 0x2ebfa) (by decide) (by decide) (by decide))
    (inc_m64_effect_exact_data 0x10000070f 0x48 (by decide) (.rip 0x2ebfa) (by decide) (by decide) (by decide))

theorem pinned70f [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op70f wide).off (op70f wide).raw := by
  change Slice image 0x70f [0x48, 0xFF, 0x05, 0xFA, 0xEB, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op716 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x716 [0x48, 0x8D, 0x05, 0x35, 0x6C, 0x02, 0x00]
    (lea_r64_effect_step 0x100000716 0x48 (by decide) 0 (.rip 0x26c35) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100000716 0x48 (by decide) 0 (.rip 0x26c35) (by decide) (by decide) (by decide))

theorem pinned716 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op716 wide).off (op716 wide).raw := by
  change Slice image 0x716 [0x48, 0x8D, 0x05, 0x35, 0x6C, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op71d [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x71d [0xE9, 0x00, 0xFD, 0xFF, 0xFF]
    (jmp_rel32_effect_step_data 0x10000071d 0xfffffd00 (Nat.lt_of_lt_of_le (by decide) wide))
    (jmp_rel32_effect_exact_data 0x10000071d 0xfffffd00 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned71d [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op71d wide).off (op71d wide).raw := by
  change Slice image 0x71d [0xE9, 0x00, 0xFD, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op722 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x722 [0x48, 0xFF, 0x05, 0xAF, 0xEB, 0x02, 0x00]
    (inc_m64_effect_step_data 0x100000722 0x48 (by decide) (.rip 0x2ebaf) (by decide) (by decide) (by decide))
    (inc_m64_effect_exact_data 0x100000722 0x48 (by decide) (.rip 0x2ebaf) (by decide) (by decide) (by decide))

theorem pinned722 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op722 wide).off (op722 wide).raw := by
  change Slice image 0x722 [0x48, 0xFF, 0x05, 0xAF, 0xEB, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op729 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x729 [0x48, 0x8B, 0x45, 0xD0]
    (mov_r64_m64_effect_step_data 0x100000729 0x48 (by decide) 0 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x100000729 0x48 (by decide) 0 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))

theorem pinned729 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op729 wide).off (op729 wide).raw := by
  change Slice image 0x729 [0x48, 0x8B, 0x45, 0xD0]
  exact sectionAt (by decide +kernel)

noncomputable def op72d [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x72d [0x48, 0x01, 0x05, 0xCC, 0xEB, 0x02, 0x00]
    (add_m64_r64_effect_step_data 0x10000072d 0x48 (by decide) 0 (.rip 0x2ebcc) (by decide) (by decide) (by decide))
    (add_m64_r64_effect_exact_data 0x10000072d 0x48 (by decide) 0 (.rip 0x2ebcc) (by decide) (by decide) (by decide))

theorem pinned72d [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op72d wide).off (op72d wide).raw := by
  change Slice image 0x72d [0x48, 0x01, 0x05, 0xCC, 0xEB, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op734 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x734 [0x31, 0xC0]
    (xor_r32_r32_effect_step 0x100000734 0xc0 (by decide))
    (xor_r32_r32_effect_exact 0x100000734 0xc0 (by decide))

theorem pinned734 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op734 wide).off (op734 wide).raw := by
  change Slice image 0x734 [0x31, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op736 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x736 [0x48, 0x83, 0xC4, 0x28]
    (add_r64_imm8_effect_step 0x100000736 0x48 0xc4 0x28 (by decide) (by decide) (by decide))
    (add_r64_imm8_effect_exact 0x100000736 0x48 0xc4 0x28 (by decide) (by decide) (by decide))

theorem pinned736 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op736 wide).off (op736 wide).raw := by
  change Slice image 0x736 [0x48, 0x83, 0xC4, 0x28]
  exact sectionAt (by decide +kernel)

noncomputable def op73a [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x73a [0x5B]
    (pop_r64_effect_step_data 0x10000073a 0x5b (by decide) (by decide))
    (pop_r64_effect_exact_data 0x10000073a 0x5b (by decide))

theorem pinned73a [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op73a wide).off (op73a wide).raw := by
  change Slice image 0x73a [0x5B]
  exact sectionAt (by decide +kernel)

noncomputable def op73b [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x73b [0x41, 0x5C]
    (pop_r64_rex_effect_step_data 0x10000073b 0x41 0x5c (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x10000073b 0x41 0x5c (by decide) (by decide))

theorem pinned73b [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op73b wide).off (op73b wide).raw := by
  change Slice image 0x73b [0x41, 0x5C]
  exact sectionAt (by decide +kernel)

noncomputable def op73d [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x73d [0x41, 0x5D]
    (pop_r64_rex_effect_step_data 0x10000073d 0x41 0x5d (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x10000073d 0x41 0x5d (by decide) (by decide))

theorem pinned73d [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op73d wide).off (op73d wide).raw := by
  change Slice image 0x73d [0x41, 0x5D]
  exact sectionAt (by decide +kernel)

noncomputable def op73f [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x73f [0x41, 0x5E]
    (pop_r64_rex_effect_step_data 0x10000073f 0x41 0x5e (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x10000073f 0x41 0x5e (by decide) (by decide))

theorem pinned73f [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op73f wide).off (op73f wide).raw := by
  change Slice image 0x73f [0x41, 0x5E]
  exact sectionAt (by decide +kernel)

noncomputable def op741 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x741 [0x41, 0x5F]
    (pop_r64_rex_effect_step_data 0x100000741 0x41 0x5f (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x100000741 0x41 0x5f (by decide) (by decide))

theorem pinned741 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op741 wide).off (op741 wide).raw := by
  change Slice image 0x741 [0x41, 0x5F]
  exact sectionAt (by decide +kernel)

noncomputable def op743 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x743 [0x5D]
    (pop_r64_effect_step_data 0x100000743 0x5d (by decide) (by decide))
    (pop_r64_effect_exact_data 0x100000743 0x5d (by decide))

theorem pinned743 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op743 wide).off (op743 wide).raw := by
  change Slice image 0x743 [0x5D]
  exact sectionAt (by decide +kernel)

noncomputable def op744 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x744 [0xC3]
    (ret_effect_step_data 0x100000744)
    (ret_effect_exact_data 0x100000744)

theorem pinned744 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op744 wide).off (op744 wide).raw := by
  change Slice image 0x744 [0xC3]
  exact sectionAt (by decide +kernel)

noncomputable def op745 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x745 [0x48, 0x8D, 0x05, 0x59, 0x70, 0x02, 0x00]
    (lea_r64_effect_step 0x100000745 0x48 (by decide) 0 (.rip 0x27059) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100000745 0x48 (by decide) 0 (.rip 0x27059) (by decide) (by decide) (by decide))

theorem pinned745 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op745 wide).off (op745 wide).raw := by
  change Slice image 0x745 [0x48, 0x8D, 0x05, 0x59, 0x70, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op74c [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x74c [0xE9, 0xD1, 0xFC, 0xFF, 0xFF]
    (jmp_rel32_effect_step_data 0x10000074c 0xfffffcd1 (Nat.lt_of_lt_of_le (by decide) wide))
    (jmp_rel32_effect_exact_data 0x10000074c 0xfffffcd1 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned74c [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op74c wide).off (op74c wide).raw := by
  change Slice image 0x74c [0xE9, 0xD1, 0xFC, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op751 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x751 [0x48, 0x8D, 0x05, 0x39, 0x6A, 0x02, 0x00]
    (lea_r64_effect_step 0x100000751 0x48 (by decide) 0 (.rip 0x26a39) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100000751 0x48 (by decide) 0 (.rip 0x26a39) (by decide) (by decide) (by decide))

theorem pinned751 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op751 wide).off (op751 wide).raw := by
  change Slice image 0x751 [0x48, 0x8D, 0x05, 0x39, 0x6A, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op758 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x758 [0xE9, 0xC5, 0xFC, 0xFF, 0xFF]
    (jmp_rel32_effect_step_data 0x100000758 0xfffffcc5 (Nat.lt_of_lt_of_le (by decide) wide))
    (jmp_rel32_effect_exact_data 0x100000758 0xfffffcc5 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned758 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op758 wide).off (op758 wide).raw := by
  change Slice image 0x758 [0xE9, 0xC5, 0xFC, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

end JobChannel.HTTPS.Agent.ServiceElf.Ops
