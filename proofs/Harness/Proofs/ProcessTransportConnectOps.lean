import Harness.Proofs.ServiceElfSteps
import X86Proofs.Instructions.Add.Generated.Imm32.Triple
import X86Proofs.Instructions.Add.Generated.Imm8.Triple
import X86Proofs.Instructions.Add.Generated.RR.Triple
import X86Proofs.Instructions.And.Generated.Imm8.Triple
import X86Proofs.Instructions.Branch.Triple
import X86Proofs.Instructions.Bswap.Generated.R.Triple
import X86Proofs.Instructions.Call.Triple
import X86Proofs.Instructions.Cmp.Generated.Imm8.Triple
import X86Proofs.Instructions.Cmp.Generated.MImm8.Triple
import X86Proofs.Instructions.Cmp.Generated.RM.Triple
import X86Proofs.Instructions.Cmp.Generated.RR.Triple
import X86Proofs.Instructions.Imul.Generated.RRImm32.Triple
import X86Proofs.Instructions.Inc.Generated.M.Triple
import X86Proofs.Instructions.Lea.Triple
import X86Proofs.Instructions.Mov.Generated.MImm32C7.Triple
import X86Proofs.Instructions.Mov.Generated.MR.Triple
import X86Proofs.Instructions.Mov.Generated.RM.Triple
import X86Proofs.Instructions.Mov.Triple
import X86Proofs.Instructions.MovLoad.Triple
import X86Proofs.Instructions.MovStore.Triple
import X86Proofs.Instructions.Movzx.Generated.RM16.Triple
import X86Proofs.Instructions.Movzx.Generated.RR16.Triple
import X86Proofs.Instructions.Neg.Generated.R.Triple
import X86Proofs.Instructions.Or.Generated.AccImm32.Triple
import X86Proofs.Instructions.Pop.Triple
import X86Proofs.Instructions.Push.Triple
import X86Proofs.Instructions.Rol.Generated.R.Triple
import X86Proofs.Instructions.Setcc.Generated.R8.Triple
import X86Proofs.Instructions.Shr.Generated.R.Triple
import X86Proofs.Instructions.Sub.Generated.RR.Triple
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

noncomputable def op27d [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x27d [0x55]
    (push_r64_effect_step_data 0x10000027d 0x55 (by decide))
    (push_r64_effect_exact_data 0x10000027d 0x55 (by decide))

theorem pinned27d [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op27d wide).off (op27d wide).raw := by
  change Slice image 0x27d [0x55]
  exact sectionAt (by decide +kernel)

noncomputable def op27e (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x27e [0x48, 0x89, 0xE5]
    (mov_r64_r64_effect_step 0x10000027e 0x48 0xe5 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x10000027e 0x48 0xe5 (by decide) (by decide))

theorem pinned27e (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op27e wide).off (op27e wide).raw := by
  change Slice image 0x27e [0x48, 0x89, 0xE5]
  exact sectionAt (by decide +kernel)

noncomputable def op281 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x281 [0x48, 0x8B, 0x47, 0x10]
    (mov_r64_m64_effect_step_data 0x100000281 0x48 (by decide) 0 (.base 7 (.d8 0x10)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x100000281 0x48 (by decide) 0 (.base 7 (.d8 0x10)) (by decide) (by decide) (by decide))

theorem pinned281 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op281 wide).off (op281 wide).raw := by
  change Slice image 0x281 [0x48, 0x8B, 0x47, 0x10]
  exact sectionAt (by decide +kernel)

noncomputable def op285 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x285 [0x48, 0x89, 0x05, 0x04, 0xF0, 0x02, 0x00]
    (mov_m64_r64_effect_step_data 0x100000285 0x48 (by decide) 0 (.rip 0x2f004) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x100000285 0x48 (by decide) 0 (.rip 0x2f004) (by decide) (by decide) (by decide))

theorem pinned285 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op285 wide).off (op285 wide).raw := by
  change Slice image 0x285 [0x48, 0x89, 0x05, 0x04, 0xF0, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op28c [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x28c [0x48, 0x8B, 0x07]
    (mov_r64_m64_effect_step_data 0x10000028c 0x48 (by decide) 0 (.base 7 .none) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x10000028c 0x48 (by decide) 0 (.base 7 .none) (by decide) (by decide) (by decide))

theorem pinned28c [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op28c wide).off (op28c wide).raw := by
  change Slice image 0x28c [0x48, 0x8B, 0x07]
  exact sectionAt (by decide +kernel)

noncomputable def op28f [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x28f [0x48, 0x8B, 0x4F, 0x08]
    (mov_r64_m64_effect_step_data 0x10000028f 0x48 (by decide) 1 (.base 7 (.d8 0x8)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x10000028f 0x48 (by decide) 1 (.base 7 (.d8 0x8)) (by decide) (by decide) (by decide))

theorem pinned28f [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op28f wide).off (op28f wide).raw := by
  change Slice image 0x28f [0x48, 0x8B, 0x4F, 0x08]
  exact sectionAt (by decide +kernel)

noncomputable def op293 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x293 [0x48, 0x89, 0x0D, 0xEE, 0xEF, 0x02, 0x00]
    (mov_m64_r64_effect_step_data 0x100000293 0x48 (by decide) 1 (.rip 0x2efee) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x100000293 0x48 (by decide) 1 (.rip 0x2efee) (by decide) (by decide) (by decide))

theorem pinned293 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op293 wide).off (op293 wide).raw := by
  change Slice image 0x293 [0x48, 0x89, 0x0D, 0xEE, 0xEF, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op29a [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x29a [0x48, 0x89, 0x05, 0xDF, 0xEF, 0x02, 0x00]
    (mov_m64_r64_effect_step_data 0x10000029a 0x48 (by decide) 0 (.rip 0x2efdf) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x10000029a 0x48 (by decide) 0 (.rip 0x2efdf) (by decide) (by decide) (by decide))

theorem pinned29a [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op29a wide).off (op29a wide).raw := by
  change Slice image 0x29a [0x48, 0x89, 0x05, 0xDF, 0xEF, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2a1 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2a1 [0x5D]
    (pop_r64_effect_step_data 0x1000002a1 0x5d (by decide) (by decide))
    (pop_r64_effect_exact_data 0x1000002a1 0x5d (by decide))

theorem pinned2a1 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2a1 wide).off (op2a1 wide).raw := by
  change Slice image 0x2a1 [0x5D]
  exact sectionAt (by decide +kernel)

noncomputable def op2a2 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2a2 [0xC3]
    (ret_effect_step_data 0x1000002a2)
    (ret_effect_exact_data 0x1000002a2)

theorem pinned2a2 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2a2 wide).off (op2a2 wide).raw := by
  change Slice image 0x2a2 [0xC3]
  exact sectionAt (by decide +kernel)

noncomputable def op2a3 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2a3 [0x55]
    (push_r64_effect_step_data 0x1000002a3 0x55 (by decide))
    (push_r64_effect_exact_data 0x1000002a3 0x55 (by decide))

theorem pinned2a3 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2a3 wide).off (op2a3 wide).raw := by
  change Slice image 0x2a3 [0x55]
  exact sectionAt (by decide +kernel)

noncomputable def op2a4 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2a4 [0x48, 0x89, 0xE5]
    (mov_r64_r64_effect_step 0x1000002a4 0x48 0xe5 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000002a4 0x48 0xe5 (by decide) (by decide))

theorem pinned2a4 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2a4 wide).off (op2a4 wide).raw := by
  change Slice image 0x2a4 [0x48, 0x89, 0xE5]
  exact sectionAt (by decide +kernel)

noncomputable def op2a7 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2a7 [0x41, 0x57]
    (push_r64_rex_effect_step_data 0x1000002a7 0x41 0x57 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x1000002a7 0x41 0x57 (by decide) (by decide))

theorem pinned2a7 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2a7 wide).off (op2a7 wide).raw := by
  change Slice image 0x2a7 [0x41, 0x57]
  exact sectionAt (by decide +kernel)

noncomputable def op2a9 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2a9 [0x41, 0x56]
    (push_r64_rex_effect_step_data 0x1000002a9 0x41 0x56 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x1000002a9 0x41 0x56 (by decide) (by decide))

theorem pinned2a9 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2a9 wide).off (op2a9 wide).raw := by
  change Slice image 0x2a9 [0x41, 0x56]
  exact sectionAt (by decide +kernel)

noncomputable def op2ab [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2ab [0x53]
    (push_r64_effect_step_data 0x1000002ab 0x53 (by decide))
    (push_r64_effect_exact_data 0x1000002ab 0x53 (by decide))

theorem pinned2ab [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2ab wide).off (op2ab wide).raw := by
  change Slice image 0x2ab [0x53]
  exact sectionAt (by decide +kernel)

noncomputable def op2ac [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2ac [0x50]
    (push_r64_effect_step_data 0x1000002ac 0x50 (by decide))
    (push_r64_effect_exact_data 0x1000002ac 0x50 (by decide))

theorem pinned2ac [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2ac wide).off (op2ac wide).raw := by
  change Slice image 0x2ac [0x50]
  exact sectionAt (by decide +kernel)

noncomputable def op2ad (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2ad [0x48, 0x89, 0xFB]
    (mov_r64_r64_effect_step 0x1000002ad 0x48 0xfb (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000002ad 0x48 0xfb (by decide) (by decide))

theorem pinned2ad (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2ad wide).off (op2ad wide).raw := by
  change Slice image 0x2ad [0x48, 0x89, 0xFB]
  exact sectionAt (by decide +kernel)

noncomputable def op2b0 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2b0 [0x45, 0x31, 0xF6]
    (xor_r32_r32_rex_effect_step 0x1000002b0 0x45 0xf6 (by decide) (by decide))
    (xor_r32_r32_rex_effect_exact 0x1000002b0 0x45 0xf6 (by decide) (by decide))

theorem pinned2b0 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2b0 wide).off (op2b0 wide).raw := by
  change Slice image 0x2b0 [0x45, 0x31, 0xF6]
  exact sectionAt (by decide +kernel)

noncomputable def op2b3 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2b3 [0x48, 0x8D, 0x7D, 0xE2]
    (lea_r64_effect_step 0x1000002b3 0x48 (by decide) 7 (.base 5 (.d8 0xe2)) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000002b3 0x48 (by decide) 7 (.base 5 (.d8 0xe2)) (by decide) (by decide) (by decide))

theorem pinned2b3 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2b3 wide).off (op2b3 wide).raw := by
  change Slice image 0x2b3 [0x48, 0x8D, 0x7D, 0xE2]
  exact sectionAt (by decide +kernel)

noncomputable def op2b7 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2b7 [0xBE, 0x06, 0x00, 0x00, 0x00]
    (mov_r32_imm32_effect_step 0x1000002b7 0xbe (by decide) 0x6)
    (mov_r32_imm32_effect_exact 0x1000002b7 0xbe (by decide) 0x6)

theorem pinned2b7 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2b7 wide).off (op2b7 wide).raw := by
  change Slice image 0x2b7 [0xBE, 0x06, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2bc (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2bc [0xB8, 0x21, 0x00, 0x00, 0x00]
    (mov_r32_imm32_effect_step 0x1000002bc 0xb8 (by decide) 0x21)
    (mov_r32_imm32_effect_exact 0x1000002bc 0xb8 (by decide) 0x21)

theorem pinned2bc (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2bc wide).off (op2bc wide).raw := by
  change Slice image 0x2bc [0xB8, 0x21, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2c1 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2c1 [0x31, 0xD2]
    (xor_r32_r32_effect_step 0x1000002c1 0xd2 (by decide))
    (xor_r32_r32_effect_exact 0x1000002c1 0xd2 (by decide))

theorem pinned2c1 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2c1 wide).off (op2c1 wide).raw := by
  change Slice image 0x2c1 [0x31, 0xD2]
  exact sectionAt (by decide +kernel)

omit [Bindings] in
theorem pinned2c3 : Slice image 0x2c3 [0x0F, 0x05] :=
  sectionAt (by decide +kernel)

noncomputable def op2c5 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2c5 [0x48, 0x83, 0xF8, 0x06]
    (cmp_r64_imm8_effect_step 0x1000002c5 0x48 0xf8 0x6 (by decide) (by decide) (by decide))
    (cmp_r64_imm8_effect_exact 0x1000002c5 0x48 0xf8 0x6 (by decide) (by decide) (by decide))

theorem pinned2c5 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2c5 wide).off (op2c5 wide).raw := by
  change Slice image 0x2c5 [0x48, 0x83, 0xF8, 0x06]
  exact sectionAt (by decide +kernel)

noncomputable def op2c9 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2c9 [0x0F, 0x85, 0xE8, 0x00, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000002c9)
      (jcc_rel32_effect_step 0x1000002c9 5 0xe8) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000002c9)
      (jcc_rel32_effect_exact 0x1000002c9 5 0xe8) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned2c9 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2c9 wide).off (op2c9 wide).raw := by
  change Slice image 0x2c9 [0x0F, 0x85, 0xE8, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2cf [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2cf [0x0F, 0xB7, 0x45, 0xE2]
    (movzx_r32_m16_effect_step_data 0x1000002cf 0 (.base 5 (.d8 0xe2)) (by decide) (by decide) (by decide))
    (movzx_r32_m16_effect_exact_data 0x1000002cf 0 (.base 5 (.d8 0xe2)) (by decide) (by decide) (by decide))

theorem pinned2cf [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2cf wide).off (op2cf wide).raw := by
  change Slice image 0x2cf [0x0F, 0xB7, 0x45, 0xE2]
  exact sectionAt (by decide +kernel)

noncomputable def op2d3 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2d3 [0x66, 0xC1, 0xC0, 0x08]
    (rol_r16_imm8_effect_step 0x1000002d3 0xc0 0x8 (by decide) (by decide))
    (rol_r16_imm8_effect_exact 0x1000002d3 0xc0 0x8 (by decide) (by decide))

theorem pinned2d3 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2d3 wide).off (op2d3 wide).raw := by
  change Slice image 0x2d3 [0x66, 0xC1, 0xC0, 0x08]
  exact sectionAt (by decide +kernel)

noncomputable def op2d7 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2d7 [0x0F, 0xB7, 0xC8]
    (movzx_r32_r16_effect_step 0x1000002d7 0xc8 (by decide))
    (movzx_r32_r16_effect_exact 0x1000002d7 0xc8 (by decide))

theorem pinned2d7 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2d7 wide).off (op2d7 wide).raw := by
  change Slice image 0x2d7 [0x0F, 0xB7, 0xC8]
  exact sectionAt (by decide +kernel)

noncomputable def op2da (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2da [0xC1, 0xE9, 0x07]
    (shr_r32_imm8_effect_step 0x1000002da 0xe9 0x7 (by decide) (by decide))
    (shr_r32_imm8_effect_exact 0x1000002da 0xe9 0x7 (by decide) (by decide))

theorem pinned2da (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2da wide).off (op2da wide).raw := by
  change Slice image 0x2da [0xC1, 0xE9, 0x07]
  exact sectionAt (by decide +kernel)

noncomputable def op2dd (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2dd [0x69, 0xC9, 0x0D, 0x02, 0x00, 0x00]
    (imul_r32_r32_imm32_effect_step 0x1000002dd 0xc9 (by decide) 0x20d)
    (imul_r32_r32_imm32_effect_exact 0x1000002dd 0xc9 (by decide) 0x20d)

theorem pinned2dd (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2dd wide).off (op2dd wide).raw := by
  change Slice image 0x2dd [0x69, 0xC9, 0x0D, 0x02, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2e3 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2e3 [0xC1, 0xE9, 0x10]
    (shr_r32_imm8_effect_step 0x1000002e3 0xe9 0x10 (by decide) (by decide))
    (shr_r32_imm8_effect_exact 0x1000002e3 0xe9 0x10 (by decide) (by decide))

theorem pinned2e3 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2e3 wide).off (op2e3 wide).raw := by
  change Slice image 0x2e3 [0xC1, 0xE9, 0x10]
  exact sectionAt (by decide +kernel)

noncomputable def op2e6 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2e6 [0x69, 0xC9, 0x80, 0x3E, 0x00, 0x00]
    (imul_r32_r32_imm32_effect_step 0x1000002e6 0xc9 (by decide) 0x3e80)
    (imul_r32_r32_imm32_effect_exact 0x1000002e6 0xc9 (by decide) 0x3e80)

theorem pinned2e6 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2e6 wide).off (op2e6 wide).raw := by
  change Slice image 0x2e6 [0x69, 0xC9, 0x80, 0x3E, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2ec (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2ec [0x29, 0xC8]
    (sub_r32_r32_effect_step 0x1000002ec 0xc8 (by decide))
    (sub_r32_r32_effect_exact 0x1000002ec 0xc8 (by decide))

theorem pinned2ec (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2ec wide).off (op2ec wide).raw := by
  change Slice image 0x2ec [0x29, 0xC8]
  exact sectionAt (by decide +kernel)

noncomputable def op2ee (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2ee [0x0D, 0x00, 0xC0, 0x00, 0x00]
    (or_eax_imm32_effect_step 0x1000002ee 0xc000)
    (or_eax_imm32_effect_exact 0x1000002ee 0xc000)

theorem pinned2ee (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2ee wide).off (op2ee wide).raw := by
  change Slice image 0x2ee [0x0D, 0x00, 0xC0, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2f3 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2f3 [0x66, 0x89, 0x05, 0x9E, 0xEF, 0x02, 0x00]
    (mov_m16_r16_effect_step_data 0x1000002f3 0 (.rip 0x2ef9e) (by decide) (by decide) (by decide))
    (mov_m16_r16_effect_exact_data 0x1000002f3 0 (.rip 0x2ef9e) (by decide) (by decide) (by decide))

theorem pinned2f3 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2f3 wide).off (op2f3 wide).raw := by
  change Slice image 0x2f3 [0x66, 0x89, 0x05, 0x9E, 0xEF, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2fa [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2fa [0x8B, 0x45, 0xE4]
    (mov_r32_m32_low_effect_step_data 0x1000002fa 0 (.base 5 (.d8 0xe4)) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x1000002fa 0 (.base 5 (.d8 0xe4)) (by decide) (by decide) (by decide))

theorem pinned2fa [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2fa wide).off (op2fa wide).raw := by
  change Slice image 0x2fa [0x8B, 0x45, 0xE4]
  exact sectionAt (by decide +kernel)

noncomputable def op2fd (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2fd [0x0F, 0xC8]
    (bswap_r32_effect_step 0x1000002fd 0xc8 (by decide))
    (bswap_r32_effect_exact 0x1000002fd 0xc8 (by decide))

theorem pinned2fd (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2fd wide).off (op2fd wide).raw := by
  change Slice image 0x2fd [0x0F, 0xC8]
  exact sectionAt (by decide +kernel)

noncomputable def op2ff [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2ff [0x89, 0x05, 0x97, 0xEF, 0x02, 0x00]
    (mov_m32_r32_low_effect_step_data 0x1000002ff 0 (.rip 0x2ef97) (by decide) (by decide) (by decide))
    (mov_m32_r32_low_effect_exact_data 0x1000002ff 0 (.rip 0x2ef97) (by decide) (by decide) (by decide))

theorem pinned2ff [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2ff wide).off (op2ff wide).raw := by
  change Slice image 0x2ff [0x89, 0x05, 0x97, 0xEF, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op305 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x305 [0x4C, 0x89, 0x35, 0x94, 0xEF, 0x02, 0x00]
    (mov_m64_r64_effect_step_data 0x100000305 0x4c (by decide) 6 (.rip 0x2ef94) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x100000305 0x4c (by decide) 6 (.rip 0x2ef94) (by decide) (by decide) (by decide))

theorem pinned305 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op305 wide).off (op305 wide).raw := by
  change Slice image 0x305 [0x4C, 0x89, 0x35, 0x94, 0xEF, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op30c [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x30c [0x4C, 0x89, 0x35, 0x95, 0xEF, 0x02, 0x00]
    (mov_m64_r64_effect_step_data 0x10000030c 0x4c (by decide) 6 (.rip 0x2ef95) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x10000030c 0x4c (by decide) 6 (.rip 0x2ef95) (by decide) (by decide) (by decide))

theorem pinned30c [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op30c wide).off (op30c wide).raw := by
  change Slice image 0x30c [0x4C, 0x89, 0x35, 0x95, 0xEF, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op313 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x313 [0x4C, 0x89, 0x35, 0x96, 0xEF, 0x02, 0x00]
    (mov_m64_r64_effect_step_data 0x100000313 0x4c (by decide) 6 (.rip 0x2ef96) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x100000313 0x4c (by decide) 6 (.rip 0x2ef96) (by decide) (by decide) (by decide))

theorem pinned313 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op313 wide).off (op313 wide).raw := by
  change Slice image 0x313 [0x4C, 0x89, 0x35, 0x96, 0xEF, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op31a [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x31a [0x66, 0xC7, 0x05, 0xE5, 0xDC, 0x02, 0x00, 0x18, 0x02]
    (mov_m16_imm16_effect_step_data 0x10000031a (.rip 0x2dce5) (by decide) (by decide) (by decide) 0x218)
    (mov_m16_imm16_effect_exact_data 0x10000031a (.rip 0x2dce5) (by decide) (by decide) (by decide) 0x218)

theorem pinned31a [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op31a wide).off (op31a wide).raw := by
  change Slice image 0x31a [0x66, 0xC7, 0x05, 0xE5, 0xDC, 0x02, 0x00, 0x18, 0x02]
  exact sectionAt (by decide +kernel)

noncomputable def op323 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x323 [0x44, 0x89, 0x35, 0x8E, 0xEF, 0x02, 0x00]
    (mov_m32_r32_effect_step_data 0x100000323 0x44 (by decide) 6 (.rip 0x2ef8e) (by decide) (by decide) (by decide))
    (mov_m32_r32_effect_exact_data 0x100000323 0x44 (by decide) 6 (.rip 0x2ef8e) (by decide) (by decide) (by decide))

theorem pinned323 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op323 wide).off (op323 wide).raw := by
  change Slice image 0x323 [0x44, 0x89, 0x35, 0x8E, 0xEF, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op32a [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x32a [0x89, 0x05, 0x8C, 0xEF, 0x02, 0x00]
    (mov_m32_r32_low_effect_step_data 0x10000032a 0 (.rip 0x2ef8c) (by decide) (by decide) (by decide))
    (mov_m32_r32_low_effect_exact_data 0x10000032a 0 (.rip 0x2ef8c) (by decide) (by decide) (by decide))

theorem pinned32a [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op32a wide).off (op32a wide).raw := by
  change Slice image 0x32a [0x89, 0x05, 0x8C, 0xEF, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op330 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x330 [0x89, 0x05, 0x8A, 0xEF, 0x02, 0x00]
    (mov_m32_r32_low_effect_step_data 0x100000330 0 (.rip 0x2ef8a) (by decide) (by decide) (by decide))
    (mov_m32_r32_low_effect_exact_data 0x100000330 0 (.rip 0x2ef8a) (by decide) (by decide) (by decide))

theorem pinned330 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op330 wide).off (op330 wide).raw := by
  change Slice image 0x330 [0x89, 0x05, 0x8A, 0xEF, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op336 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x336 [0xC7, 0x05, 0x84, 0xEF, 0x02, 0x00, 0x01, 0x00, 0x00, 0x00]
    (mov_m32_imm32_effect_step_data 0x100000336 (.rip 0x2ef84) (by decide) (by decide) (by decide) 0x1)
    (mov_m32_imm32_effect_exact_data 0x100000336 (.rip 0x2ef84) (by decide) (by decide) (by decide) 0x1)

theorem pinned336 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op336 wide).off (op336 wide).raw := by
  change Slice image 0x336 [0xC7, 0x05, 0x84, 0xEF, 0x02, 0x00, 0x01, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op340 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x340 [0x44, 0x89, 0x35, 0x81, 0xEF, 0x02, 0x00]
    (mov_m32_r32_effect_step_data 0x100000340 0x44 (by decide) 6 (.rip 0x2ef81) (by decide) (by decide) (by decide))
    (mov_m32_r32_effect_exact_data 0x100000340 0x44 (by decide) 6 (.rip 0x2ef81) (by decide) (by decide) (by decide))

theorem pinned340 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op340 wide).off (op340 wide).raw := by
  change Slice image 0x340 [0x44, 0x89, 0x35, 0x81, 0xEF, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op347 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x347 [0x48, 0xC7, 0x05, 0x7E, 0xEF, 0x02, 0x00, 0x00, 0xC2, 0xEB, 0x0B]
    (mov_m64_imm32_effect_step_data 0x100000347 0x48 (by decide) (.rip 0x2ef7e) (by decide) (by decide) (by decide) 0xbebc200)
    (mov_m64_imm32_effect_exact_data 0x100000347 0x48 (by decide) (.rip 0x2ef7e) (by decide) (by decide) (by decide) 0xbebc200)

theorem pinned347 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op347 wide).off (op347 wide).raw := by
  change Slice image 0x347 [0x48, 0xC7, 0x05, 0x7E, 0xEF, 0x02, 0x00, 0x00, 0xC2, 0xEB, 0x0B]
  exact sectionAt (by decide +kernel)

noncomputable def op352 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x352 [0xE8, 0x0D, 0xFE, 0xFF, 0xFF]
    (call_rel32_effect_step_data 0x100000352 0xfffffe0d (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x100000352 0xfffffe0d (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned352 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op352 wide).off (op352 wide).raw := by
  change Slice image 0x352 [0xE8, 0x0D, 0xFE, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op357 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x357 [0x4C, 0x69, 0xFB, 0x40, 0x42, 0x0F, 0x00]
    (imul_r64_r64_imm32_effect_step 0x100000357 0x4c (by decide) 0xfb (by decide) 0xf4240)
    (imul_r64_r64_imm32_effect_exact 0x100000357 0x4c (by decide) 0xfb (by decide) 0xf4240)

theorem pinned357 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op357 wide).off (op357 wide).raw := by
  change Slice image 0x357 [0x4C, 0x69, 0xFB, 0x40, 0x42, 0x0F, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op35e (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x35e [0x49, 0x01, 0xC7]
    (add_r64_r64_effect_step 0x10000035e 0x49 0xc7 (by decide) (by decide))
    (add_r64_r64_effect_exact 0x10000035e 0x49 0xc7 (by decide) (by decide))

theorem pinned35e (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op35e wide).off (op35e wide).raw := by
  change Slice image 0x35e [0x49, 0x01, 0xC7]
  exact sectionAt (by decide +kernel)

noncomputable def op361 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x361 [0x8B, 0x0D, 0x5D, 0xEF, 0x02, 0x00]
    (mov_r32_m32_low_effect_step_data 0x100000361 1 (.rip 0x2ef5d) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x100000361 1 (.rip 0x2ef5d) (by decide) (by decide) (by decide))

theorem pinned361 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op361 wide).off (op361 wide).raw := by
  change Slice image 0x361 [0x8B, 0x0D, 0x5D, 0xEF, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op367 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x367 [0x83, 0xF9, 0x01]
    (cmp_r32_imm8_effect_step 0x100000367 0xf9 0x1 (by decide) (by decide))
    (cmp_r32_imm8_effect_exact 0x100000367 0xf9 0x1 (by decide) (by decide))

theorem pinned367 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op367 wide).off (op367 wide).raw := by
  change Slice image 0x367 [0x83, 0xF9, 0x01]
  exact sectionAt (by decide +kernel)

noncomputable def op36a [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x36a [0x75, 0x54]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000036a)
      (jcc_rel8_effect_step 0x10000036a 5 0x54) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000036a)
      (jcc_rel8_effect_exact 0x10000036a 5 0x54) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned36a [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op36a wide).off (op36a wide).raw := by
  change Slice image 0x36a [0x75, 0x54]
  exact sectionAt (by decide +kernel)

noncomputable def op36c [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x36c [0xE8, 0xF3, 0xFD, 0xFF, 0xFF]
    (call_rel32_effect_step_data 0x10000036c 0xfffffdf3 (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x10000036c 0xfffffdf3 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned36c [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op36c wide).off (op36c wide).raw := by
  change Slice image 0x36c [0xE8, 0xF3, 0xFD, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op371 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x371 [0x4C, 0x39, 0xF8]
    (cmp_r64_r64_effect_step 0x100000371 0x4c 0xf8 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x100000371 0x4c 0xf8 (by decide) (by decide))

theorem pinned371 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op371 wide).off (op371 wide).raw := by
  change Slice image 0x371 [0x4C, 0x39, 0xF8]
  exact sectionAt (by decide +kernel)

noncomputable def op374 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x374 [0x73, 0x56]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000374)
      (jcc_rel8_effect_step 0x100000374 3 0x56) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000374)
      (jcc_rel8_effect_exact 0x100000374 3 0x56) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned374 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op374 wide).off (op374 wide).raw := by
  change Slice image 0x374 [0x73, 0x56]
  exact sectionAt (by decide +kernel)

noncomputable def op376 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x376 [0x48, 0x89, 0xC3]
    (mov_r64_r64_effect_step 0x100000376 0x48 0xc3 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100000376 0x48 0xc3 (by decide) (by decide))

theorem pinned376 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op376 wide).off (op376 wide).raw := by
  change Slice image 0x376 [0x48, 0x89, 0xC3]
  exact sectionAt (by decide +kernel)

noncomputable def op379 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x379 [0x4C, 0x39, 0xF0]
    (cmp_r64_r64_effect_step 0x100000379 0x4c 0xf0 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x100000379 0x4c 0xf0 (by decide) (by decide))

theorem pinned379 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op379 wide).off (op379 wide).raw := by
  change Slice image 0x379 [0x4C, 0x39, 0xF0]
  exact sectionAt (by decide +kernel)

noncomputable def op37c [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x37c [0x72, 0x2E]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000037c)
      (jcc_rel8_effect_step 0x10000037c 2 0x2e) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000037c)
      (jcc_rel8_effect_exact 0x10000037c 2 0x2e) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned37c [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op37c wide).off (op37c wide).raw := by
  change Slice image 0x37c [0x72, 0x2E]
  exact sectionAt (by decide +kernel)

noncomputable def op37e [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x37e [0x8B, 0x3D, 0x18, 0xEF, 0x02, 0x00]
    (mov_r32_m32_low_effect_step_data 0x10000037e 7 (.rip 0x2ef18) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x10000037e 7 (.rip 0x2ef18) (by decide) (by decide) (by decide))

theorem pinned37e [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op37e wide).off (op37e wide).raw := by
  change Slice image 0x37e [0x8B, 0x3D, 0x18, 0xEF, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op384 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x384 [0xBE, 0x02, 0x00, 0x00, 0x00]
    (mov_r32_imm32_effect_step 0x100000384 0xbe (by decide) 0x2)
    (mov_r32_imm32_effect_exact 0x100000384 0xbe (by decide) 0x2)

theorem pinned384 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op384 wide).off (op384 wide).raw := by
  change Slice image 0x384 [0xBE, 0x02, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op389 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x389 [0x31, 0xD2]
    (xor_r32_r32_effect_step 0x100000389 0xd2 (by decide))
    (xor_r32_r32_effect_exact 0x100000389 0xd2 (by decide))

theorem pinned389 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op389 wide).off (op389 wide).raw := by
  change Slice image 0x389 [0x31, 0xD2]
  exact sectionAt (by decide +kernel)

noncomputable def op38b (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x38b [0x31, 0xC9]
    (xor_r32_r32_effect_step 0x10000038b 0xc9 (by decide))
    (xor_r32_r32_effect_exact 0x10000038b 0xc9 (by decide))

theorem pinned38b (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op38b wide).off (op38b wide).raw := by
  change Slice image 0x38b [0x31, 0xC9]
  exact sectionAt (by decide +kernel)

noncomputable def op38d [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x38d [0xE8, 0x62, 0x00, 0x00, 0x00]
    (call_rel32_effect_step_data 0x10000038d 0x62 (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x10000038d 0x62 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned38d [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op38d wide).off (op38d wide).raw := by
  change Slice image 0x38d [0xE8, 0x62, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op392 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x392 [0x85, 0xC0]
    (test_r32_r32_effect_step 0x100000392 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x100000392 0xc0 (by decide))

theorem pinned392 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op392 wide).off (op392 wide).raw := by
  change Slice image 0x392 [0x85, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op394 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x394 [0x78, 0x4E]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000394)
      (jcc_rel8_effect_step 0x100000394 8 0x4e) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000394)
      (jcc_rel8_effect_exact 0x100000394 8 0x4e) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned394 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op394 wide).off (op394 wide).raw := by
  change Slice image 0x394 [0x78, 0x4E]
  exact sectionAt (by decide +kernel)

noncomputable def op396 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x396 [0x4D, 0x85, 0xF6]
    (test_r64_r64_effect_step 0x100000396 0x4d 0xf6 (by decide) (by decide))
    (test_r64_r64_effect_exact 0x100000396 0x4d 0xf6 (by decide) (by decide))

theorem pinned396 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op396 wide).off (op396 wide).raw := by
  change Slice image 0x396 [0x4D, 0x85, 0xF6]
  exact sectionAt (by decide +kernel)

noncomputable def op399 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x399 [0x74, 0x07]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000399)
      (jcc_rel8_effect_step 0x100000399 4 0x7) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000399)
      (jcc_rel8_effect_exact 0x100000399 4 0x7) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned399 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op399 wide).off (op399 wide).raw := by
  change Slice image 0x399 [0x74, 0x07]
  exact sectionAt (by decide +kernel)

noncomputable def op39b [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x39b [0x48, 0xFF, 0x05, 0x4E, 0xEF, 0x02, 0x00]
    (inc_m64_effect_step_data 0x10000039b 0x48 (by decide) (.rip 0x2ef4e) (by decide) (by decide) (by decide))
    (inc_m64_effect_exact_data 0x10000039b 0x48 (by decide) (.rip 0x2ef4e) (by decide) (by decide) (by decide))

theorem pinned39b [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op39b wide).off (op39b wide).raw := by
  change Slice image 0x39b [0x48, 0xFF, 0x05, 0x4E, 0xEF, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op3a2 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x3a2 [0x48, 0x81, 0xC3, 0x00, 0xCA, 0x9A, 0x3B]
    (add_r64_imm32_effect_step 0x1000003a2 0x48 0xc3 0x3b9aca00 (by decide) (by decide) (by decide))
    (add_r64_imm32_effect_exact 0x1000003a2 0x48 0xc3 0x3b9aca00 (by decide) (by decide) (by decide))

theorem pinned3a2 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op3a2 wide).off (op3a2 wide).raw := by
  change Slice image 0x3a2 [0x48, 0x81, 0xC3, 0x00, 0xCA, 0x9A, 0x3B]
  exact sectionAt (by decide +kernel)

noncomputable def op3a9 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x3a9 [0x49, 0x89, 0xDE]
    (mov_r64_r64_effect_step 0x1000003a9 0x49 0xde (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000003a9 0x49 0xde (by decide) (by decide))

theorem pinned3a9 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op3a9 wide).off (op3a9 wide).raw := by
  change Slice image 0x3a9 [0x49, 0x89, 0xDE]
  exact sectionAt (by decide +kernel)

noncomputable def op3ac [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x3ac [0xE8, 0xAC, 0x03, 0x00, 0x00]
    (call_rel32_effect_step_data 0x1000003ac 0x3ac (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x1000003ac 0x3ac (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned3ac [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op3ac wide).off (op3ac wide).raw := by
  change Slice image 0x3ac [0xE8, 0xAC, 0x03, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op3b1 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x3b1 [0x85, 0xC0]
    (test_r32_r32_effect_step 0x1000003b1 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x1000003b1 0xc0 (by decide))

theorem pinned3b1 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op3b1 wide).off (op3b1 wide).raw := by
  change Slice image 0x3b1 [0x85, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op3b3 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x3b3 [0x79, 0xAC]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000003b3)
      (jcc_rel8_effect_step 0x1000003b3 9 0xac) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000003b3)
      (jcc_rel8_effect_exact 0x1000003b3 9 0xac) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned3b3 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op3b3 wide).off (op3b3 wide).raw := by
  change Slice image 0x3b3 [0x79, 0xAC]
  exact sectionAt (by decide +kernel)

noncomputable def op3b5 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x3b5 [0xEB, 0x2D]
    (jmp_rel8_effect_step_data 0x1000003b5 0x2d (Nat.lt_of_lt_of_le (by decide) wide))
    (jmp_rel8_effect_exact_data 0x1000003b5 0x2d (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned3b5 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op3b5 wide).off (op3b5 wide).raw := by
  change Slice image 0x3b5 [0xEB, 0x2D]
  exact sectionAt (by decide +kernel)

noncomputable def op3b7 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x3b7 [0x48, 0x8D, 0x05, 0x1E, 0x6E, 0x02, 0x00]
    (lea_r64_effect_step 0x1000003b7 0x48 (by decide) 0 (.rip 0x26e1e) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000003b7 0x48 (by decide) 0 (.rip 0x26e1e) (by decide) (by decide) (by decide))

theorem pinned3b7 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op3b7 wide).off (op3b7 wide).raw := by
  change Slice image 0x3b7 [0x48, 0x8D, 0x05, 0x1E, 0x6E, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op3be [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x3be [0xEB, 0x13]
    (jmp_rel8_effect_step_data 0x1000003be 0x13 (Nat.lt_of_lt_of_le (by decide) wide))
    (jmp_rel8_effect_exact_data 0x1000003be 0x13 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned3be [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op3be wide).off (op3be wide).raw := by
  change Slice image 0x3be [0xEB, 0x13]
  exact sectionAt (by decide +kernel)

noncomputable def op3c0 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x3c0 [0x31, 0xC0]
    (xor_r32_r32_effect_step 0x1000003c0 0xc0 (by decide))
    (xor_r32_r32_effect_exact 0x1000003c0 0xc0 (by decide))

theorem pinned3c0 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op3c0 wide).off (op3c0 wide).raw := by
  change Slice image 0x3c0 [0x31, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op3c2 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x3c2 [0x83, 0xF9, 0x02]
    (cmp_r32_imm8_effect_step 0x1000003c2 0xf9 0x2 (by decide) (by decide))
    (cmp_r32_imm8_effect_exact 0x1000003c2 0xf9 0x2 (by decide) (by decide))

theorem pinned3c2 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op3c2 wide).off (op3c2 wide).raw := by
  change Slice image 0x3c2 [0x83, 0xF9, 0x02]
  exact sectionAt (by decide +kernel)

noncomputable def op3c5 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x3c5 [0x0F, 0x95, 0xC0]
    (StepEffect.atFlags fun c => (setcc_r8_effect_step 0x1000003c5 5 0xc0 (by decide) (by decide) c))
    (StepExact.atFlags fun c => (setcc_r8_effect_exact 0x1000003c5 5 0xc0 (by decide) (by decide) c))

theorem pinned3c5 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op3c5 wide).off (op3c5 wide).raw := by
  change Slice image 0x3c5 [0x0F, 0x95, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op3c8 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x3c8 [0xF7, 0xD8]
    (neg_r32_effect_step 0x1000003c8 0xd8 (by decide) (by decide))
    (neg_r32_effect_exact 0x1000003c8 0xd8 (by decide) (by decide))

theorem pinned3c8 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op3c8 wide).off (op3c8 wide).raw := by
  change Slice image 0x3c8 [0xF7, 0xD8]
  exact sectionAt (by decide +kernel)

noncomputable def op3ca [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x3ca [0xEB, 0x1D]
    (jmp_rel8_effect_step_data 0x1000003ca 0x1d (Nat.lt_of_lt_of_le (by decide) wide))
    (jmp_rel8_effect_exact_data 0x1000003ca 0x1d (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned3ca [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op3ca wide).off (op3ca wide).raw := by
  change Slice image 0x3ca [0xEB, 0x1D]
  exact sectionAt (by decide +kernel)

noncomputable def op3cc (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x3cc [0x48, 0x8D, 0x05, 0x49, 0x72, 0x02, 0x00]
    (lea_r64_effect_step 0x1000003cc 0x48 (by decide) 0 (.rip 0x27249) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000003cc 0x48 (by decide) 0 (.rip 0x27249) (by decide) (by decide) (by decide))

theorem pinned3cc (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op3cc wide).off (op3cc wide).raw := by
  change Slice image 0x3cc [0x48, 0x8D, 0x05, 0x49, 0x72, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op3d3 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x3d3 [0x48, 0x89, 0x05, 0x26, 0xDC, 0x02, 0x00]
    (mov_m64_r64_effect_step_data 0x1000003d3 0x48 (by decide) 0 (.rip 0x2dc26) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x1000003d3 0x48 (by decide) 0 (.rip 0x2dc26) (by decide) (by decide) (by decide))

theorem pinned3d3 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op3d3 wide).off (op3d3 wide).raw := by
  change Slice image 0x3d3 [0x48, 0x89, 0x05, 0x26, 0xDC, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op3da [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x3da [0xC7, 0x05, 0xE0, 0xEE, 0x02, 0x00, 0x04, 0x00, 0x00, 0x00]
    (mov_m32_imm32_effect_step_data 0x1000003da (.rip 0x2eee0) (by decide) (by decide) (by decide) 0x4)
    (mov_m32_imm32_effect_exact_data 0x1000003da (.rip 0x2eee0) (by decide) (by decide) (by decide) 0x4)

theorem pinned3da [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op3da wide).off (op3da wide).raw := by
  change Slice image 0x3da [0xC7, 0x05, 0xE0, 0xEE, 0x02, 0x00, 0x04, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op3e4 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x3e4 [0xB8, 0xFF, 0xFF, 0xFF, 0xFF]
    (mov_r32_imm32_effect_step 0x1000003e4 0xb8 (by decide) 0xffffffff)
    (mov_r32_imm32_effect_exact 0x1000003e4 0xb8 (by decide) 0xffffffff)

theorem pinned3e4 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op3e4 wide).off (op3e4 wide).raw := by
  change Slice image 0x3e4 [0xB8, 0xFF, 0xFF, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op3e9 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x3e9 [0x48, 0x83, 0xC4, 0x08]
    (add_r64_imm8_effect_step 0x1000003e9 0x48 0xc4 0x8 (by decide) (by decide) (by decide))
    (add_r64_imm8_effect_exact 0x1000003e9 0x48 0xc4 0x8 (by decide) (by decide) (by decide))

theorem pinned3e9 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op3e9 wide).off (op3e9 wide).raw := by
  change Slice image 0x3e9 [0x48, 0x83, 0xC4, 0x08]
  exact sectionAt (by decide +kernel)

noncomputable def op3ed [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x3ed [0x5B]
    (pop_r64_effect_step_data 0x1000003ed 0x5b (by decide) (by decide))
    (pop_r64_effect_exact_data 0x1000003ed 0x5b (by decide))

theorem pinned3ed [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op3ed wide).off (op3ed wide).raw := by
  change Slice image 0x3ed [0x5B]
  exact sectionAt (by decide +kernel)

noncomputable def op3ee [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x3ee [0x41, 0x5E]
    (pop_r64_rex_effect_step_data 0x1000003ee 0x41 0x5e (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x1000003ee 0x41 0x5e (by decide) (by decide))

theorem pinned3ee [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op3ee wide).off (op3ee wide).raw := by
  change Slice image 0x3ee [0x41, 0x5E]
  exact sectionAt (by decide +kernel)

noncomputable def op3f0 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x3f0 [0x41, 0x5F]
    (pop_r64_rex_effect_step_data 0x1000003f0 0x41 0x5f (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x1000003f0 0x41 0x5f (by decide) (by decide))

theorem pinned3f0 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op3f0 wide).off (op3f0 wide).raw := by
  change Slice image 0x3f0 [0x41, 0x5F]
  exact sectionAt (by decide +kernel)

noncomputable def op3f2 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x3f2 [0x5D]
    (pop_r64_effect_step_data 0x1000003f2 0x5d (by decide) (by decide))
    (pop_r64_effect_exact_data 0x1000003f2 0x5d (by decide))

theorem pinned3f2 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op3f2 wide).off (op3f2 wide).raw := by
  change Slice image 0x3f2 [0x5D]
  exact sectionAt (by decide +kernel)

noncomputable def op3f3 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x3f3 [0xC3]
    (ret_effect_step_data 0x1000003f3)
    (ret_effect_exact_data 0x1000003f3)

theorem pinned3f3 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op3f3 wide).off (op3f3 wide).raw := by
  change Slice image 0x3f3 [0xC3]
  exact sectionAt (by decide +kernel)

noncomputable def opba6 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xba6 [0x8B, 0x05, 0x18, 0xE7, 0x02, 0x00]
    (mov_r32_m32_low_effect_step_data 0x100000ba6 0 (.rip 0x2e718) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x100000ba6 0 (.rip 0x2e718) (by decide) (by decide) (by decide))

theorem pinnedba6 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opba6 wide).off (opba6 wide).raw := by
  change Slice image 0xba6 [0x8B, 0x05, 0x18, 0xE7, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def opbac (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xbac [0x83, 0xE0, 0xFE]
    (and_r32_imm8_effect_step 0x100000bac 0xe0 0xfe (by decide) (by decide))
    (and_r32_imm8_effect_exact 0x100000bac 0xe0 0xfe (by decide) (by decide))

theorem pinnedbac (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opbac wide).off (opbac wide).raw := by
  change Slice image 0xbac [0x83, 0xE0, 0xFE]
  exact sectionAt (by decide +kernel)

noncomputable def opbaf (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xbaf [0x83, 0xF8, 0x02]
    (cmp_r32_imm8_effect_step 0x100000baf 0xf8 0x2 (by decide) (by decide))
    (cmp_r32_imm8_effect_exact 0x100000baf 0xf8 0x2 (by decide) (by decide))

theorem pinnedbaf (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opbaf wide).off (opbaf wide).raw := by
  change Slice image 0xbaf [0x83, 0xF8, 0x02]
  exact sectionAt (by decide +kernel)

noncomputable def opbb2 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xbb2 [0x75, 0x63]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000bb2)
      (jcc_rel8_effect_step 0x100000bb2 5 0x63) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000bb2)
      (jcc_rel8_effect_exact 0x100000bb2 5 0x63) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinnedbb2 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opbb2 wide).off (opbb2 wide).raw := by
  change Slice image 0xbb2 [0x75, 0x63]
  exact sectionAt (by decide +kernel)

noncomputable def opbb4 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xbb4 [0x55]
    (push_r64_effect_step_data 0x100000bb4 0x55 (by decide))
    (push_r64_effect_exact_data 0x100000bb4 0x55 (by decide))

theorem pinnedbb4 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opbb4 wide).off (opbb4 wide).raw := by
  change Slice image 0xbb4 [0x55]
  exact sectionAt (by decide +kernel)

noncomputable def opbb5 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xbb5 [0x48, 0x89, 0xE5]
    (mov_r64_r64_effect_step 0x100000bb5 0x48 0xe5 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100000bb5 0x48 0xe5 (by decide) (by decide))

theorem pinnedbb5 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opbb5 wide).off (opbb5 wide).raw := by
  change Slice image 0xbb5 [0x48, 0x89, 0xE5]
  exact sectionAt (by decide +kernel)

noncomputable def opbb8 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xbb8 [0x53]
    (push_r64_effect_step_data 0x100000bb8 0x53 (by decide))
    (push_r64_effect_exact_data 0x100000bb8 0x53 (by decide))

theorem pinnedbb8 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opbb8 wide).off (opbb8 wide).raw := by
  change Slice image 0xbb8 [0x53]
  exact sectionAt (by decide +kernel)

noncomputable def opbb9 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xbb9 [0x50]
    (push_r64_effect_step_data 0x100000bb9 0x50 (by decide))
    (push_r64_effect_exact_data 0x100000bb9 0x50 (by decide))

theorem pinnedbb9 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opbb9 wide).off (opbb9 wide).raw := by
  change Slice image 0xbb9 [0x50]
  exact sectionAt (by decide +kernel)

noncomputable def opbba [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xbba [0xE8, 0xA5, 0xF5, 0xFF, 0xFF]
    (call_rel32_effect_step_data 0x100000bba 0xfffff5a5 (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x100000bba 0xfffff5a5 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinnedbba [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opbba wide).off (opbba wide).raw := by
  change Slice image 0xbba [0xE8, 0xA5, 0xF5, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def opbbf (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xbbf [0x48, 0x89, 0xC3]
    (mov_r64_r64_effect_step 0x100000bbf 0x48 0xc3 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100000bbf 0x48 0xc3 (by decide) (by decide))

theorem pinnedbbf (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opbbf wide).off (opbbf wide).raw := by
  change Slice image 0xbbf [0x48, 0x89, 0xC3]
  exact sectionAt (by decide +kernel)

noncomputable def opbc2 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xbc2 [0x48, 0x81, 0xC3, 0x00, 0x94, 0x35, 0x77]
    (add_r64_imm32_effect_step 0x100000bc2 0x48 0xc3 0x77359400 (by decide) (by decide) (by decide))
    (add_r64_imm32_effect_exact 0x100000bc2 0x48 0xc3 0x77359400 (by decide) (by decide) (by decide))

theorem pinnedbc2 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opbc2 wide).off (opbc2 wide).raw := by
  change Slice image 0xbc2 [0x48, 0x81, 0xC3, 0x00, 0x94, 0x35, 0x77]
  exact sectionAt (by decide +kernel)

noncomputable def opbc9 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xbc9 [0x8B, 0x05, 0xF1, 0xE6, 0x02, 0x00]
    (mov_r32_m32_low_effect_step_data 0x100000bc9 0 (.rip 0x2e6f1) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x100000bc9 0 (.rip 0x2e6f1) (by decide) (by decide) (by decide))

theorem pinnedbc9 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opbc9 wide).off (opbc9 wide).raw := by
  change Slice image 0xbc9 [0x8B, 0x05, 0xF1, 0xE6, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def opbcf [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xbcf [0x3B, 0x05, 0xE7, 0xE6, 0x02, 0x00]
    (cmp_r32_m32_effect_step_data 0x100000bcf 0 (.rip 0x2e6e7) (by decide) (by decide) (by decide))
    (cmp_r32_m32_effect_exact_data 0x100000bcf 0 (.rip 0x2e6e7) (by decide) (by decide) (by decide))

theorem pinnedbcf [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opbcf wide).off (opbcf wide).raw := by
  change Slice image 0xbcf [0x3B, 0x05, 0xE7, 0xE6, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def opbd5 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xbd5 [0x74, 0x13]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000bd5)
      (jcc_rel8_effect_step 0x100000bd5 4 0x13) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000bd5)
      (jcc_rel8_effect_exact 0x100000bd5 4 0x13) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinnedbd5 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opbd5 wide).off (opbd5 wide).raw := by
  change Slice image 0xbd5 [0x74, 0x13]
  exact sectionAt (by decide +kernel)

noncomputable def opbd7 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xbd7 [0xE8, 0x88, 0xF5, 0xFF, 0xFF]
    (call_rel32_effect_step_data 0x100000bd7 0xfffff588 (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x100000bd7 0xfffff588 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinnedbd7 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opbd7 wide).off (opbd7 wide).raw := by
  change Slice image 0xbd7 [0xE8, 0x88, 0xF5, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def opbdc (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xbdc [0x48, 0x39, 0xD8]
    (cmp_r64_r64_effect_step 0x100000bdc 0x48 0xd8 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x100000bdc 0x48 0xd8 (by decide) (by decide))

theorem pinnedbdc (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opbdc wide).off (opbdc wide).raw := by
  change Slice image 0xbdc [0x48, 0x39, 0xD8]
  exact sectionAt (by decide +kernel)

noncomputable def opbdf [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xbdf [0x73, 0x09]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000bdf)
      (jcc_rel8_effect_step 0x100000bdf 3 0x9) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000bdf)
      (jcc_rel8_effect_exact 0x100000bdf 3 0x9) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinnedbdf [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opbdf wide).off (opbdf wide).raw := by
  change Slice image 0xbdf [0x73, 0x09]
  exact sectionAt (by decide +kernel)

noncomputable def opbe1 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xbe1 [0xE8, 0x77, 0xFB, 0xFF, 0xFF]
    (call_rel32_effect_step_data 0x100000be1 0xfffffb77 (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x100000be1 0xfffffb77 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinnedbe1 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opbe1 wide).off (opbe1 wide).raw := by
  change Slice image 0xbe1 [0xE8, 0x77, 0xFB, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def opbe6 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xbe6 [0x85, 0xC0]
    (test_r32_r32_effect_step 0x100000be6 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x100000be6 0xc0 (by decide))

theorem pinnedbe6 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opbe6 wide).off (opbe6 wide).raw := by
  change Slice image 0xbe6 [0x85, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def opbe8 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xbe8 [0x74, 0xDF]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000be8)
      (jcc_rel8_effect_step 0x100000be8 4 0xdf) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000be8)
      (jcc_rel8_effect_exact 0x100000be8 4 0xdf) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinnedbe8 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opbe8 wide).off (opbe8 wide).raw := by
  change Slice image 0xbe8 [0x74, 0xDF]
  exact sectionAt (by decide +kernel)

noncomputable def opbea [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xbea [0x83, 0x3D, 0xD3, 0xE6, 0x02, 0x00, 0x04]
    (cmp_m32_imm8_effect_step_data 0x100000bea (.rip 0x2e6d3) (by decide) (by decide) (by decide) 0x4)
    (cmp_m32_imm8_effect_exact_data 0x100000bea (.rip 0x2e6d3) (by decide) (by decide) (by decide) 0x4)

theorem pinnedbea [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opbea wide).off (opbea wide).raw := by
  change Slice image 0xbea [0x83, 0x3D, 0xD3, 0xE6, 0x02, 0x00, 0x04]
  exact sectionAt (by decide +kernel)

noncomputable def opbf1 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xbf1 [0x74, 0x1E]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000bf1)
      (jcc_rel8_effect_step 0x100000bf1 4 0x1e) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000bf1)
      (jcc_rel8_effect_exact 0x100000bf1 4 0x1e) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinnedbf1 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opbf1 wide).off (opbf1 wide).raw := by
  change Slice image 0xbf1 [0x74, 0x1E]
  exact sectionAt (by decide +kernel)

noncomputable def opbf3 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xbf3 [0x48, 0x83, 0x3D, 0xA5, 0xE6, 0x02, 0x00, 0x00]
    (cmp_m64_imm8_effect_step_data 0x100000bf3 0x48 (by decide) (.rip 0x2e6a5) (by decide) (by decide) (by decide) 0x0)
    (cmp_m64_imm8_effect_exact_data 0x100000bf3 0x48 (by decide) (.rip 0x2e6a5) (by decide) (by decide) (by decide) 0x0)

theorem pinnedbf3 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opbf3 wide).off (opbf3 wide).raw := by
  change Slice image 0xbf3 [0x48, 0x83, 0x3D, 0xA5, 0xE6, 0x02, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def opbfb [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xbfb [0x75, 0x14]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000bfb)
      (jcc_rel8_effect_step 0x100000bfb 5 0x14) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000bfb)
      (jcc_rel8_effect_exact 0x100000bfb 5 0x14) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinnedbfb [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opbfb wide).off (opbfb wide).raw := by
  change Slice image 0xbfb [0x75, 0x14]
  exact sectionAt (by decide +kernel)

noncomputable def opbfd [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xbfd [0x8B, 0x3D, 0xB9, 0xE6, 0x02, 0x00]
    (mov_r32_m32_low_effect_step_data 0x100000bfd 7 (.rip 0x2e6b9) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x100000bfd 7 (.rip 0x2e6b9) (by decide) (by decide) (by decide))

theorem pinnedbfd [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opbfd wide).off (opbfd wide).raw := by
  change Slice image 0xbfd [0x8B, 0x3D, 0xB9, 0xE6, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def opc03 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xc03 [0xBE, 0x11, 0x00, 0x00, 0x00]
    (mov_r32_imm32_effect_step 0x100000c03 0xbe (by decide) 0x11)
    (mov_r32_imm32_effect_exact 0x100000c03 0xbe (by decide) 0x11)

theorem pinnedc03 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opc03 wide).off (opc03 wide).raw := by
  change Slice image 0xc03 [0xBE, 0x11, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def opc08 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xc08 [0x31, 0xD2]
    (xor_r32_r32_effect_step 0x100000c08 0xd2 (by decide))
    (xor_r32_r32_effect_exact 0x100000c08 0xd2 (by decide))

theorem pinnedc08 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opc08 wide).off (opc08 wide).raw := by
  change Slice image 0xc08 [0x31, 0xD2]
  exact sectionAt (by decide +kernel)

noncomputable def opc0a (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xc0a [0x31, 0xC9]
    (xor_r32_r32_effect_step 0x100000c0a 0xc9 (by decide))
    (xor_r32_r32_effect_exact 0x100000c0a 0xc9 (by decide))

theorem pinnedc0a (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opc0a wide).off (opc0a wide).raw := by
  change Slice image 0xc0a [0x31, 0xC9]
  exact sectionAt (by decide +kernel)

noncomputable def opc0c [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xc0c [0xE8, 0xE3, 0xF7, 0xFF, 0xFF]
    (call_rel32_effect_step_data 0x100000c0c 0xfffff7e3 (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x100000c0c 0xfffff7e3 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinnedc0c [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opc0c wide).off (opc0c wide).raw := by
  change Slice image 0xc0c [0xE8, 0xE3, 0xF7, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def opc11 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xc11 [0x48, 0x83, 0xC4, 0x08]
    (add_r64_imm8_effect_step 0x100000c11 0x48 0xc4 0x8 (by decide) (by decide) (by decide))
    (add_r64_imm8_effect_exact 0x100000c11 0x48 0xc4 0x8 (by decide) (by decide) (by decide))

theorem pinnedc11 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opc11 wide).off (opc11 wide).raw := by
  change Slice image 0xc11 [0x48, 0x83, 0xC4, 0x08]
  exact sectionAt (by decide +kernel)

noncomputable def opc15 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xc15 [0x5B]
    (pop_r64_effect_step_data 0x100000c15 0x5b (by decide) (by decide))
    (pop_r64_effect_exact_data 0x100000c15 0x5b (by decide))

theorem pinnedc15 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opc15 wide).off (opc15 wide).raw := by
  change Slice image 0xc15 [0x5B]
  exact sectionAt (by decide +kernel)

noncomputable def opc16 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xc16 [0x5D]
    (pop_r64_effect_step_data 0x100000c16 0x5d (by decide) (by decide))
    (pop_r64_effect_exact_data 0x100000c16 0x5d (by decide))

theorem pinnedc16 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opc16 wide).off (opc16 wide).raw := by
  change Slice image 0xc16 [0x5D]
  exact sectionAt (by decide +kernel)

noncomputable def opc17 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xc17 [0xC7, 0x05, 0xA3, 0xE6, 0x02, 0x00, 0x00, 0x00, 0x00, 0x00]
    (mov_m32_imm32_effect_step_data 0x100000c17 (.rip 0x2e6a3) (by decide) (by decide) (by decide) 0x0)
    (mov_m32_imm32_effect_exact_data 0x100000c17 (.rip 0x2e6a3) (by decide) (by decide) (by decide) 0x0)

theorem pinnedc17 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opc17 wide).off (opc17 wide).raw := by
  change Slice image 0xc17 [0xC7, 0x05, 0xA3, 0xE6, 0x02, 0x00, 0x00, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def opc21 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xc21 [0xC3]
    (ret_effect_step_data 0x100000c21)
    (ret_effect_exact_data 0x100000c21)

theorem pinnedc21 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opc21 wide).off (opc21 wide).raw := by
  change Slice image 0xc21 [0xC3]
  exact sectionAt (by decide +kernel)

end JobChannel.HTTPS.Agent.ServiceElf.Ops
