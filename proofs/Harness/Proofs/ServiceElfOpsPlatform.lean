import Harness.Proofs.ServiceElfSteps
import X86Proofs.Instructions.Adc.Generated.Imm32.Triple
import X86Proofs.Instructions.Add.Generated.AccImm32.Triple
import X86Proofs.Instructions.Add.Generated.Imm32.Triple
import X86Proofs.Instructions.Add.Generated.Imm8.Triple
import X86Proofs.Instructions.Add.Generated.RM.Triple
import X86Proofs.Instructions.Add.Generated.RR.Triple
import X86Proofs.Instructions.And.Generated.R8.Triple
import X86Proofs.Instructions.And.Generated.RR.Triple
import X86Proofs.Instructions.Branch.Triple
import X86Proofs.Instructions.Call.Triple
import X86Proofs.Instructions.Cmov.Generated.RR.Triple
import X86Proofs.Instructions.Cmp.Generated.AccImm32.Triple
import X86Proofs.Instructions.Cmp.Generated.Imm32.Triple
import X86Proofs.Instructions.Cmp.Generated.Imm8.Triple
import X86Proofs.Instructions.Cmp.Generated.MImm32.Triple
import X86Proofs.Instructions.Cmp.Generated.RR.Triple
import X86Proofs.Instructions.Dec.Generated.R.Triple
import X86Proofs.Instructions.Imul.Generated.RR.Triple
import X86Proofs.Instructions.Imul.Generated.RRImm32.Triple
import X86Proofs.Instructions.Imul.Generated.RRImm8.Triple
import X86Proofs.Instructions.Inc.Generated.R.Triple
import X86Proofs.Instructions.Lea.Generated.RM.Triple
import X86Proofs.Instructions.Lea.Triple
import X86Proofs.Instructions.Mov.Generated.MImm32C7.Triple
import X86Proofs.Instructions.Mov.Generated.MR.Triple
import X86Proofs.Instructions.Mov.Triple
import X86Proofs.Instructions.MovLoad.Triple
import X86Proofs.Instructions.MovStore.Triple
import X86Proofs.Instructions.Movzx.Generated.RM8.Triple
import X86Proofs.Instructions.Movzx.Generated.RR8.Triple
import X86Proofs.Instructions.Mul.Generated.R.Triple
import X86Proofs.Instructions.Neg.Generated.R.Triple
import X86Proofs.Instructions.Or.Generated.R8.Triple
import X86Proofs.Instructions.Or.Generated.RR.Triple
import X86Proofs.Instructions.Pop.Triple
import X86Proofs.Instructions.Push.Triple
import X86Proofs.Instructions.Sbb.Generated.RR.Triple
import X86Proofs.Instructions.Setcc.Generated.R8.Triple
import X86Proofs.Instructions.Shl.Generated.R.Triple
import X86Proofs.Instructions.Shr.Generated.R.Triple
import X86Proofs.Instructions.Sub.Generated.Imm8.Triple
import X86Proofs.Instructions.Sub.Generated.RR.Triple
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

noncomputable def opf77 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xf77 [0x55]
    (push_r64_effect_step_data 0x100000f77 0x55 (by decide))
    (push_r64_effect_exact_data 0x100000f77 0x55 (by decide))

theorem pinnedf77 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opf77 wide).off (opf77 wide).raw := by
  change Slice image 0xf77 [0x55]
  exact sectionAt (by decide +kernel)

noncomputable def opf78 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xf78 [0x48, 0x89, 0xE5]
    (mov_r64_r64_effect_step 0x100000f78 0x48 0xe5 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100000f78 0x48 0xe5 (by decide) (by decide))

theorem pinnedf78 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opf78 wide).off (opf78 wide).raw := by
  change Slice image 0xf78 [0x48, 0x89, 0xE5]
  exact sectionAt (by decide +kernel)

noncomputable def opf7b (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xf7b [0x31, 0xC9]
    (xor_r32_r32_effect_step 0x100000f7b 0xc9 (by decide))
    (xor_r32_r32_effect_exact 0x100000f7b 0xc9 (by decide))

theorem pinnedf7b (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opf7b wide).off (opf7b wide).raw := by
  change Slice image 0xf7b [0x31, 0xC9]
  exact sectionAt (by decide +kernel)

noncomputable def opf7d (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xf7d [0x85, 0xFF]
    (test_r32_r32_effect_step 0x100000f7d 0xff (by decide))
    (test_r32_r32_effect_exact 0x100000f7d 0xff (by decide))

theorem pinnedf7d (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opf7d wide).off (opf7d wide).raw := by
  change Slice image 0xf7d [0x85, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def opf7f (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xf7f [0x0F, 0x95, 0xC1]
    (StepEffect.atFlags fun c => (setcc_r8_effect_step 0x100000f7f 5 0xc1 (by decide) (by decide) c))
    (StepExact.atFlags fun c => (setcc_r8_effect_exact 0x100000f7f 5 0xc1 (by decide) (by decide) c))

theorem pinnedf7f (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opf7f wide).off (opf7f wide).raw := by
  change Slice image 0xf7f [0x0F, 0x95, 0xC1]
  exact sectionAt (by decide +kernel)

noncomputable def opf82 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xf82 [0xB8, 0x19, 0x00, 0x00, 0x00]
    (mov_r32_imm32_effect_step 0x100000f82 0xb8 (by decide) 0x19)
    (mov_r32_imm32_effect_exact 0x100000f82 0xb8 (by decide) 0x19)

theorem pinnedf82 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opf82 wide).off (opf82 wide).raw := by
  change Slice image 0xf82 [0xB8, 0x19, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def opf87 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xf87 [0x48, 0x89, 0xCF]
    (mov_r64_r64_effect_step 0x100000f87 0x48 0xcf (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100000f87 0x48 0xcf (by decide) (by decide))

theorem pinnedf87 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opf87 wide).off (opf87 wide).raw := by
  change Slice image 0xf87 [0x48, 0x89, 0xCF]
  exact sectionAt (by decide +kernel)

noncomputable def opf8e [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xf8e [0x55]
    (push_r64_effect_step_data 0x100000f8e 0x55 (by decide))
    (push_r64_effect_exact_data 0x100000f8e 0x55 (by decide))

theorem pinnedf8e [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opf8e wide).off (opf8e wide).raw := by
  change Slice image 0xf8e [0x55]
  exact sectionAt (by decide +kernel)

noncomputable def opf8f (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xf8f [0x48, 0x89, 0xE5]
    (mov_r64_r64_effect_step 0x100000f8f 0x48 0xe5 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100000f8f 0x48 0xe5 (by decide) (by decide))

theorem pinnedf8f (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opf8f wide).off (opf8f wide).raw := by
  change Slice image 0xf8f [0x48, 0x89, 0xE5]
  exact sectionAt (by decide +kernel)

noncomputable def opf92 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xf92 [0x41, 0x56]
    (push_r64_rex_effect_step_data 0x100000f92 0x41 0x56 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x100000f92 0x41 0x56 (by decide) (by decide))

theorem pinnedf92 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opf92 wide).off (opf92 wide).raw := by
  change Slice image 0xf92 [0x41, 0x56]
  exact sectionAt (by decide +kernel)

noncomputable def opf94 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xf94 [0x53]
    (push_r64_effect_step_data 0x100000f94 0x53 (by decide))
    (push_r64_effect_exact_data 0x100000f94 0x53 (by decide))

theorem pinnedf94 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opf94 wide).off (opf94 wide).raw := by
  change Slice image 0xf94 [0x53]
  exact sectionAt (by decide +kernel)

noncomputable def opf95 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xf95 [0x48, 0x83, 0xEC, 0x10]
    (sub_r64_imm8_effect_step 0x100000f95 0x48 0xec 0x10 (by decide) (by decide) (by decide))
    (sub_r64_imm8_effect_exact 0x100000f95 0x48 0xec 0x10 (by decide) (by decide) (by decide))

theorem pinnedf95 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opf95 wide).off (opf95 wide).raw := by
  change Slice image 0xf95 [0x48, 0x83, 0xEC, 0x10]
  exact sectionAt (by decide +kernel)

noncomputable def opf99 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xf99 [0x48, 0x89, 0xFB]
    (mov_r64_r64_effect_step 0x100000f99 0x48 0xfb (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100000f99 0x48 0xfb (by decide) (by decide))

theorem pinnedf99 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opf99 wide).off (opf99 wide).raw := by
  change Slice image 0xf99 [0x48, 0x89, 0xFB]
  exact sectionAt (by decide +kernel)

noncomputable def opf9c (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xf9c [0x4C, 0x8D, 0x75, 0xE0]
    (lea_r64_effect_step 0x100000f9c 0x4c (by decide) 6 (.base 5 (.d8 0xe0)) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100000f9c 0x4c (by decide) 6 (.base 5 (.d8 0xe0)) (by decide) (by decide) (by decide))

theorem pinnedf9c (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opf9c wide).off (opf9c wide).raw := by
  change Slice image 0xf9c [0x4C, 0x8D, 0x75, 0xE0]
  exact sectionAt (by decide +kernel)

noncomputable def opfa0 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xfa0 [0x4C, 0x89, 0xF7]
    (mov_r64_r64_effect_step 0x100000fa0 0x4c 0xf7 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100000fa0 0x4c 0xf7 (by decide) (by decide))

theorem pinnedfa0 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opfa0 wide).off (opfa0 wide).raw := by
  change Slice image 0xfa0 [0x4C, 0x89, 0xF7]
  exact sectionAt (by decide +kernel)

noncomputable def opfa3 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xfa3 [0xE8, 0xF0, 0x02, 0x00, 0x00]
    (call_rel32_effect_step_data 0x100000fa3 0x2f0 (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x100000fa3 0x2f0 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinnedfa3 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opfa3 wide).off (opfa3 wide).raw := by
  change Slice image 0xfa3 [0xE8, 0xF0, 0x02, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def opfa8 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xfa8 [0x48, 0x89, 0xC1]
    (mov_r64_r64_effect_step 0x100000fa8 0x48 0xc1 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100000fa8 0x48 0xc1 (by decide) (by decide))

theorem pinnedfa8 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opfa8 wide).off (opfa8 wide).raw := by
  change Slice image 0xfa8 [0x48, 0x89, 0xC1]
  exact sectionAt (by decide +kernel)

noncomputable def opfab [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xfab [0x49, 0x8B, 0x06]
    (mov_r64_m64_effect_step_data 0x100000fab 0x49 (by decide) 0 (.base 14 .none) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x100000fab 0x49 (by decide) 0 (.base 14 .none) (by decide) (by decide) (by decide))

theorem pinnedfab [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opfab wide).off (opfab wide).raw := by
  change Slice image 0xfab [0x49, 0x8B, 0x06]
  exact sectionAt (by decide +kernel)

noncomputable def opfae (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xfae [0x48, 0x89, 0xC2]
    (mov_r64_r64_effect_step 0x100000fae 0x48 0xc2 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100000fae 0x48 0xc2 (by decide) (by decide))

theorem pinnedfae (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opfae wide).off (opfae wide).raw := by
  change Slice image 0xfae [0x48, 0x89, 0xC2]
  exact sectionAt (by decide +kernel)

noncomputable def opfb1 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xfb1 [0x48, 0xC1, 0xEA, 0x08]
    (shr_r64_imm8_effect_step 0x100000fb1 0x48 0xea 0x8 (by decide) (by decide) (by decide))
    (shr_r64_imm8_effect_exact 0x100000fb1 0x48 0xea 0x8 (by decide) (by decide) (by decide))

theorem pinnedfb1 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opfb1 wide).off (opfb1 wide).raw := by
  change Slice image 0xfb1 [0x48, 0xC1, 0xEA, 0x08]
  exact sectionAt (by decide +kernel)

noncomputable def opfb5 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xfb5 [0x49, 0x81, 0x7E, 0x08, 0x00, 0xCA, 0x9A, 0x3B]
    (cmp_m64_imm32_effect_step_data 0x100000fb5 0x49 (by decide) (.base 14 (.d8 0x8)) (by decide) (by decide) (by decide) 0x3b9aca00)
    (cmp_m64_imm32_effect_exact_data 0x100000fb5 0x49 (by decide) (.base 14 (.d8 0x8)) (by decide) (by decide) (by decide) 0x3b9aca00)

theorem pinnedfb5 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opfb5 wide).off (opfb5 wide).raw := by
  change Slice image 0xfb5 [0x49, 0x81, 0x7E, 0x08, 0x00, 0xCA, 0x9A, 0x3B]
  exact sectionAt (by decide +kernel)

noncomputable def opfbd (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xfbd [0x48, 0xC7, 0xC6, 0xFF, 0xFF, 0xFF, 0xFF]
    (mov_r64_imm32_effect_step 0x100000fbd 0x48 0xc6 (by decide) (by decide) (by decide) 0xffffffff)
    (mov_r64_imm32_effect_exact 0x100000fbd 0x48 0xc6 (by decide) (by decide) (by decide) 0xffffffff)

theorem pinnedfbd (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opfbd wide).off (opfbd wide).raw := by
  change Slice image 0xfbd [0x48, 0xC7, 0xC6, 0xFF, 0xFF, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def opfc4 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xfc4 [0x48, 0xC7, 0xC7, 0xFF, 0xFF, 0xFF, 0xFF]
    (mov_r64_imm32_effect_step 0x100000fc4 0x48 0xc7 (by decide) (by decide) (by decide) 0xffffffff)
    (mov_r64_imm32_effect_exact 0x100000fc4 0x48 0xc7 (by decide) (by decide) (by decide) 0xffffffff)

theorem pinnedfc4 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opfc4 wide).off (opfc4 wide).raw := by
  change Slice image 0xfc4 [0x48, 0xC7, 0xC7, 0xFF, 0xFF, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def opfcb (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xfcb [0x48, 0x0F, 0x42, 0xF8]
    (StepEffect.atFlags fun c => (cmov_r64_r64_effect_step 0x100000fcb 2 0x48 (by decide) 0xf8 (by decide) c))
    (StepExact.atFlags fun c => (cmov_r64_r64_effect_exact 0x100000fcb 2 0x48 (by decide) 0xf8 (by decide) c))

theorem pinnedfcb (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opfcb wide).off (opfcb wide).raw := by
  change Slice image 0xfcb [0x48, 0x0F, 0x42, 0xF8]
  exact sectionAt (by decide +kernel)

noncomputable def opfcf (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xfcf [0x48, 0x81, 0xFA, 0x57, 0x86, 0xF4, 0x00]
    (cmp_r64_imm32_effect_step 0x100000fcf 0x48 0xfa 0xf48657 (by decide) (by decide) (by decide))
    (cmp_r64_imm32_effect_exact 0x100000fcf 0x48 0xfa 0xf48657 (by decide) (by decide) (by decide))

theorem pinnedfcf (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opfcf wide).off (opfcf wide).raw := by
  change Slice image 0xfcf [0x48, 0x81, 0xFA, 0x57, 0x86, 0xF4, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def opfd6 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xfd6 [0x48, 0x0F, 0x43, 0xFE]
    (StepEffect.atFlags fun c => (cmov_r64_r64_effect_step 0x100000fd6 3 0x48 (by decide) 0xfe (by decide) c))
    (StepExact.atFlags fun c => (cmov_r64_r64_effect_exact 0x100000fd6 3 0x48 (by decide) 0xfe (by decide) c))

theorem pinnedfd6 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opfd6 wide).off (opfd6 wide).raw := by
  change Slice image 0xfd6 [0x48, 0x0F, 0x43, 0xFE]
  exact sectionAt (by decide +kernel)

noncomputable def opfda (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xfda [0x48, 0x3D, 0x80, 0x85, 0x74, 0x67]
    (cmp_rax_imm32_effect_step 0x100000fda 0x48 0x67748580 (by decide))
    (cmp_rax_imm32_effect_exact 0x100000fda 0x48 0x67748580 (by decide))

theorem pinnedfda (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opfda wide).off (opfda wide).raw := by
  change Slice image 0xfda [0x48, 0x3D, 0x80, 0x85, 0x74, 0x67]
  exact sectionAt (by decide +kernel)

noncomputable def opfe0 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xfe0 [0x48, 0x0F, 0x42, 0xFE]
    (StepEffect.atFlags fun c => (cmov_r64_r64_effect_step 0x100000fe0 2 0x48 (by decide) 0xfe (by decide) c))
    (StepExact.atFlags fun c => (cmov_r64_r64_effect_exact 0x100000fe0 2 0x48 (by decide) 0xfe (by decide) c))

theorem pinnedfe0 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opfe0 wide).off (opfe0 wide).raw := by
  change Slice image 0xfe0 [0x48, 0x0F, 0x42, 0xFE]
  exact sectionAt (by decide +kernel)

noncomputable def opfe4 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xfe4 [0x31, 0xC0]
    (xor_r32_r32_effect_step 0x100000fe4 0xc0 (by decide))
    (xor_r32_r32_effect_exact 0x100000fe4 0xc0 (by decide))

theorem pinnedfe4 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opfe4 wide).off (opfe4 wide).raw := by
  change Slice image 0xfe4 [0x31, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def opfe6 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xfe6 [0x48, 0xF7, 0xD9]
    (neg_r64_effect_step 0x100000fe6 0x48 0xd9 (by decide) (by decide) (by decide))
    (neg_r64_effect_exact 0x100000fe6 0x48 0xd9 (by decide) (by decide) (by decide))

theorem pinnedfe6 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opfe6 wide).off (opfe6 wide).raw := by
  change Slice image 0xfe6 [0x48, 0xF7, 0xD9]
  exact sectionAt (by decide +kernel)

noncomputable def opfe9 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xfe9 [0x48, 0x19, 0xC0]
    (StepEffect.atFlags fun c => (sbb_r64_r64_effect_step 0x100000fe9 0x48 0xc0 c (by decide) (by decide)))
    (StepExact.atFlags fun c => (sbb_r64_r64_effect_exact 0x100000fe9 0x48 0xc0 c (by decide) (by decide)))

theorem pinnedfe9 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opfe9 wide).off (opfe9 wide).raw := by
  change Slice image 0xfe9 [0x48, 0x19, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def opfec (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xfec [0x48, 0x09, 0xF8]
    (or_r64_r64_effect_step 0x100000fec 0x48 0xf8 (by decide) (by decide))
    (or_r64_r64_effect_exact 0x100000fec 0x48 0xf8 (by decide) (by decide))

theorem pinnedfec (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opfec wide).off (opfec wide).raw := by
  change Slice image 0xfec [0x48, 0x09, 0xF8]
  exact sectionAt (by decide +kernel)

noncomputable def opfef (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xfef [0x48, 0x85, 0xDB]
    (test_r64_r64_effect_step 0x100000fef 0x48 0xdb (by decide) (by decide))
    (test_r64_r64_effect_exact 0x100000fef 0x48 0xdb (by decide) (by decide))

theorem pinnedfef (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opfef wide).off (opfef wide).raw := by
  change Slice image 0xfef [0x48, 0x85, 0xDB]
  exact sectionAt (by decide +kernel)

noncomputable def opff2 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xff2 [0x74, 0x03]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000ff2)
      (jcc_rel8_effect_step 0x100000ff2 4 0x3) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000ff2)
      (jcc_rel8_effect_exact 0x100000ff2 4 0x3) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinnedff2 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opff2 wide).off (opff2 wide).raw := by
  change Slice image 0xff2 [0x74, 0x03]
  exact sectionAt (by decide +kernel)

noncomputable def opff4 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xff4 [0x48, 0x89, 0x03]
    (mov_m64_r64_effect_step_data 0x100000ff4 0x48 (by decide) 0 (.base 3 .none) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x100000ff4 0x48 (by decide) 0 (.base 3 .none) (by decide) (by decide) (by decide))

theorem pinnedff4 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opff4 wide).off (opff4 wide).raw := by
  change Slice image 0xff4 [0x48, 0x89, 0x03]
  exact sectionAt (by decide +kernel)

noncomputable def opff7 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xff7 [0x48, 0x83, 0xC4, 0x10]
    (add_r64_imm8_effect_step 0x100000ff7 0x48 0xc4 0x10 (by decide) (by decide) (by decide))
    (add_r64_imm8_effect_exact 0x100000ff7 0x48 0xc4 0x10 (by decide) (by decide) (by decide))

theorem pinnedff7 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opff7 wide).off (opff7 wide).raw := by
  change Slice image 0xff7 [0x48, 0x83, 0xC4, 0x10]
  exact sectionAt (by decide +kernel)

noncomputable def opffb [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xffb [0x5B]
    (pop_r64_effect_step_data 0x100000ffb 0x5b (by decide) (by decide))
    (pop_r64_effect_exact_data 0x100000ffb 0x5b (by decide))

theorem pinnedffb [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opffb wide).off (opffb wide).raw := by
  change Slice image 0xffb [0x5B]
  exact sectionAt (by decide +kernel)

noncomputable def opffc [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xffc [0x41, 0x5E]
    (pop_r64_rex_effect_step_data 0x100000ffc 0x41 0x5e (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x100000ffc 0x41 0x5e (by decide) (by decide))

theorem pinnedffc [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opffc wide).off (opffc wide).raw := by
  change Slice image 0xffc [0x41, 0x5E]
  exact sectionAt (by decide +kernel)

noncomputable def opffe [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xffe [0x5D]
    (pop_r64_effect_step_data 0x100000ffe 0x5d (by decide) (by decide))
    (pop_r64_effect_exact_data 0x100000ffe 0x5d (by decide))

theorem pinnedffe [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opffe wide).off (opffe wide).raw := by
  change Slice image 0xffe [0x5D]
  exact sectionAt (by decide +kernel)

noncomputable def opfff [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xfff [0xC3]
    (ret_effect_step_data 0x100000fff)
    (ret_effect_exact_data 0x100000fff)

theorem pinnedfff [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opfff wide).off (opfff wide).raw := by
  change Slice image 0xfff [0xC3]
  exact sectionAt (by decide +kernel)

noncomputable def op1000 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1000 [0x31, 0xC0]
    (xor_r32_r32_effect_step 0x100001000 0xc0 (by decide))
    (xor_r32_r32_effect_exact 0x100001000 0xc0 (by decide))

theorem pinned1000 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1000 wide).off (op1000 wide).raw := by
  change Slice image 0x1000 [0x31, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op1002 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1002 [0x48, 0x85, 0xFF]
    (test_r64_r64_effect_step 0x100001002 0x48 0xff (by decide) (by decide))
    (test_r64_r64_effect_exact 0x100001002 0x48 0xff (by decide) (by decide))

theorem pinned1002 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1002 wide).off (op1002 wide).raw := by
  change Slice image 0x1002 [0x48, 0x85, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op1005 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1005 [0x0F, 0x84, 0x13, 0x02, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001005)
      (jcc_rel32_effect_step 0x100001005 4 0x213) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001005)
      (jcc_rel32_effect_exact 0x100001005 4 0x213) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned1005 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1005 wide).off (op1005 wide).raw := by
  change Slice image 0x1005 [0x0F, 0x84, 0x13, 0x02, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op100b (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x100b [0x48, 0x85, 0xF6]
    (test_r64_r64_effect_step 0x10000100b 0x48 0xf6 (by decide) (by decide))
    (test_r64_r64_effect_exact 0x10000100b 0x48 0xf6 (by decide) (by decide))

theorem pinned100b (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op100b wide).off (op100b wide).raw := by
  change Slice image 0x100b [0x48, 0x85, 0xF6]
  exact sectionAt (by decide +kernel)

noncomputable def op100e [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x100e [0x0F, 0x84, 0x0A, 0x02, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000100e)
      (jcc_rel32_effect_step 0x10000100e 4 0x20a) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000100e)
      (jcc_rel32_effect_exact 0x10000100e 4 0x20a) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned100e [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op100e wide).off (op100e wide).raw := by
  change Slice image 0x100e [0x0F, 0x84, 0x0A, 0x02, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1014 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1014 [0x48, 0x8B, 0x0F]
    (mov_r64_m64_effect_step_data 0x100001014 0x48 (by decide) 1 (.base 7 .none) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x100001014 0x48 (by decide) 1 (.base 7 .none) (by decide) (by decide) (by decide))

theorem pinned1014 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1014 wide).off (op1014 wide).raw := by
  change Slice image 0x1014 [0x48, 0x8B, 0x0F]
  exact sectionAt (by decide +kernel)

noncomputable def op1017 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1017 [0x48, 0x89, 0xCA]
    (mov_r64_r64_effect_step 0x100001017 0x48 0xca (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001017 0x48 0xca (by decide) (by decide))

theorem pinned1017 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1017 wide).off (op1017 wide).raw := by
  change Slice image 0x1017 [0x48, 0x89, 0xCA]
  exact sectionAt (by decide +kernel)

noncomputable def op101a (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x101a [0x48, 0xC1, 0xEA, 0x08]
    (shr_r64_imm8_effect_step 0x10000101a 0x48 0xea 0x8 (by decide) (by decide) (by decide))
    (shr_r64_imm8_effect_exact 0x10000101a 0x48 0xea 0x8 (by decide) (by decide) (by decide))

theorem pinned101a (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op101a wide).off (op101a wide).raw := by
  change Slice image 0x101a [0x48, 0xC1, 0xEA, 0x08]
  exact sectionAt (by decide +kernel)

noncomputable def op101e (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x101e [0x31, 0xC0]
    (xor_r32_r32_effect_step 0x10000101e 0xc0 (by decide))
    (xor_r32_r32_effect_exact 0x10000101e 0xc0 (by decide))

theorem pinned101e (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op101e wide).off (op101e wide).raw := by
  change Slice image 0x101e [0x31, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op1020 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1020 [0x48, 0x81, 0xFA, 0x56, 0x86, 0xF4, 0x00]
    (cmp_r64_imm32_effect_step 0x100001020 0x48 0xfa 0xf48656 (by decide) (by decide) (by decide))
    (cmp_r64_imm32_effect_exact 0x100001020 0x48 0xfa 0xf48656 (by decide) (by decide) (by decide))

theorem pinned1020 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1020 wide).off (op1020 wide).raw := by
  change Slice image 0x1020 [0x48, 0x81, 0xFA, 0x56, 0x86, 0xF4, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1027 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1027 [0x0F, 0x87, 0xF1, 0x01, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001027)
      (jcc_rel32_effect_step 0x100001027 7 0x1f1) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001027)
      (jcc_rel32_effect_exact 0x100001027 7 0x1f1) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned1027 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1027 wide).off (op1027 wide).raw := by
  change Slice image 0x1027 [0x0F, 0x87, 0xF1, 0x01, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op102d (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x102d [0x89, 0xCA]
    (mov_r32_r32_effect_step 0x10000102d 0xca (by decide))
    (mov_r32_r32_effect_exact 0x10000102d 0xca (by decide))

theorem pinned102d (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op102d wide).off (op102d wide).raw := by
  change Slice image 0x102d [0x89, 0xCA]
  exact sectionAt (by decide +kernel)

noncomputable def op102f (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x102f [0xB8, 0x07, 0x45, 0x2E, 0xC2]
    (mov_r32_imm32_effect_step 0x10000102f 0xb8 (by decide) 0xc22e4507)
    (mov_r32_imm32_effect_exact 0x10000102f 0xb8 (by decide) 0xc22e4507)

theorem pinned102f (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op102f wide).off (op102f wide).raw := by
  change Slice image 0x102f [0xB8, 0x07, 0x45, 0x2E, 0xC2]
  exact sectionAt (by decide +kernel)

noncomputable def op1034 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1034 [0x48, 0x0F, 0xAF, 0xC2]
    (imul_r64_r64_effect_step 0x100001034 0x48 (by decide) 0xc2 (by decide))
    (imul_r64_r64_effect_exact 0x100001034 0x48 (by decide) 0xc2 (by decide))

theorem pinned1034 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1034 wide).off (op1034 wide).raw := by
  change Slice image 0x1034 [0x48, 0x0F, 0xAF, 0xC2]
  exact sectionAt (by decide +kernel)

noncomputable def op1038 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1038 [0x48, 0xC1, 0xE8, 0x30]
    (shr_r64_imm8_effect_step 0x100001038 0x48 0xe8 0x30 (by decide) (by decide) (by decide))
    (shr_r64_imm8_effect_exact 0x100001038 0x48 0xe8 0x30 (by decide) (by decide) (by decide))

theorem pinned1038 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1038 wide).off (op1038 wide).raw := by
  change Slice image 0x1038 [0x48, 0xC1, 0xE8, 0x30]
  exact sectionAt (by decide +kernel)

noncomputable def op103c (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x103c [0x8D, 0x50, 0x04]
    (lea_r32_effect_step 0x10000103c 2 (.base 0 (.d8 0x4)) (by decide) (by decide) (by decide))
    (lea_r32_effect_exact 0x10000103c 2 (.base 0 (.d8 0x4)) (by decide) (by decide) (by decide))

theorem pinned103c (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op103c wide).off (op103c wide).raw := by
  change Slice image 0x103c [0x8D, 0x50, 0x04]
  exact sectionAt (by decide +kernel)

noncomputable def op103f (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x103f [0xBF, 0xFF, 0xFF, 0x00, 0x00]
    (mov_r32_imm32_effect_step 0x10000103f 0xbf (by decide) 0xffff)
    (mov_r32_imm32_effect_exact 0x10000103f 0xbf (by decide) 0xffff)

theorem pinned103f (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op103f wide).off (op103f wide).raw := by
  change Slice image 0x103f [0xBF, 0xFF, 0xFF, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1044 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1044 [0x41, 0x89, 0xD0]
    (mov_r32_r32_rex_effect_step 0x100001044 0x41 0xd0 (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x100001044 0x41 0xd0 (by decide) (by decide))

theorem pinned1044 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1044 wide).off (op1044 wide).raw := by
  change Slice image 0x1044 [0x41, 0x89, 0xD0]
  exact sectionAt (by decide +kernel)

noncomputable def op1047 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1047 [0x41, 0x21, 0xF8]
    (and_r32_r32_rex_effect_step 0x100001047 0x41 0xf8 (by decide) (by decide))
    (and_r32_r32_rex_effect_exact 0x100001047 0x41 0xf8 (by decide) (by decide))

theorem pinned1047 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1047 wide).off (op1047 wide).raw := by
  change Slice image 0x1047 [0x41, 0x21, 0xF8]
  exact sectionAt (by decide +kernel)

noncomputable def op104a (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x104a [0x45, 0x69, 0xC0, 0x93, 0x24, 0x00, 0x00]
    (imul_r32_r32_imm32_rex_effect_step 0x10000104a 0x45 (by decide) 0xc0 (by decide) 0x2493)
    (imul_r32_r32_imm32_rex_effect_exact 0x10000104a 0x45 (by decide) 0xc0 (by decide) 0x2493)

theorem pinned104a (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op104a wide).off (op104a wide).raw := by
  change Slice image 0x104a [0x45, 0x69, 0xC0, 0x93, 0x24, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1051 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1051 [0x41, 0xC1, 0xE8, 0x10]
    (shr_r32_imm8_rex_effect_step 0x100001051 0x41 0xe8 0x10 (by decide) (by decide) (by decide))
    (shr_r32_imm8_rex_effect_exact 0x100001051 0x41 0xe8 0x10 (by decide) (by decide) (by decide))

theorem pinned1051 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1051 wide).off (op1051 wide).raw := by
  change Slice image 0x1051 [0x41, 0xC1, 0xE8, 0x10]
  exact sectionAt (by decide +kernel)

noncomputable def op1055 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1055 [0x44, 0x29, 0xC2]
    (sub_r32_r32_rex_effect_step 0x100001055 0x44 0xc2 (by decide) (by decide))
    (sub_r32_r32_rex_effect_exact 0x100001055 0x44 0xc2 (by decide) (by decide))

theorem pinned1055 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1055 wide).off (op1055 wide).raw := by
  change Slice image 0x1055 [0x44, 0x29, 0xC2]
  exact sectionAt (by decide +kernel)

noncomputable def op1058 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1058 [0x21, 0xFA]
    (and_r32_r32_effect_step 0x100001058 0xfa (by decide))
    (and_r32_r32_effect_exact 0x100001058 0xfa (by decide))

theorem pinned1058 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1058 wide).off (op1058 wide).raw := by
  change Slice image 0x1058 [0x21, 0xFA]
  exact sectionAt (by decide +kernel)

noncomputable def op105a (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x105a [0xD1, 0xEA]
    (shr_r32_one_effect_step 0x10000105a 0xea (by decide) (by decide))
    (shr_r32_one_effect_exact 0x10000105a 0xea (by decide) (by decide))

theorem pinned105a (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op105a wide).off (op105a wide).raw := by
  change Slice image 0x105a [0xD1, 0xEA]
  exact sectionAt (by decide +kernel)

noncomputable def op105c (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x105c [0x44, 0x01, 0xC2]
    (add_r32_r32_rex_effect_step 0x10000105c 0x44 0xc2 (by decide) (by decide))
    (add_r32_r32_rex_effect_exact 0x10000105c 0x44 0xc2 (by decide) (by decide))

theorem pinned105c (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op105c wide).off (op105c wide).raw := by
  change Slice image 0x105c [0x44, 0x01, 0xC2]
  exact sectionAt (by decide +kernel)

noncomputable def op105f (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x105f [0xC1, 0xEA, 0x02]
    (shr_r32_imm8_effect_step 0x10000105f 0xea 0x2 (by decide) (by decide))
    (shr_r32_imm8_effect_exact 0x10000105f 0xea 0x2 (by decide) (by decide))

theorem pinned105f (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op105f wide).off (op105f wide).raw := by
  change Slice image 0x105f [0xC1, 0xEA, 0x02]
  exact sectionAt (by decide +kernel)

noncomputable def op1062 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1062 [0x44, 0x8D, 0x04, 0xD5, 0x00, 0x00, 0x00, 0x00]
    (lea_r32_rex_effect_step 0x100001062 0x44 (by decide) 0 (.abs (some 2) 3 0x0) (by decide) (by decide) (by decide))
    (lea_r32_rex_effect_exact 0x100001062 0x44 (by decide) 0 (.abs (some 2) 3 0x0) (by decide) (by decide) (by decide))

theorem pinned1062 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1062 wide).off (op1062 wide).raw := by
  change Slice image 0x1062 [0x44, 0x8D, 0x04, 0xD5, 0x00, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op106a (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x106a [0x44, 0x29, 0xC2]
    (sub_r32_r32_rex_effect_step 0x10000106a 0x44 0xc2 (by decide) (by decide))
    (sub_r32_r32_rex_effect_exact 0x10000106a 0x44 0xc2 (by decide) (by decide))

theorem pinned106a (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op106a wide).off (op106a wide).raw := by
  change Slice image 0x106a [0x44, 0x29, 0xC2]
  exact sectionAt (by decide +kernel)

noncomputable def op106d (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x106d [0x01, 0xC2]
    (add_r32_r32_effect_step 0x10000106d 0xc2 (by decide))
    (add_r32_r32_effect_exact 0x10000106d 0xc2 (by decide))

theorem pinned106d (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op106d wide).off (op106d wide).raw := by
  change Slice image 0x106d [0x01, 0xC2]
  exact sectionAt (by decide +kernel)

noncomputable def op106f (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x106f [0x83, 0xC2, 0x04]
    (add_r32_imm8_effect_step 0x10000106f 0xc2 0x4 (by decide) (by decide))
    (add_r32_imm8_effect_exact 0x10000106f 0xc2 0x4 (by decide) (by decide))

theorem pinned106f (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op106f wide).off (op106f wide).raw := by
  change Slice image 0x106f [0x83, 0xC2, 0x04]
  exact sectionAt (by decide +kernel)

noncomputable def op1072 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1072 [0x21, 0xFA]
    (and_r32_r32_effect_step 0x100001072 0xfa (by decide))
    (and_r32_r32_effect_exact 0x100001072 0xfa (by decide))

theorem pinned1072 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1072 wide).off (op1072 wide).raw := by
  change Slice image 0x1072 [0x21, 0xFA]
  exact sectionAt (by decide +kernel)

noncomputable def op1074 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1074 [0x89, 0x56, 0x18]
    (mov_m32_r32_low_effect_step_data 0x100001074 2 (.base 6 (.d8 0x18)) (by decide) (by decide) (by decide))
    (mov_m32_r32_low_effect_exact_data 0x100001074 2 (.base 6 (.d8 0x18)) (by decide) (by decide) (by decide))

theorem pinned1074 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1074 wide).off (op1074 wide).raw := by
  change Slice image 0x1074 [0x89, 0x56, 0x18]
  exact sectionAt (by decide +kernel)

noncomputable def op1077 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1077 [0xBA, 0xB2, 0x07, 0x00, 0x00]
    (mov_r32_imm32_effect_step 0x100001077 0xba (by decide) 0x7b2)
    (mov_r32_imm32_effect_exact 0x100001077 0xba (by decide) 0x7b2)

theorem pinned1077 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1077 wide).off (op1077 wide).raw := by
  change Slice image 0x1077 [0xBA, 0xB2, 0x07, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op107c (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x107c [0xBF, 0x4E, 0xF8, 0xFF, 0xFF]
    (mov_r32_imm32_effect_step 0x10000107c 0xbf (by decide) 0xfffff84e)
    (mov_r32_imm32_effect_exact 0x10000107c 0xbf (by decide) 0xfffff84e)

theorem pinned107c (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op107c wide).off (op107c wide).raw := by
  change Slice image 0x107c [0xBF, 0x4E, 0xF8, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op1081 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1081 [0x41, 0x89, 0xD0]
    (mov_r32_r32_rex_effect_step 0x100001081 0x41 0xd0 (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x100001081 0x41 0xd0 (by decide) (by decide))

theorem pinned1081 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1081 wide).off (op1081 wide).raw := by
  change Slice image 0x1081 [0x41, 0x89, 0xD0]
  exact sectionAt (by decide +kernel)

noncomputable def op1084 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1084 [0xF6, 0xC2, 0x03]
    (test_r8_imm8_low_effect_step 0x100001084 0xc2 0x3 (by decide) (by decide) (by decide))
    (test_r8_imm8_low_effect_exact 0x100001084 0xc2 0x3 (by decide) (by decide) (by decide))

theorem pinned1084 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1084 wide).off (op1084 wide).raw := by
  change Slice image 0x1084 [0xF6, 0xC2, 0x03]
  exact sectionAt (by decide +kernel)

noncomputable def op1087 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1087 [0x74, 0x0C]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001087)
      (jcc_rel8_effect_step 0x100001087 4 0xc) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001087)
      (jcc_rel8_effect_exact 0x100001087 4 0xc) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned1087 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1087 wide).off (op1087 wide).raw := by
  change Slice image 0x1087 [0x74, 0x0C]
  exact sectionAt (by decide +kernel)

noncomputable def op1089 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1089 [0x45, 0x31, 0xD2]
    (xor_r32_r32_rex_effect_step 0x100001089 0x45 0xd2 (by decide) (by decide))
    (xor_r32_r32_rex_effect_exact 0x100001089 0x45 0xd2 (by decide) (by decide))

theorem pinned1089 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1089 wide).off (op1089 wide).raw := by
  change Slice image 0x1089 [0x45, 0x31, 0xD2]
  exact sectionAt (by decide +kernel)

noncomputable def op108c (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x108c [0x3D, 0x6C, 0x01, 0x00, 0x00]
    (cmp_eax_imm32_effect_step 0x10000108c 0x16c)
    (cmp_eax_imm32_effect_exact 0x10000108c 0x16c)

theorem pinned108c (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op108c wide).off (op108c wide).raw := by
  change Slice image 0x108c [0x3D, 0x6C, 0x01, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1091 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1091 [0x7F, 0x6D]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001091)
      (jcc_rel8_effect_step 0x100001091 15 0x6d) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001091)
      (jcc_rel8_effect_exact 0x100001091 15 0x6d) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned1091 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1091 wide).off (op1091 wide).raw := by
  change Slice image 0x1091 [0x7F, 0x6D]
  exact sectionAt (by decide +kernel)

noncomputable def op1093 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1093 [0xEB, 0x7C]
    (jmp_rel8_effect_step_data 0x100001093 0x7c (Nat.lt_of_lt_of_le (by decide) wide))
    (jmp_rel8_effect_exact_data 0x100001093 0x7c (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned1093 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1093 wide).off (op1093 wide).raw := by
  change Slice image 0x1093 [0xEB, 0x7C]
  exact sectionAt (by decide +kernel)

noncomputable def op1095 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1095 [0x4D, 0x69, 0xD0, 0x1F, 0x85, 0xEB, 0x51]
    (imul_r64_r64_imm32_effect_step 0x100001095 0x4d (by decide) 0xd0 (by decide) 0x51eb851f)
    (imul_r64_r64_imm32_effect_exact 0x100001095 0x4d (by decide) 0xd0 (by decide) 0x51eb851f)

theorem pinned1095 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1095 wide).off (op1095 wide).raw := by
  change Slice image 0x1095 [0x4D, 0x69, 0xD0, 0x1F, 0x85, 0xEB, 0x51]
  exact sectionAt (by decide +kernel)

noncomputable def op109c (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x109c [0x4D, 0x89, 0xD1]
    (mov_r64_r64_effect_step 0x10000109c 0x4d 0xd1 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x10000109c 0x4d 0xd1 (by decide) (by decide))

theorem pinned109c (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op109c wide).off (op109c wide).raw := by
  change Slice image 0x109c [0x4D, 0x89, 0xD1]
  exact sectionAt (by decide +kernel)

noncomputable def op109f (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x109f [0x49, 0xC1, 0xE9, 0x25]
    (shr_r64_imm8_effect_step 0x10000109f 0x49 0xe9 0x25 (by decide) (by decide) (by decide))
    (shr_r64_imm8_effect_exact 0x10000109f 0x49 0xe9 0x25 (by decide) (by decide) (by decide))

theorem pinned109f (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op109f wide).off (op109f wide).raw := by
  change Slice image 0x109f [0x49, 0xC1, 0xE9, 0x25]
  exact sectionAt (by decide +kernel)

noncomputable def op10a3 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x10a3 [0x45, 0x6B, 0xC9, 0x64]
    (imul_r32_r32_imm8_rex_effect_step 0x1000010a3 0x45 (by decide) 0xc9 (by decide) 0x64)
    (imul_r32_r32_imm8_rex_effect_exact 0x1000010a3 0x45 (by decide) 0xc9 (by decide) 0x64)

theorem pinned10a3 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op10a3 wide).off (op10a3 wide).raw := by
  change Slice image 0x10a3 [0x45, 0x6B, 0xC9, 0x64]
  exact sectionAt (by decide +kernel)

noncomputable def op10a7 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x10a7 [0x41, 0xBB, 0xB2, 0x07, 0x00, 0x00]
    (mov_r32_imm32_rex_effect_step 0x1000010a7 0x41 0xbb (by decide) (by decide) 0x7b2)
    (mov_r32_imm32_rex_effect_exact 0x1000010a7 0x41 0xbb (by decide) (by decide) 0x7b2)

theorem pinned10a7 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op10a7 wide).off (op10a7 wide).raw := by
  change Slice image 0x10a7 [0x41, 0xBB, 0xB2, 0x07, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op10ad (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x10ad [0x45, 0x29, 0xCB]
    (sub_r32_r32_rex_effect_step 0x1000010ad 0x45 0xcb (by decide) (by decide))
    (sub_r32_r32_rex_effect_exact 0x1000010ad 0x45 0xcb (by decide) (by decide))

theorem pinned10ad (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op10ad wide).off (op10ad wide).raw := by
  change Slice image 0x10ad [0x45, 0x29, 0xCB]
  exact sectionAt (by decide +kernel)

noncomputable def op10b0 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x10b0 [0x41, 0x01, 0xD3]
    (add_r32_r32_rex_effect_step 0x1000010b0 0x41 0xd3 (by decide) (by decide))
    (add_r32_r32_rex_effect_exact 0x1000010b0 0x41 0xd3 (by decide) (by decide))

theorem pinned10b0 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op10b0 wide).off (op10b0 wide).raw := by
  change Slice image 0x10b0 [0x41, 0x01, 0xD3]
  exact sectionAt (by decide +kernel)

noncomputable def op10b3 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x10b3 [0x41, 0x81, 0xFB, 0xB2, 0x07, 0x00, 0x00]
    (cmp_r32_imm32_rex_effect_step 0x1000010b3 0x41 0xfb 0x7b2 (by decide) (by decide) (by decide))
    (cmp_r32_imm32_rex_effect_exact 0x1000010b3 0x41 0xfb 0x7b2 (by decide) (by decide) (by decide))

theorem pinned10b3 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op10b3 wide).off (op10b3 wide).raw := by
  change Slice image 0x10b3 [0x41, 0x81, 0xFB, 0xB2, 0x07, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op10ba (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x10ba [0x41, 0x0F, 0x95, 0xC1]
    (StepEffect.atFlags fun c => (setcc_r8_rex_effect_step 0x1000010ba 5 0x41 (by decide) 0xc1 (by decide) c))
    (StepExact.atFlags fun c => (setcc_r8_rex_effect_exact 0x1000010ba 5 0x41 (by decide) 0xc1 (by decide) c))

theorem pinned10ba (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op10ba wide).off (op10ba wide).raw := by
  change Slice image 0x10ba [0x41, 0x0F, 0x95, 0xC1]
  exact sectionAt (by decide +kernel)

noncomputable def op10be [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x10be [0x74, 0x0F]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000010be)
      (jcc_rel8_effect_step 0x1000010be 4 0xf) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000010be)
      (jcc_rel8_effect_exact 0x1000010be 4 0xf) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned10be [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op10be wide).off (op10be wide).raw := by
  change Slice image 0x10be [0x74, 0x0F]
  exact sectionAt (by decide +kernel)

noncomputable def op10c0 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x10c0 [0x41, 0xBA, 0xFF, 0xFF, 0xFF, 0xFF]
    (mov_r32_imm32_rex_effect_step 0x1000010c0 0x41 0xba (by decide) (by decide) 0xffffffff)
    (mov_r32_imm32_rex_effect_exact 0x1000010c0 0x41 0xba (by decide) (by decide) 0xffffffff)

theorem pinned10c0 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op10c0 wide).off (op10c0 wide).raw := by
  change Slice image 0x10c0 [0x41, 0xBA, 0xFF, 0xFF, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op10c6 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x10c6 [0x3D, 0x6E, 0x01, 0x00, 0x00]
    (cmp_eax_imm32_effect_step 0x1000010c6 0x16e)
    (cmp_eax_imm32_effect_exact 0x1000010c6 0x16e)

theorem pinned10c6 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op10c6 wide).off (op10c6 wide).raw := by
  change Slice image 0x10c6 [0x3D, 0x6E, 0x01, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op10cb [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x10cb [0x7D, 0x33]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000010cb)
      (jcc_rel8_effect_step 0x1000010cb 13 0x33) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000010cb)
      (jcc_rel8_effect_exact 0x1000010cb 13 0x33) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned10cb [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op10cb wide).off (op10cb wide).raw := by
  change Slice image 0x10cb [0x7D, 0x33]
  exact sectionAt (by decide +kernel)

noncomputable def op10cd [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x10cd [0xEB, 0x58]
    (jmp_rel8_effect_step_data 0x1000010cd 0x58 (Nat.lt_of_lt_of_le (by decide) wide))
    (jmp_rel8_effect_exact_data 0x1000010cd 0x58 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned10cd [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op10cd wide).off (op10cd wide).raw := by
  change Slice image 0x10cd [0xEB, 0x58]
  exact sectionAt (by decide +kernel)

noncomputable def op10cf (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x10cf [0x49, 0xC1, 0xEA, 0x27]
    (shr_r64_imm8_effect_step 0x1000010cf 0x49 0xea 0x27 (by decide) (by decide) (by decide))
    (shr_r64_imm8_effect_exact 0x1000010cf 0x49 0xea 0x27 (by decide) (by decide) (by decide))

theorem pinned10cf (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op10cf wide).off (op10cf wide).raw := by
  change Slice image 0x10cf [0x49, 0xC1, 0xEA, 0x27]
  exact sectionAt (by decide +kernel)

noncomputable def op10d3 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x10d3 [0x45, 0x69, 0xD2, 0x90, 0x01, 0x00, 0x00]
    (imul_r32_r32_imm32_rex_effect_step 0x1000010d3 0x45 (by decide) 0xd2 (by decide) 0x190)
    (imul_r32_r32_imm32_rex_effect_exact 0x1000010d3 0x45 (by decide) 0xd2 (by decide) 0x190)

theorem pinned10d3 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op10d3 wide).off (op10d3 wide).raw := by
  change Slice image 0x10d3 [0x45, 0x69, 0xD2, 0x90, 0x01, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op10da (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x10da [0x41, 0x01, 0xFA]
    (add_r32_r32_rex_effect_step 0x1000010da 0x41 0xfa (by decide) (by decide))
    (add_r32_r32_rex_effect_exact 0x1000010da 0x41 0xfa (by decide) (by decide))

theorem pinned10da (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op10da wide).off (op10da wide).raw := by
  change Slice image 0x10da [0x41, 0x01, 0xFA]
  exact sectionAt (by decide +kernel)

noncomputable def op10dd (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x10dd [0x41, 0x83, 0xFA, 0x01]
    (cmp_r32_imm8_rex_effect_step 0x1000010dd 0x41 0xfa 0x1 (by decide) (by decide) (by decide))
    (cmp_r32_imm8_rex_effect_exact 0x1000010dd 0x41 0xfa 0x1 (by decide) (by decide) (by decide))

theorem pinned10dd (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op10dd wide).off (op10dd wide).raw := by
  change Slice image 0x10dd [0x41, 0x83, 0xFA, 0x01]
  exact sectionAt (by decide +kernel)

noncomputable def op10e1 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x10e1 [0x41, 0xBB, 0x00, 0x00, 0x00, 0x00]
    (mov_r32_imm32_rex_effect_step 0x1000010e1 0x41 0xbb (by decide) (by decide) 0x0)
    (mov_r32_imm32_rex_effect_exact 0x1000010e1 0x41 0xbb (by decide) (by decide) 0x0)

theorem pinned10e1 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op10e1 wide).off (op10e1 wide).raw := by
  change Slice image 0x10e1 [0x41, 0xBB, 0x00, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op10e7 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x10e7 [0x41, 0x81, 0xD3, 0x6D, 0x01, 0x00, 0x00]
    (StepEffect.atFlags fun c => (adc_r32_imm32_rex_effect_step 0x1000010e7 0x41 0xd3 0x16d c (by decide) (by decide) (by decide)))
    (StepExact.atFlags fun c => (adc_r32_imm32_rex_effect_exact 0x1000010e7 0x41 0xd3 0x16d c (by decide) (by decide) (by decide)))

theorem pinned10e7 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op10e7 wide).off (op10e7 wide).raw := by
  change Slice image 0x10e7 [0x41, 0x81, 0xD3, 0x6D, 0x01, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op10ee (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x10ee [0x44, 0x39, 0xD8]
    (cmp_r32_r32_rex_effect_step 0x1000010ee 0x44 0xd8 (by decide) (by decide))
    (cmp_r32_r32_rex_effect_exact 0x1000010ee 0x44 0xd8 (by decide) (by decide))

theorem pinned10ee (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op10ee wide).off (op10ee wide).raw := by
  change Slice image 0x10ee [0x44, 0x39, 0xD8]
  exact sectionAt (by decide +kernel)

noncomputable def op10f1 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x10f1 [0x7C, 0x34]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000010f1)
      (jcc_rel8_effect_step 0x1000010f1 12 0x34) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000010f1)
      (jcc_rel8_effect_exact 0x1000010f1 12 0x34) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned10f1 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op10f1 wide).off (op10f1 wide).raw := by
  change Slice image 0x10f1 [0x7C, 0x34]
  exact sectionAt (by decide +kernel)

noncomputable def op10f3 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x10f3 [0x41, 0x83, 0xFA, 0x01]
    (cmp_r32_imm8_rex_effect_step 0x1000010f3 0x41 0xfa 0x1 (by decide) (by decide) (by decide))
    (cmp_r32_imm8_rex_effect_exact 0x1000010f3 0x41 0xfa 0x1 (by decide) (by decide) (by decide))

theorem pinned10f3 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op10f3 wide).off (op10f3 wide).raw := by
  change Slice image 0x10f3 [0x41, 0x83, 0xFA, 0x01]
  exact sectionAt (by decide +kernel)

noncomputable def op10f7 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x10f7 [0x41, 0xBA, 0x00, 0x00, 0x00, 0x00]
    (mov_r32_imm32_rex_effect_step 0x1000010f7 0x41 0xba (by decide) (by decide) 0x0)
    (mov_r32_imm32_rex_effect_exact 0x1000010f7 0x41 0xba (by decide) (by decide) 0x0)

theorem pinned10f7 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op10f7 wide).off (op10f7 wide).raw := by
  change Slice image 0x10f7 [0x41, 0xBA, 0x00, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op10fd (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x10fd [0x45, 0x19, 0xD2]
    (StepEffect.atFlags fun c => (sbb_r32_r32_rex_effect_step 0x1000010fd 0x45 0xd2 c (by decide) (by decide)))
    (StepExact.atFlags fun c => (sbb_r32_r32_rex_effect_exact 0x1000010fd 0x45 0xd2 c (by decide) (by decide)))

theorem pinned10fd (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op10fd wide).off (op10fd wide).raw := by
  change Slice image 0x10fd [0x45, 0x19, 0xD2]
  exact sectionAt (by decide +kernel)

noncomputable def op1100 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1100 [0x44, 0x01, 0xD0]
    (add_r32_r32_rex_effect_step 0x100001100 0x44 0xd0 (by decide) (by decide))
    (add_r32_r32_rex_effect_exact 0x100001100 0x44 0xd0 (by decide) (by decide))

theorem pinned1100 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1100 wide).off (op1100 wide).raw := by
  change Slice image 0x1100 [0x44, 0x01, 0xD0]
  exact sectionAt (by decide +kernel)

noncomputable def op1103 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1103 [0x05, 0x93, 0xFE, 0xFF, 0xFF]
    (add_eax_imm32_effect_step 0x100001103 0xfffffe93)
    (add_eax_imm32_effect_exact 0x100001103 0xfffffe93)

theorem pinned1103 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1103 wide).off (op1103 wide).raw := by
  change Slice image 0x1103 [0x05, 0x93, 0xFE, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op1108 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1108 [0xFF, 0xC2]
    (inc_r32_effect_step 0x100001108 0xc2 (by decide) (by decide))
    (inc_r32_effect_exact 0x100001108 0xc2 (by decide) (by decide))

theorem pinned1108 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1108 wide).off (op1108 wide).raw := by
  change Slice image 0x1108 [0xFF, 0xC2]
  exact sectionAt (by decide +kernel)

noncomputable def op110a (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x110a [0xFF, 0xCF]
    (dec_r32_effect_step 0x10000110a 0xcf (by decide) (by decide))
    (dec_r32_effect_exact 0x10000110a 0xcf (by decide) (by decide))

theorem pinned110a (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op110a wide).off (op110a wide).raw := by
  change Slice image 0x110a [0xFF, 0xCF]
  exact sectionAt (by decide +kernel)

noncomputable def op110c [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x110c [0xE9, 0x70, 0xFF, 0xFF, 0xFF]
    (jmp_rel32_effect_step_data 0x10000110c 0xffffff70 (Nat.lt_of_lt_of_le (by decide) wide))
    (jmp_rel32_effect_exact_data 0x10000110c 0xffffff70 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned110c [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op110c wide).off (op110c wide).raw := by
  change Slice image 0x110c [0xE9, 0x70, 0xFF, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op1111 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1111 [0x4D, 0x69, 0xC8, 0x1F, 0x85, 0xEB, 0x51]
    (imul_r64_r64_imm32_effect_step 0x100001111 0x4d (by decide) 0xc8 (by decide) 0x51eb851f)
    (imul_r64_r64_imm32_effect_exact 0x100001111 0x4d (by decide) 0xc8 (by decide) 0x51eb851f)

theorem pinned1111 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1111 wide).off (op1111 wide).raw := by
  change Slice image 0x1111 [0x4D, 0x69, 0xC8, 0x1F, 0x85, 0xEB, 0x51]
  exact sectionAt (by decide +kernel)

noncomputable def op1118 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1118 [0x49, 0xC1, 0xE9, 0x25]
    (shr_r64_imm8_effect_step 0x100001118 0x49 0xe9 0x25 (by decide) (by decide) (by decide))
    (shr_r64_imm8_effect_exact 0x100001118 0x49 0xe9 0x25 (by decide) (by decide) (by decide))

theorem pinned1118 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1118 wide).off (op1118 wide).raw := by
  change Slice image 0x1118 [0x49, 0xC1, 0xE9, 0x25]
  exact sectionAt (by decide +kernel)

noncomputable def op111c (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x111c [0x45, 0x6B, 0xC9, 0x64]
    (imul_r32_r32_imm8_rex_effect_step 0x10000111c 0x45 (by decide) 0xc9 (by decide) 0x64)
    (imul_r32_r32_imm8_rex_effect_exact 0x10000111c 0x45 (by decide) 0xc9 (by decide) 0x64)

theorem pinned111c (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op111c wide).off (op111c wide).raw := by
  change Slice image 0x111c [0x45, 0x6B, 0xC9, 0x64]
  exact sectionAt (by decide +kernel)

noncomputable def op1120 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1120 [0x44, 0x39, 0xCA]
    (cmp_r32_r32_rex_effect_step 0x100001120 0x44 0xca (by decide) (by decide))
    (cmp_r32_r32_rex_effect_exact 0x100001120 0x44 0xca (by decide) (by decide))

theorem pinned1120 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1120 wide).off (op1120 wide).raw := by
  change Slice image 0x1120 [0x44, 0x39, 0xCA]
  exact sectionAt (by decide +kernel)

noncomputable def op1123 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1123 [0x41, 0x0F, 0x95, 0xC1]
    (StepEffect.atFlags fun c => (setcc_r8_rex_effect_step 0x100001123 5 0x41 (by decide) 0xc1 (by decide) c))
    (StepExact.atFlags fun c => (setcc_r8_rex_effect_exact 0x100001123 5 0x41 (by decide) 0xc1 (by decide) c))

theorem pinned1123 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1123 wide).off (op1123 wide).raw := by
  change Slice image 0x1123 [0x41, 0x0F, 0x95, 0xC1]
  exact sectionAt (by decide +kernel)

noncomputable def op1127 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1127 [0x55]
    (push_r64_effect_step_data 0x100001127 0x55 (by decide))
    (push_r64_effect_exact_data 0x100001127 0x55 (by decide))

theorem pinned1127 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1127 wide).off (op1127 wide).raw := by
  change Slice image 0x1127 [0x55]
  exact sectionAt (by decide +kernel)

noncomputable def op1128 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1128 [0x48, 0x89, 0xE5]
    (mov_r64_r64_effect_step 0x100001128 0x48 0xe5 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001128 0x48 0xe5 (by decide) (by decide))

theorem pinned1128 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1128 wide).off (op1128 wide).raw := by
  change Slice image 0x1128 [0x48, 0x89, 0xE5]
  exact sectionAt (by decide +kernel)

noncomputable def op112b [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x112b [0x53]
    (push_r64_effect_step_data 0x10000112b 0x53 (by decide))
    (push_r64_effect_exact_data 0x10000112b 0x53 (by decide))

theorem pinned112b [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op112b wide).off (op112b wide).raw := by
  change Slice image 0x112b [0x53]
  exact sectionAt (by decide +kernel)

noncomputable def op112c [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x112c [0x89, 0x46, 0x1C]
    (mov_m32_r32_low_effect_step_data 0x10000112c 0 (.base 6 (.d8 0x1c)) (by decide) (by decide) (by decide))
    (mov_m32_r32_low_effect_exact_data 0x10000112c 0 (.base 6 (.d8 0x1c)) (by decide) (by decide) (by decide))

theorem pinned112c [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op112c wide).off (op112c wide).raw := by
  change Slice image 0x112c [0x89, 0x46, 0x1C]
  exact sectionAt (by decide +kernel)

noncomputable def op112f (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x112f [0x4D, 0x69, 0xC0, 0x1F, 0x85, 0xEB, 0x51]
    (imul_r64_r64_imm32_effect_step 0x10000112f 0x4d (by decide) 0xc0 (by decide) 0x51eb851f)
    (imul_r64_r64_imm32_effect_exact 0x10000112f 0x4d (by decide) 0xc0 (by decide) 0x51eb851f)

theorem pinned112f (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op112f wide).off (op112f wide).raw := by
  change Slice image 0x112f [0x4D, 0x69, 0xC0, 0x1F, 0x85, 0xEB, 0x51]
  exact sectionAt (by decide +kernel)

noncomputable def op1136 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1136 [0x49, 0xC1, 0xE8, 0x27]
    (shr_r64_imm8_effect_step 0x100001136 0x49 0xe8 0x27 (by decide) (by decide) (by decide))
    (shr_r64_imm8_effect_exact 0x100001136 0x49 0xe8 0x27 (by decide) (by decide) (by decide))

theorem pinned1136 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1136 wide).off (op1136 wide).raw := by
  change Slice image 0x1136 [0x49, 0xC1, 0xE8, 0x27]
  exact sectionAt (by decide +kernel)

noncomputable def op113a (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x113a [0x45, 0x69, 0xC0, 0x90, 0x01, 0x00, 0x00]
    (imul_r32_r32_imm32_rex_effect_step 0x10000113a 0x45 (by decide) 0xc0 (by decide) 0x190)
    (imul_r32_r32_imm32_rex_effect_exact 0x10000113a 0x45 (by decide) 0xc0 (by decide) 0x190)

theorem pinned113a (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op113a wide).off (op113a wide).raw := by
  change Slice image 0x113a [0x45, 0x69, 0xC0, 0x90, 0x01, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1141 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1141 [0x44, 0x01, 0xC7]
    (add_r32_r32_rex_effect_step 0x100001141 0x44 0xc7 (by decide) (by decide))
    (add_r32_r32_rex_effect_exact 0x100001141 0x44 0xc7 (by decide) (by decide))

theorem pinned1141 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1141 wide).off (op1141 wide).raw := by
  change Slice image 0x1141 [0x44, 0x01, 0xC7]
  exact sectionAt (by decide +kernel)

noncomputable def op1144 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1144 [0x41, 0x0F, 0x94, 0xC2]
    (StepEffect.atFlags fun c => (setcc_r8_rex_effect_step 0x100001144 4 0x41 (by decide) 0xc2 (by decide) c))
    (StepExact.atFlags fun c => (setcc_r8_rex_effect_exact 0x100001144 4 0x41 (by decide) 0xc2 (by decide) c))

theorem pinned1144 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1144 wide).off (op1144 wide).raw := by
  change Slice image 0x1144 [0x41, 0x0F, 0x94, 0xC2]
  exact sectionAt (by decide +kernel)

noncomputable def op1148 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1148 [0x45, 0x08, 0xCA]
    (or_r8_r8_rex_effect_step 0x100001148 0x45 0xca (by decide) (by decide))
    (or_r8_r8_rex_effect_exact 0x100001148 0x45 0xca (by decide) (by decide))

theorem pinned1148 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1148 wide).off (op1148 wide).raw := by
  change Slice image 0x1148 [0x45, 0x08, 0xCA]
  exact sectionAt (by decide +kernel)

noncomputable def op114b (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x114b [0x48, 0xC7, 0xC7, 0xFF, 0xFF, 0xFF, 0xFF]
    (mov_r64_imm32_effect_step 0x10000114b 0x48 0xc7 (by decide) (by decide) (by decide) 0xffffffff)
    (mov_r64_imm32_effect_exact 0x10000114b 0x48 0xc7 (by decide) (by decide) (by decide) 0xffffffff)

theorem pinned114b (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op114b wide).off (op114b wide).raw := by
  change Slice image 0x114b [0x48, 0xC7, 0xC7, 0xFF, 0xFF, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op1152 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1152 [0x4C, 0x8D, 0x0D, 0x8D, 0x67, 0x02, 0x00]
    (lea_r64_effect_step 0x100001152 0x4c (by decide) 1 (.rip 0x2678d) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001152 0x4c (by decide) 1 (.rip 0x2678d) (by decide) (by decide) (by decide))

theorem pinned1152 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1152 wide).off (op1152 wide).raw := by
  change Slice image 0x1152 [0x4C, 0x8D, 0x0D, 0x8D, 0x67, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1159 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1159 [0x41, 0x89, 0xC0]
    (mov_r32_r32_rex_effect_step 0x100001159 0x41 0xc0 (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x100001159 0x41 0xc0 (by decide) (by decide))

theorem pinned1159 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1159 wide).off (op1159 wide).raw := by
  change Slice image 0x1159 [0x41, 0x89, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op115c (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x115c [0x48, 0x83, 0xFF, 0x0B]
    (cmp_r64_imm8_effect_step 0x10000115c 0x48 0xff 0xb (by decide) (by decide) (by decide))
    (cmp_r64_imm8_effect_exact 0x10000115c 0x48 0xff 0xb (by decide) (by decide) (by decide))

theorem pinned115c (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op115c wide).off (op115c wide).raw := by
  change Slice image 0x115c [0x48, 0x83, 0xFF, 0x0B]
  exact sectionAt (by decide +kernel)

noncomputable def op1160 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1160 [0x74, 0x29]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001160)
      (jcc_rel8_effect_step 0x100001160 4 0x29) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001160)
      (jcc_rel8_effect_exact 0x100001160 4 0x29) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned1160 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1160 wide).off (op1160 wide).raw := by
  change Slice image 0x1160 [0x74, 0x29]
  exact sectionAt (by decide +kernel)

noncomputable def op1162 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1162 [0xF6, 0xC2, 0x03]
    (test_r8_imm8_low_effect_step 0x100001162 0xc2 0x3 (by decide) (by decide) (by decide))
    (test_r8_imm8_low_effect_exact 0x100001162 0xc2 0x3 (by decide) (by decide) (by decide))

theorem pinned1162 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1162 wide).off (op1162 wide).raw := by
  change Slice image 0x1162 [0xF6, 0xC2, 0x03]
  exact sectionAt (by decide +kernel)

noncomputable def op1165 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1165 [0x0F, 0x94, 0xC0]
    (StepEffect.atFlags fun c => (setcc_r8_effect_step 0x100001165 4 0xc0 (by decide) (by decide) c))
    (StepExact.atFlags fun c => (setcc_r8_effect_exact 0x100001165 4 0xc0 (by decide) (by decide) c))

theorem pinned1165 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1165 wide).off (op1165 wide).raw := by
  change Slice image 0x1165 [0x0F, 0x94, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op1168 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1168 [0x46, 0x0F, 0xB6, 0x5C, 0x0F, 0x01]
    (movzx_r32_m8_rex_effect_step_data 0x100001168 0x46 (by decide) 3 (.sib 7 (some 9) 0 (.d8 0x1)) (by decide) (by decide) (by decide))
    (movzx_r32_m8_rex_effect_exact_data 0x100001168 0x46 (by decide) 3 (.sib 7 (some 9) 0 (.d8 0x1)) (by decide) (by decide) (by decide))

theorem pinned1168 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1168 wide).off (op1168 wide).raw := by
  change Slice image 0x1168 [0x46, 0x0F, 0xB6, 0x5C, 0x0F, 0x01]
  exact sectionAt (by decide +kernel)

noncomputable def op116e (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x116e [0x48, 0x85, 0xFF]
    (test_r64_r64_effect_step 0x10000116e 0x48 0xff (by decide) (by decide))
    (test_r64_r64_effect_exact 0x10000116e 0x48 0xff (by decide) (by decide))

theorem pinned116e (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op116e wide).off (op116e wide).raw := by
  change Slice image 0x116e [0x48, 0x85, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op1171 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1171 [0x0F, 0x94, 0xC3]
    (StepEffect.atFlags fun c => (setcc_r8_effect_step 0x100001171 4 0xc3 (by decide) (by decide) c))
    (StepExact.atFlags fun c => (setcc_r8_effect_exact 0x100001171 4 0xc3 (by decide) (by decide) c))

theorem pinned1171 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1171 wide).off (op1171 wide).raw := by
  change Slice image 0x1171 [0x0F, 0x94, 0xC3]
  exact sectionAt (by decide +kernel)

noncomputable def op1174 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1174 [0x44, 0x20, 0xD3]
    (and_r8_r8_rex_effect_step 0x100001174 0x44 0xd3 (by decide) (by decide))
    (and_r8_r8_rex_effect_exact 0x100001174 0x44 0xd3 (by decide) (by decide))

theorem pinned1174 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1174 wide).off (op1174 wide).raw := by
  change Slice image 0x1174 [0x44, 0x20, 0xD3]
  exact sectionAt (by decide +kernel)

noncomputable def op1177 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1177 [0x20, 0xC3]
    (and_r8_r8_effect_step 0x100001177 0xc3 (by decide) (by decide) (by decide))
    (and_r8_r8_effect_exact 0x100001177 0xc3 (by decide) (by decide) (by decide))

theorem pinned1177 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1177 wide).off (op1177 wide).raw := by
  change Slice image 0x1177 [0x20, 0xC3]
  exact sectionAt (by decide +kernel)

noncomputable def op1179 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1179 [0x0F, 0xB6, 0xDB]
    (movzx_r32_r8_effect_step 0x100001179 0xdb (by decide) (by decide))
    (movzx_r32_r8_effect_exact 0x100001179 0xdb (by decide) (by decide))

theorem pinned1179 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1179 wide).off (op1179 wide).raw := by
  change Slice image 0x1179 [0x0F, 0xB6, 0xDB]
  exact sectionAt (by decide +kernel)

noncomputable def op117c (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x117c [0x44, 0x01, 0xDB]
    (add_r32_r32_rex_effect_step 0x10000117c 0x44 0xdb (by decide) (by decide))
    (add_r32_r32_rex_effect_exact 0x10000117c 0x44 0xdb (by decide) (by decide))

theorem pinned117c (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op117c wide).off (op117c wide).raw := by
  change Slice image 0x117c [0x44, 0x01, 0xDB]
  exact sectionAt (by decide +kernel)

noncomputable def op117f (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x117f [0x48, 0xFF, 0xC7]
    (inc_r64_effect_step 0x10000117f 0x48 0xc7 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x10000117f 0x48 0xc7 (by decide) (by decide) (by decide))

theorem pinned117f (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op117f wide).off (op117f wide).raw := by
  change Slice image 0x117f [0x48, 0xFF, 0xC7]
  exact sectionAt (by decide +kernel)

noncomputable def op1182 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1182 [0x44, 0x89, 0xC0]
    (mov_r32_r32_rex_effect_step 0x100001182 0x44 0xc0 (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x100001182 0x44 0xc0 (by decide) (by decide))

theorem pinned1182 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1182 wide).off (op1182 wide).raw := by
  change Slice image 0x1182 [0x44, 0x89, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op1185 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1185 [0x29, 0xD8]
    (sub_r32_r32_effect_step 0x100001185 0xd8 (by decide))
    (sub_r32_r32_effect_exact 0x100001185 0xd8 (by decide))

theorem pinned1185 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1185 wide).off (op1185 wide).raw := by
  change Slice image 0x1185 [0x29, 0xD8]
  exact sectionAt (by decide +kernel)

noncomputable def op1187 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1187 [0x7D, 0xD0]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001187)
      (jcc_rel8_effect_step 0x100001187 13 0xd0) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001187)
      (jcc_rel8_effect_exact 0x100001187 13 0xd0) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned1187 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1187 wide).off (op1187 wide).raw := by
  change Slice image 0x1187 [0x7D, 0xD0]
  exact sectionAt (by decide +kernel)

noncomputable def op1189 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1189 [0xEB, 0x05]
    (jmp_rel8_effect_step_data 0x100001189 0x5 (Nat.lt_of_lt_of_le (by decide) wide))
    (jmp_rel8_effect_exact_data 0x100001189 0x5 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned1189 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1189 wide).off (op1189 wide).raw := by
  change Slice image 0x1189 [0xEB, 0x05]
  exact sectionAt (by decide +kernel)

noncomputable def op118b (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x118b [0xBF, 0x0C, 0x00, 0x00, 0x00]
    (mov_r32_imm32_effect_step 0x10000118b 0xbf (by decide) 0xc)
    (mov_r32_imm32_effect_exact 0x10000118b 0xbf (by decide) 0xc)

theorem pinned118b (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op118b wide).off (op118b wide).raw := by
  change Slice image 0x118b [0xBF, 0x0C, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1190 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1190 [0x81, 0xC2, 0x94, 0xF8, 0xFF, 0xFF]
    (add_r32_imm32_effect_step 0x100001190 0xc2 0xfffff894 (by decide) (by decide))
    (add_r32_imm32_effect_exact 0x100001190 0xc2 0xfffff894 (by decide) (by decide))

theorem pinned1190 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1190 wide).off (op1190 wide).raw := by
  change Slice image 0x1190 [0x81, 0xC2, 0x94, 0xF8, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op1196 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1196 [0x89, 0x56, 0x14]
    (mov_m32_r32_low_effect_step_data 0x100001196 2 (.base 6 (.d8 0x14)) (by decide) (by decide) (by decide))
    (mov_m32_r32_low_effect_exact_data 0x100001196 2 (.base 6 (.d8 0x14)) (by decide) (by decide) (by decide))

theorem pinned1196 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1196 wide).off (op1196 wide).raw := by
  change Slice image 0x1196 [0x89, 0x56, 0x14]
  exact sectionAt (by decide +kernel)

noncomputable def op1199 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1199 [0x89, 0x7E, 0x10]
    (mov_m32_r32_low_effect_step_data 0x100001199 7 (.base 6 (.d8 0x10)) (by decide) (by decide) (by decide))
    (mov_m32_r32_low_effect_exact_data 0x100001199 7 (.base 6 (.d8 0x10)) (by decide) (by decide) (by decide))

theorem pinned1199 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1199 wide).off (op1199 wide).raw := by
  change Slice image 0x1199 [0x89, 0x7E, 0x10]
  exact sectionAt (by decide +kernel)

noncomputable def op119c (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x119c [0x41, 0xFF, 0xC0]
    (inc_r32_rex_effect_step 0x10000119c 0x41 0xc0 (by decide) (by decide) (by decide))
    (inc_r32_rex_effect_exact 0x10000119c 0x41 0xc0 (by decide) (by decide) (by decide))

theorem pinned119c (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op119c wide).off (op119c wide).raw := by
  change Slice image 0x119c [0x41, 0xFF, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op119f (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x119f [0x48, 0x89, 0xC8]
    (mov_r64_r64_effect_step 0x10000119f 0x48 0xc8 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x10000119f 0x48 0xc8 (by decide) (by decide))

theorem pinned119f (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op119f wide).off (op119f wide).raw := by
  change Slice image 0x119f [0x48, 0x89, 0xC8]
  exact sectionAt (by decide +kernel)

noncomputable def op11a2 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x11a2 [0x48, 0xC1, 0xE8, 0x04]
    (shr_r64_imm8_effect_step 0x1000011a2 0x48 0xe8 0x4 (by decide) (by decide) (by decide))
    (shr_r64_imm8_effect_exact 0x1000011a2 0x48 0xe8 0x4 (by decide) (by decide) (by decide))

theorem pinned11a2 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op11a2 wide).off (op11a2 wide).raw := by
  change Slice image 0x11a2 [0x48, 0xC1, 0xE8, 0x04]
  exact sectionAt (by decide +kernel)

noncomputable def op11a6 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x11a6 [0x48, 0xBA, 0x81, 0x6F, 0x5E, 0x4D, 0x3C, 0x2B, 0x1A, 0x09]
    (mov_r64_imm64_effect_step 0x1000011a6 0x48 0xba (by decide) (by decide) 0x91a2b3c4d5e6f81)
    (mov_r64_imm64_effect_exact 0x1000011a6 0x48 0xba (by decide) (by decide) 0x91a2b3c4d5e6f81)

theorem pinned11a6 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op11a6 wide).off (op11a6 wide).raw := by
  change Slice image 0x11a6 [0x48, 0xBA, 0x81, 0x6F, 0x5E, 0x4D, 0x3C, 0x2B, 0x1A, 0x09]
  exact sectionAt (by decide +kernel)

noncomputable def op11b0 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x11b0 [0x48, 0xF7, 0xE2]
    (mul_r64_effect_step 0x1000011b0 0x48 0xe2 (by decide) (by decide) (by decide))
    (mul_r64_effect_exact 0x1000011b0 0x48 0xe2 (by decide) (by decide) (by decide))

theorem pinned11b0 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op11b0 wide).off (op11b0 wide).raw := by
  change Slice image 0x11b0 [0x48, 0xF7, 0xE2]
  exact sectionAt (by decide +kernel)

noncomputable def op11b3 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x11b3 [0x48, 0x89, 0xD7]
    (mov_r64_r64_effect_step 0x1000011b3 0x48 0xd7 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000011b3 0x48 0xd7 (by decide) (by decide))

theorem pinned11b3 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op11b3 wide).off (op11b3 wide).raw := by
  change Slice image 0x11b3 [0x48, 0x89, 0xD7]
  exact sectionAt (by decide +kernel)

noncomputable def op11b6 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x11b6 [0x44, 0x89, 0x46, 0x0C]
    (mov_m32_r32_effect_step_data 0x1000011b6 0x44 (by decide) 0 (.base 6 (.d8 0xc)) (by decide) (by decide) (by decide))
    (mov_m32_r32_effect_exact_data 0x1000011b6 0x44 (by decide) 0 (.base 6 (.d8 0xc)) (by decide) (by decide) (by decide))

theorem pinned11b6 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op11b6 wide).off (op11b6 wide).raw := by
  change Slice image 0x11b6 [0x44, 0x89, 0x46, 0x0C]
  exact sectionAt (by decide +kernel)

noncomputable def op11ba (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x11ba [0x48, 0xC1, 0xEF, 0x03]
    (shr_r64_imm8_effect_step 0x1000011ba 0x48 0xef 0x3 (by decide) (by decide) (by decide))
    (shr_r64_imm8_effect_exact 0x1000011ba 0x48 0xef 0x3 (by decide) (by decide) (by decide))

theorem pinned11ba (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op11ba wide).off (op11ba wide).raw := by
  change Slice image 0x11ba [0x48, 0xC1, 0xEF, 0x03]
  exact sectionAt (by decide +kernel)

noncomputable def op11be (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x11be [0x48, 0xBA, 0xAB, 0xAA, 0xAA, 0xAA, 0xAA, 0xAA, 0xAA, 0x0A]
    (mov_r64_imm64_effect_step 0x1000011be 0x48 0xba (by decide) (by decide) 0xaaaaaaaaaaaaaab)
    (mov_r64_imm64_effect_exact 0x1000011be 0x48 0xba (by decide) (by decide) 0xaaaaaaaaaaaaaab)

theorem pinned11be (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op11be wide).off (op11be wide).raw := by
  change Slice image 0x11be [0x48, 0xBA, 0xAB, 0xAA, 0xAA, 0xAA, 0xAA, 0xAA, 0xAA, 0x0A]
  exact sectionAt (by decide +kernel)

noncomputable def op11c8 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x11c8 [0x48, 0x89, 0xF8]
    (mov_r64_r64_effect_step 0x1000011c8 0x48 0xf8 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000011c8 0x48 0xf8 (by decide) (by decide))

theorem pinned11c8 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op11c8 wide).off (op11c8 wide).raw := by
  change Slice image 0x11c8 [0x48, 0x89, 0xF8]
  exact sectionAt (by decide +kernel)

noncomputable def op11cb (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x11cb [0x48, 0xF7, 0xE2]
    (mul_r64_effect_step 0x1000011cb 0x48 0xe2 (by decide) (by decide) (by decide))
    (mul_r64_effect_exact 0x1000011cb 0x48 0xe2 (by decide) (by decide) (by decide))

theorem pinned11cb (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op11cb wide).off (op11cb wide).raw := by
  change Slice image 0x11cb [0x48, 0xF7, 0xE2]
  exact sectionAt (by decide +kernel)

noncomputable def op11ce (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x11ce [0xC1, 0xE2, 0x03]
    (shl_r32_imm8_effect_step 0x1000011ce 0xe2 0x3 (by decide) (by decide))
    (shl_r32_imm8_effect_exact 0x1000011ce 0xe2 0x3 (by decide) (by decide))

theorem pinned11ce (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op11ce wide).off (op11ce wide).raw := by
  change Slice image 0x11ce [0xC1, 0xE2, 0x03]
  exact sectionAt (by decide +kernel)

noncomputable def op11d1 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x11d1 [0x8D, 0x04, 0x52]
    (lea_r32_effect_step 0x1000011d1 0 (.sib 2 (some 2) 1 .none) (by decide) (by decide) (by decide))
    (lea_r32_effect_exact 0x1000011d1 0 (.sib 2 (some 2) 1 .none) (by decide) (by decide) (by decide))

theorem pinned11d1 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op11d1 wide).off (op11d1 wide).raw := by
  change Slice image 0x11d1 [0x8D, 0x04, 0x52]
  exact sectionAt (by decide +kernel)

noncomputable def op11d4 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x11d4 [0x29, 0xC7]
    (sub_r32_r32_effect_step 0x1000011d4 0xc7 (by decide))
    (sub_r32_r32_effect_exact 0x1000011d4 0xc7 (by decide))

theorem pinned11d4 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op11d4 wide).off (op11d4 wide).raw := by
  change Slice image 0x11d4 [0x29, 0xC7]
  exact sectionAt (by decide +kernel)

noncomputable def op11d6 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x11d6 [0x89, 0x7E, 0x08]
    (mov_m32_r32_low_effect_step_data 0x1000011d6 7 (.base 6 (.d8 0x8)) (by decide) (by decide) (by decide))
    (mov_m32_r32_low_effect_exact_data 0x1000011d6 7 (.base 6 (.d8 0x8)) (by decide) (by decide) (by decide))

theorem pinned11d6 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op11d6 wide).off (op11d6 wide).raw := by
  change Slice image 0x11d6 [0x89, 0x7E, 0x08]
  exact sectionAt (by decide +kernel)

noncomputable def op11d9 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x11d9 [0x48, 0xBA, 0x89, 0x88, 0x88, 0x88, 0x88, 0x88, 0x88, 0x88]
    (mov_r64_imm64_effect_step 0x1000011d9 0x48 0xba (by decide) (by decide) 0x8888888888888889)
    (mov_r64_imm64_effect_exact 0x1000011d9 0x48 0xba (by decide) (by decide) 0x8888888888888889)

theorem pinned11d9 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op11d9 wide).off (op11d9 wide).raw := by
  change Slice image 0x11d9 [0x48, 0xBA, 0x89, 0x88, 0x88, 0x88, 0x88, 0x88, 0x88, 0x88]
  exact sectionAt (by decide +kernel)

noncomputable def op11e3 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x11e3 [0x48, 0x89, 0xC8]
    (mov_r64_r64_effect_step 0x1000011e3 0x48 0xc8 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000011e3 0x48 0xc8 (by decide) (by decide))

theorem pinned11e3 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op11e3 wide).off (op11e3 wide).raw := by
  change Slice image 0x11e3 [0x48, 0x89, 0xC8]
  exact sectionAt (by decide +kernel)

noncomputable def op11e6 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x11e6 [0x48, 0xF7, 0xE2]
    (mul_r64_effect_step 0x1000011e6 0x48 0xe2 (by decide) (by decide) (by decide))
    (mul_r64_effect_exact 0x1000011e6 0x48 0xe2 (by decide) (by decide) (by decide))

theorem pinned11e6 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op11e6 wide).off (op11e6 wide).raw := by
  change Slice image 0x11e6 [0x48, 0xF7, 0xE2]
  exact sectionAt (by decide +kernel)

noncomputable def op11e9 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x11e9 [0x48, 0x89, 0xD7]
    (mov_r64_r64_effect_step 0x1000011e9 0x48 0xd7 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000011e9 0x48 0xd7 (by decide) (by decide))

theorem pinned11e9 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op11e9 wide).off (op11e9 wide).raw := by
  change Slice image 0x11e9 [0x48, 0x89, 0xD7]
  exact sectionAt (by decide +kernel)

noncomputable def op11ec (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x11ec [0x48, 0xC1, 0xEF, 0x05]
    (shr_r64_imm8_effect_step 0x1000011ec 0x48 0xef 0x5 (by decide) (by decide) (by decide))
    (shr_r64_imm8_effect_exact 0x1000011ec 0x48 0xef 0x5 (by decide) (by decide) (by decide))

theorem pinned11ec (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op11ec wide).off (op11ec wide).raw := by
  change Slice image 0x11ec [0x48, 0xC1, 0xEF, 0x05]
  exact sectionAt (by decide +kernel)

noncomputable def op11f0 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x11f0 [0x48, 0xBA, 0x89, 0x88, 0x88, 0x88, 0x88, 0x88, 0x88, 0x08]
    (mov_r64_imm64_effect_step 0x1000011f0 0x48 0xba (by decide) (by decide) 0x888888888888889)
    (mov_r64_imm64_effect_exact 0x1000011f0 0x48 0xba (by decide) (by decide) 0x888888888888889)

theorem pinned11f0 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op11f0 wide).off (op11f0 wide).raw := by
  change Slice image 0x11f0 [0x48, 0xBA, 0x89, 0x88, 0x88, 0x88, 0x88, 0x88, 0x88, 0x08]
  exact sectionAt (by decide +kernel)

noncomputable def op11fa (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x11fa [0x48, 0x89, 0xF8]
    (mov_r64_r64_effect_step 0x1000011fa 0x48 0xf8 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000011fa 0x48 0xf8 (by decide) (by decide))

theorem pinned11fa (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op11fa wide).off (op11fa wide).raw := by
  change Slice image 0x11fa [0x48, 0x89, 0xF8]
  exact sectionAt (by decide +kernel)

noncomputable def op11fd (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x11fd [0x48, 0xF7, 0xE2]
    (mul_r64_effect_step 0x1000011fd 0x48 0xe2 (by decide) (by decide) (by decide))
    (mul_r64_effect_exact 0x1000011fd 0x48 0xe2 (by decide) (by decide) (by decide))

theorem pinned11fd (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op11fd wide).off (op11fd wide).raw := by
  change Slice image 0x11fd [0x48, 0xF7, 0xE2]
  exact sectionAt (by decide +kernel)

noncomputable def op1200 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1200 [0x48, 0xD1, 0xEA]
    (shr_r64_one_effect_step 0x100001200 0x48 0xea (by decide) (by decide) (by decide))
    (shr_r64_one_effect_exact 0x100001200 0x48 0xea (by decide) (by decide) (by decide))

theorem pinned1200 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1200 wide).off (op1200 wide).raw := by
  change Slice image 0x1200 [0x48, 0xD1, 0xEA]
  exact sectionAt (by decide +kernel)

noncomputable def op1203 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1203 [0x6B, 0xC2, 0x3C]
    (imul_r32_r32_imm8_effect_step 0x100001203 0xc2 (by decide) 0x3c)
    (imul_r32_r32_imm8_effect_exact 0x100001203 0xc2 (by decide) 0x3c)

theorem pinned1203 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1203 wide).off (op1203 wide).raw := by
  change Slice image 0x1203 [0x6B, 0xC2, 0x3C]
  exact sectionAt (by decide +kernel)

noncomputable def op1206 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1206 [0x6B, 0xD7, 0x3C]
    (imul_r32_r32_imm8_effect_step 0x100001206 0xd7 (by decide) 0x3c)
    (imul_r32_r32_imm8_effect_exact 0x100001206 0xd7 (by decide) 0x3c)

theorem pinned1206 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1206 wide).off (op1206 wide).raw := by
  change Slice image 0x1206 [0x6B, 0xD7, 0x3C]
  exact sectionAt (by decide +kernel)

noncomputable def op1209 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1209 [0x29, 0xC7]
    (sub_r32_r32_effect_step 0x100001209 0xc7 (by decide))
    (sub_r32_r32_effect_exact 0x100001209 0xc7 (by decide))

theorem pinned1209 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1209 wide).off (op1209 wide).raw := by
  change Slice image 0x1209 [0x29, 0xC7]
  exact sectionAt (by decide +kernel)

noncomputable def op120b [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x120b [0x89, 0x7E, 0x04]
    (mov_m32_r32_low_effect_step_data 0x10000120b 7 (.base 6 (.d8 0x4)) (by decide) (by decide) (by decide))
    (mov_m32_r32_low_effect_exact_data 0x10000120b 7 (.base 6 (.d8 0x4)) (by decide) (by decide) (by decide))

theorem pinned120b [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op120b wide).off (op120b wide).raw := by
  change Slice image 0x120b [0x89, 0x7E, 0x04]
  exact sectionAt (by decide +kernel)

noncomputable def op120e (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x120e [0x29, 0xD1]
    (sub_r32_r32_effect_step 0x10000120e 0xd1 (by decide))
    (sub_r32_r32_effect_exact 0x10000120e 0xd1 (by decide))

theorem pinned120e (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op120e wide).off (op120e wide).raw := by
  change Slice image 0x120e [0x29, 0xD1]
  exact sectionAt (by decide +kernel)

noncomputable def op1210 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1210 [0x89, 0x0E]
    (mov_m32_r32_low_effect_step_data 0x100001210 1 (.base 6 .none) (by decide) (by decide) (by decide))
    (mov_m32_r32_low_effect_exact_data 0x100001210 1 (.base 6 .none) (by decide) (by decide) (by decide))

theorem pinned1210 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1210 wide).off (op1210 wide).raw := by
  change Slice image 0x1210 [0x89, 0x0E]
  exact sectionAt (by decide +kernel)

noncomputable def op1212 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1212 [0xC7, 0x46, 0x20, 0x00, 0x00, 0x00, 0x00]
    (mov_m32_imm32_effect_step_data 0x100001212 (.base 6 (.d8 0x20)) (by decide) (by decide) (by decide) 0x0)
    (mov_m32_imm32_effect_exact_data 0x100001212 (.base 6 (.d8 0x20)) (by decide) (by decide) (by decide) 0x0)

theorem pinned1212 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1212 wide).off (op1212 wide).raw := by
  change Slice image 0x1212 [0xC7, 0x46, 0x20, 0x00, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1219 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1219 [0x48, 0x89, 0xF0]
    (mov_r64_r64_effect_step 0x100001219 0x48 0xf0 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001219 0x48 0xf0 (by decide) (by decide))

theorem pinned1219 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1219 wide).off (op1219 wide).raw := by
  change Slice image 0x1219 [0x48, 0x89, 0xF0]
  exact sectionAt (by decide +kernel)

noncomputable def op121c [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x121c [0x5B]
    (pop_r64_effect_step_data 0x10000121c 0x5b (by decide) (by decide))
    (pop_r64_effect_exact_data 0x10000121c 0x5b (by decide))

theorem pinned121c [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op121c wide).off (op121c wide).raw := by
  change Slice image 0x121c [0x5B]
  exact sectionAt (by decide +kernel)

noncomputable def op121d [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x121d [0x5D]
    (pop_r64_effect_step_data 0x10000121d 0x5d (by decide) (by decide))
    (pop_r64_effect_exact_data 0x10000121d 0x5d (by decide))

theorem pinned121d [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op121d wide).off (op121d wide).raw := by
  change Slice image 0x121d [0x5D]
  exact sectionAt (by decide +kernel)

noncomputable def op121e [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x121e [0xC3]
    (ret_effect_step_data 0x10000121e)
    (ret_effect_exact_data 0x10000121e)

theorem pinned121e [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op121e wide).off (op121e wide).raw := by
  change Slice image 0x121e [0xC3]
  exact sectionAt (by decide +kernel)

noncomputable def op121f [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x121f [0x48, 0xC7, 0x01, 0x00, 0x00, 0x00, 0x00]
    (mov_m64_imm32_effect_step_data 0x10000121f 0x48 (by decide) (.base 1 .none) (by decide) (by decide) (by decide) 0x0)
    (mov_m64_imm32_effect_exact_data 0x10000121f 0x48 (by decide) (.base 1 .none) (by decide) (by decide) (by decide) 0x0)

theorem pinned121f [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op121f wide).off (op121f wide).raw := by
  change Slice image 0x121f [0x48, 0xC7, 0x01, 0x00, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1226 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1226 [0x48, 0x85, 0xD2]
    (test_r64_r64_effect_step 0x100001226 0x48 0xd2 (by decide) (by decide))
    (test_r64_r64_effect_exact 0x100001226 0x48 0xd2 (by decide) (by decide))

theorem pinned1226 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1226 wide).off (op1226 wide).raw := by
  change Slice image 0x1226 [0x48, 0x85, 0xD2]
  exact sectionAt (by decide +kernel)

noncomputable def op1229 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1229 [0x74, 0x4C]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001229)
      (jcc_rel8_effect_step 0x100001229 4 0x4c) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001229)
      (jcc_rel8_effect_exact 0x100001229 4 0x4c) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned1229 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1229 wide).off (op1229 wide).raw := by
  change Slice image 0x1229 [0x74, 0x4C]
  exact sectionAt (by decide +kernel)

noncomputable def op122b [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x122b [0x55]
    (push_r64_effect_step_data 0x10000122b 0x55 (by decide))
    (push_r64_effect_exact_data 0x10000122b 0x55 (by decide))

theorem pinned122b [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op122b wide).off (op122b wide).raw := by
  change Slice image 0x122b [0x55]
  exact sectionAt (by decide +kernel)

noncomputable def op122c (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x122c [0x48, 0x89, 0xE5]
    (mov_r64_r64_effect_step 0x10000122c 0x48 0xe5 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x10000122c 0x48 0xe5 (by decide) (by decide))

theorem pinned122c (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op122c wide).off (op122c wide).raw := by
  change Slice image 0x122c [0x48, 0x89, 0xE5]
  exact sectionAt (by decide +kernel)

noncomputable def op122f [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x122f [0x53]
    (push_r64_effect_step_data 0x10000122f 0x53 (by decide))
    (push_r64_effect_exact_data 0x10000122f 0x53 (by decide))

theorem pinned122f [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op122f wide).off (op122f wide).raw := by
  change Slice image 0x122f [0x53]
  exact sectionAt (by decide +kernel)

noncomputable def op1230 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1230 [0x50]
    (push_r64_effect_step_data 0x100001230 0x50 (by decide))
    (push_r64_effect_exact_data 0x100001230 0x50 (by decide))

theorem pinned1230 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1230 wide).off (op1230 wide).raw := by
  change Slice image 0x1230 [0x50]
  exact sectionAt (by decide +kernel)

noncomputable def op1231 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1231 [0x48, 0x89, 0xCB]
    (mov_r64_r64_effect_step 0x100001231 0x48 0xcb (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001231 0x48 0xcb (by decide) (by decide))

theorem pinned1231 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1231 wide).off (op1231 wide).raw := by
  change Slice image 0x1231 [0x48, 0x89, 0xCB]
  exact sectionAt (by decide +kernel)

noncomputable def op1234 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1234 [0x49, 0x89, 0xD0]
    (mov_r64_r64_effect_step 0x100001234 0x49 0xd0 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001234 0x49 0xd0 (by decide) (by decide))

theorem pinned1234 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1234 wide).off (op1234 wide).raw := by
  change Slice image 0x1234 [0x49, 0x89, 0xD0]
  exact sectionAt (by decide +kernel)

noncomputable def op1237 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1237 [0x49, 0x89, 0xF1]
    (mov_r64_r64_effect_step 0x100001237 0x49 0xf1 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001237 0x49 0xf1 (by decide) (by decide))

theorem pinned1237 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1237 wide).off (op1237 wide).raw := by
  change Slice image 0x1237 [0x49, 0x89, 0xF1]
  exact sectionAt (by decide +kernel)

noncomputable def op123a (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x123a [0x31, 0xFF]
    (xor_r32_r32_effect_step 0x10000123a 0xff (by decide))
    (xor_r32_r32_effect_exact 0x10000123a 0xff (by decide))

theorem pinned123a (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op123a wide).off (op123a wide).raw := by
  change Slice image 0x123a [0x31, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op123c (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x123c [0x41, 0xBA, 0x00, 0x10, 0x00, 0x00]
    (mov_r32_imm32_rex_effect_step 0x10000123c 0x41 0xba (by decide) (by decide) 0x1000)
    (mov_r32_imm32_rex_effect_exact 0x10000123c 0x41 0xba (by decide) (by decide) 0x1000)

theorem pinned123c (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op123c wide).off (op123c wide).raw := by
  change Slice image 0x123c [0x41, 0xBA, 0x00, 0x10, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1242 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1242 [0x4C, 0x89, 0xC6]
    (mov_r64_r64_effect_step 0x100001242 0x4c 0xc6 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001242 0x4c 0xc6 (by decide) (by decide))

theorem pinned1242 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1242 wide).off (op1242 wide).raw := by
  change Slice image 0x1242 [0x4C, 0x89, 0xC6]
  exact sectionAt (by decide +kernel)

noncomputable def op1245 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1245 [0x48, 0x29, 0xFE]
    (sub_r64_r64_effect_step 0x100001245 0x48 0xfe (by decide) (by decide))
    (sub_r64_r64_effect_exact 0x100001245 0x48 0xfe (by decide) (by decide))

theorem pinned1245 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1245 wide).off (op1245 wide).raw := by
  change Slice image 0x1245 [0x48, 0x29, 0xFE]
  exact sectionAt (by decide +kernel)

noncomputable def op1248 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1248 [0x4C, 0x39, 0xD6]
    (cmp_r64_r64_effect_step 0x100001248 0x4c 0xd6 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x100001248 0x4c 0xd6 (by decide) (by decide))

theorem pinned1248 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1248 wide).off (op1248 wide).raw := by
  change Slice image 0x1248 [0x4C, 0x39, 0xD6]
  exact sectionAt (by decide +kernel)

noncomputable def op124b (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x124b [0x49, 0x0F, 0x43, 0xF2]
    (StepEffect.atFlags fun c => (cmov_r64_r64_effect_step 0x10000124b 3 0x49 (by decide) 0xf2 (by decide) c))
    (StepExact.atFlags fun c => (cmov_r64_r64_effect_exact 0x10000124b 3 0x49 (by decide) 0xf2 (by decide) c))

theorem pinned124b (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op124b wide).off (op124b wide).raw := by
  change Slice image 0x124b [0x49, 0x0F, 0x43, 0xF2]
  exact sectionAt (by decide +kernel)

noncomputable def op124f (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x124f [0x4C, 0x01, 0xCF]
    (add_r64_r64_effect_step 0x10000124f 0x4c 0xcf (by decide) (by decide))
    (add_r64_r64_effect_exact 0x10000124f 0x4c 0xcf (by decide) (by decide))

theorem pinned124f (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op124f wide).off (op124f wide).raw := by
  change Slice image 0x124f [0x4C, 0x01, 0xCF]
  exact sectionAt (by decide +kernel)

noncomputable def op1252 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1252 [0xB8, 0x21, 0x00, 0x00, 0x00]
    (mov_r32_imm32_effect_step 0x100001252 0xb8 (by decide) 0x21)
    (mov_r32_imm32_effect_exact 0x100001252 0xb8 (by decide) 0x21)

theorem pinned1252 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1252 wide).off (op1252 wide).raw := by
  change Slice image 0x1252 [0xB8, 0x21, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1257 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1257 [0x31, 0xD2]
    (xor_r32_r32_effect_step 0x100001257 0xd2 (by decide))
    (xor_r32_r32_effect_exact 0x100001257 0xd2 (by decide))

theorem pinned1257 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1257 wide).off (op1257 wide).raw := by
  change Slice image 0x1257 [0x31, 0xD2]
  exact sectionAt (by decide +kernel)

noncomputable def op125b (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x125b [0x48, 0x85, 0xC0]
    (test_r64_r64_effect_step 0x10000125b 0x48 0xc0 (by decide) (by decide))
    (test_r64_r64_effect_exact 0x10000125b 0x48 0xc0 (by decide) (by decide))

theorem pinned125b (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op125b wide).off (op125b wide).raw := by
  change Slice image 0x125b [0x48, 0x85, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op125e [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x125e [0x7E, 0x1A]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000125e)
      (jcc_rel8_effect_step 0x10000125e 14 0x1a) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000125e)
      (jcc_rel8_effect_exact 0x10000125e 14 0x1a) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned125e [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op125e wide).off (op125e wide).raw := by
  change Slice image 0x125e [0x7E, 0x1A]
  exact sectionAt (by decide +kernel)

noncomputable def op1260 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1260 [0x48, 0x89, 0xC7]
    (mov_r64_r64_effect_step 0x100001260 0x48 0xc7 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001260 0x48 0xc7 (by decide) (by decide))

theorem pinned1260 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1260 wide).off (op1260 wide).raw := by
  change Slice image 0x1260 [0x48, 0x89, 0xC7]
  exact sectionAt (by decide +kernel)

noncomputable def op1263 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1263 [0x48, 0x39, 0xF0]
    (cmp_r64_r64_effect_step 0x100001263 0x48 0xf0 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x100001263 0x48 0xf0 (by decide) (by decide))

theorem pinned1263 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1263 wide).off (op1263 wide).raw := by
  change Slice image 0x1263 [0x48, 0x39, 0xF0]
  exact sectionAt (by decide +kernel)

noncomputable def op1266 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1266 [0x77, 0x12]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001266)
      (jcc_rel8_effect_step 0x100001266 7 0x12) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001266)
      (jcc_rel8_effect_exact 0x100001266 7 0x12) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned1266 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1266 wide).off (op1266 wide).raw := by
  change Slice image 0x1266 [0x77, 0x12]
  exact sectionAt (by decide +kernel)

noncomputable def op1268 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1268 [0x48, 0x03, 0x3B]
    (add_r64_m64_effect_step_data 0x100001268 0x48 (by decide) 7 (.base 3 .none) (by decide) (by decide) (by decide))
    (add_r64_m64_effect_exact_data 0x100001268 0x48 (by decide) 7 (.base 3 .none) (by decide) (by decide) (by decide))

theorem pinned1268 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1268 wide).off (op1268 wide).raw := by
  change Slice image 0x1268 [0x48, 0x03, 0x3B]
  exact sectionAt (by decide +kernel)

noncomputable def op126b [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x126b [0x48, 0x89, 0x3B]
    (mov_m64_r64_effect_step_data 0x10000126b 0x48 (by decide) 7 (.base 3 .none) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x10000126b 0x48 (by decide) 7 (.base 3 .none) (by decide) (by decide) (by decide))

theorem pinned126b [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op126b wide).off (op126b wide).raw := by
  change Slice image 0x126b [0x48, 0x89, 0x3B]
  exact sectionAt (by decide +kernel)

noncomputable def op126e (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x126e [0x4C, 0x39, 0xC7]
    (cmp_r64_r64_effect_step 0x10000126e 0x4c 0xc7 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x10000126e 0x4c 0xc7 (by decide) (by decide))

theorem pinned126e (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op126e wide).off (op126e wide).raw := by
  change Slice image 0x126e [0x4C, 0x39, 0xC7]
  exact sectionAt (by decide +kernel)

noncomputable def op1271 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1271 [0x72, 0xCF]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001271)
      (jcc_rel8_effect_step 0x100001271 2 0xcf) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001271)
      (jcc_rel8_effect_exact 0x100001271 2 0xcf) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned1271 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1271 wide).off (op1271 wide).raw := by
  change Slice image 0x1271 [0x72, 0xCF]
  exact sectionAt (by decide +kernel)

noncomputable def op1273 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1273 [0x31, 0xC0]
    (xor_r32_r32_effect_step 0x100001273 0xc0 (by decide))
    (xor_r32_r32_effect_exact 0x100001273 0xc0 (by decide))

theorem pinned1273 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1273 wide).off (op1273 wide).raw := by
  change Slice image 0x1273 [0x31, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op1275 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1275 [0xEB, 0x1A]
    (jmp_rel8_effect_step_data 0x100001275 0x1a (Nat.lt_of_lt_of_le (by decide) wide))
    (jmp_rel8_effect_exact_data 0x100001275 0x1a (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned1275 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1275 wide).off (op1275 wide).raw := by
  change Slice image 0x1275 [0xEB, 0x1A]
  exact sectionAt (by decide +kernel)

noncomputable def op1277 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1277 [0x31, 0xC0]
    (xor_r32_r32_effect_step 0x100001277 0xc0 (by decide))
    (xor_r32_r32_effect_exact 0x100001277 0xc0 (by decide))

theorem pinned1277 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1277 wide).off (op1277 wide).raw := by
  change Slice image 0x1277 [0x31, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op1279 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1279 [0xC3]
    (ret_effect_step_data 0x100001279)
    (ret_effect_exact_data 0x100001279)

theorem pinned1279 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1279 wide).off (op1279 wide).raw := by
  change Slice image 0x1279 [0xC3]
  exact sectionAt (by decide +kernel)

noncomputable def op127a (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x127a [0x4C, 0x89, 0xCF]
    (mov_r64_r64_effect_step 0x10000127a 0x4c 0xcf (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x10000127a 0x4c 0xcf (by decide) (by decide))

theorem pinned127a (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op127a wide).off (op127a wide).raw := by
  change Slice image 0x127a [0x4C, 0x89, 0xCF]
  exact sectionAt (by decide +kernel)

noncomputable def op127d (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x127d [0x4C, 0x89, 0xC6]
    (mov_r64_r64_effect_step 0x10000127d 0x4c 0xc6 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x10000127d 0x4c 0xc6 (by decide) (by decide))

theorem pinned127d (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op127d wide).off (op127d wide).raw := by
  change Slice image 0x127d [0x4C, 0x89, 0xC6]
  exact sectionAt (by decide +kernel)

noncomputable def op1280 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1280 [0xE8, 0x3F, 0x10, 0x01, 0x00]
    (call_rel32_effect_step_data 0x100001280 0x1103f (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x100001280 0x1103f (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned1280 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1280 wide).off (op1280 wide).raw := by
  change Slice image 0x1280 [0xE8, 0x3F, 0x10, 0x01, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1285 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1285 [0x48, 0xC7, 0x03, 0x00, 0x00, 0x00, 0x00]
    (mov_m64_imm32_effect_step_data 0x100001285 0x48 (by decide) (.base 3 .none) (by decide) (by decide) (by decide) 0x0)
    (mov_m64_imm32_effect_exact_data 0x100001285 0x48 (by decide) (.base 3 .none) (by decide) (by decide) (by decide) 0x0)

theorem pinned1285 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1285 wide).off (op1285 wide).raw := by
  change Slice image 0x1285 [0x48, 0xC7, 0x03, 0x00, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op128c (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x128c [0xB8, 0x6C, 0xFF, 0xFF, 0xFF]
    (mov_r32_imm32_effect_step 0x10000128c 0xb8 (by decide) 0xffffff6c)
    (mov_r32_imm32_effect_exact 0x10000128c 0xb8 (by decide) 0xffffff6c)

theorem pinned128c (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op128c wide).off (op128c wide).raw := by
  change Slice image 0x128c [0xB8, 0x6C, 0xFF, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op1291 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1291 [0x48, 0x83, 0xC4, 0x08]
    (add_r64_imm8_effect_step 0x100001291 0x48 0xc4 0x8 (by decide) (by decide) (by decide))
    (add_r64_imm8_effect_exact 0x100001291 0x48 0xc4 0x8 (by decide) (by decide) (by decide))

theorem pinned1291 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1291 wide).off (op1291 wide).raw := by
  change Slice image 0x1291 [0x48, 0x83, 0xC4, 0x08]
  exact sectionAt (by decide +kernel)

noncomputable def op1295 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1295 [0x5B]
    (pop_r64_effect_step_data 0x100001295 0x5b (by decide) (by decide))
    (pop_r64_effect_exact_data 0x100001295 0x5b (by decide))

theorem pinned1295 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1295 wide).off (op1295 wide).raw := by
  change Slice image 0x1295 [0x5B]
  exact sectionAt (by decide +kernel)

noncomputable def op1296 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1296 [0x5D]
    (pop_r64_effect_step_data 0x100001296 0x5d (by decide) (by decide))
    (pop_r64_effect_exact_data 0x100001296 0x5d (by decide))

theorem pinned1296 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1296 wide).off (op1296 wide).raw := by
  change Slice image 0x1296 [0x5D]
  exact sectionAt (by decide +kernel)

noncomputable def op1297 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1297 [0xC3]
    (ret_effect_step_data 0x100001297)
    (ret_effect_exact_data 0x100001297)

theorem pinned1297 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1297 wide).off (op1297 wide).raw := by
  change Slice image 0x1297 [0xC3]
  exact sectionAt (by decide +kernel)

noncomputable def op1298 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1298 [0x55]
    (push_r64_effect_step_data 0x100001298 0x55 (by decide))
    (push_r64_effect_exact_data 0x100001298 0x55 (by decide))

theorem pinned1298 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1298 wide).off (op1298 wide).raw := by
  change Slice image 0x1298 [0x55]
  exact sectionAt (by decide +kernel)

noncomputable def op1299 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1299 [0x48, 0x89, 0xE5]
    (mov_r64_r64_effect_step 0x100001299 0x48 0xe5 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001299 0x48 0xe5 (by decide) (by decide))

theorem pinned1299 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1299 wide).off (op1299 wide).raw := by
  change Slice image 0x1299 [0x48, 0x89, 0xE5]
  exact sectionAt (by decide +kernel)

noncomputable def op129c (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x129c [0x48, 0x89, 0xFE]
    (mov_r64_r64_effect_step 0x10000129c 0x48 0xfe (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x10000129c 0x48 0xfe (by decide) (by decide))

theorem pinned129c (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op129c wide).off (op129c wide).raw := by
  change Slice image 0x129c [0x48, 0x89, 0xFE]
  exact sectionAt (by decide +kernel)

noncomputable def op129f (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x129f [0xB8, 0x20, 0x00, 0x00, 0x00]
    (mov_r32_imm32_effect_step 0x10000129f 0xb8 (by decide) 0x20)
    (mov_r32_imm32_effect_exact 0x10000129f 0xb8 (by decide) 0x20)

theorem pinned129f (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op129f wide).off (op129f wide).raw := by
  change Slice image 0x129f [0xB8, 0x20, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op12a4 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x12a4 [0x31, 0xFF]
    (xor_r32_r32_effect_step 0x1000012a4 0xff (by decide))
    (xor_r32_r32_effect_exact 0x1000012a4 0xff (by decide))

theorem pinned12a4 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op12a4 wide).off (op12a4 wide).raw := by
  change Slice image 0x12a4 [0x31, 0xFF]
  exact sectionAt (by decide +kernel)

omit [Bindings] in
theorem pinned12a6 : Slice image 0x12a6 [0x0F, 0x05] :=
  sectionAt (by decide +kernel)

noncomputable def op12a8 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x12a8 [0x5D]
    (pop_r64_effect_step_data 0x1000012a8 0x5d (by decide) (by decide))
    (pop_r64_effect_exact_data 0x1000012a8 0x5d (by decide))

theorem pinned12a8 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op12a8 wide).off (op12a8 wide).raw := by
  change Slice image 0x12a8 [0x5D]
  exact sectionAt (by decide +kernel)

noncomputable def op12a9 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x12a9 [0xC3]
    (ret_effect_step_data 0x1000012a9)
    (ret_effect_exact_data 0x1000012a9)

theorem pinned12a9 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op12a9 wide).off (op12a9 wide).raw := by
  change Slice image 0x12a9 [0xC3]
  exact sectionAt (by decide +kernel)

end JobChannel.HTTPS.Agent.ServiceElf.Ops
