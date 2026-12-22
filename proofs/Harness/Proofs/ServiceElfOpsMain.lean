import Harness.Proofs.ServiceElfSteps
import X86Proofs.Instructions.Add.Generated.Imm8.Triple
import X86Proofs.Instructions.Add.Generated.RR.Triple
import X86Proofs.Instructions.And.Generated.Imm8.Triple
import X86Proofs.Instructions.Branch.Triple
import X86Proofs.Instructions.Call.Triple
import X86Proofs.Instructions.Cld.Generated.Flags.Triple
import X86Proofs.Instructions.Cmov.Generated.RR.Triple
import X86Proofs.Instructions.Cmp.Generated.AccImm32.Triple
import X86Proofs.Instructions.Cmp.Generated.Imm32.Triple
import X86Proofs.Instructions.Cmp.Generated.Imm8.Triple
import X86Proofs.Instructions.Cmp.Generated.R8Imm8.Triple
import X86Proofs.Instructions.Cmp.Generated.M8Imm8.Triple
import X86Proofs.Instructions.Cmp.Generated.RM.Triple
import X86Proofs.Instructions.Cmp.Generated.RR.Triple
import X86Proofs.Instructions.Inc.Generated.R.Triple
import X86Proofs.Instructions.Lea.Generated.RM.Triple
import X86Proofs.Instructions.Lea.Triple
import X86Proofs.Instructions.Mov.Generated.M8R8.Triple
import X86Proofs.Instructions.Mov.Generated.MImm32C7.Triple
import X86Proofs.Instructions.Mov.Generated.R8M8.Triple
import X86Proofs.Instructions.Mov.Generated.RM.Triple
import X86Proofs.Instructions.Mov.Triple
import X86Proofs.Instructions.MovLoad.Triple
import X86Proofs.Instructions.MovStore.Triple
import X86Proofs.Instructions.Movsxd.Generated.RR32.Triple
import X86Proofs.Instructions.Movzx.Generated.RR8.Triple
import X86Proofs.Instructions.Or.Generated.R8.Triple
import X86Proofs.Instructions.Or.Generated.R8M8.Triple
import X86Proofs.Instructions.Pop.Triple
import X86Proofs.Instructions.Push.Triple
import X86Proofs.Instructions.Setcc.Generated.R8.Triple
import X86Proofs.Instructions.Shr.Generated.Cl.Triple
import X86Proofs.Instructions.Shr.Generated.R.Triple
import X86Proofs.Instructions.Sub.Generated.Imm8.Triple
import X86Proofs.Instructions.Sub.Generated.RM.Triple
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

noncomputable def op0 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x0 [0xFC]
    (cld_effect_step 0x100000000)
    (cld_effect_exact 0x100000000)

theorem pinned0 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op0 wide).off (op0 wide).raw := by
  change Slice image 0x0 [0xFC]
  exact sectionAt (by decide +kernel)

noncomputable def op1 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1 [0x48, 0x8B, 0x3C, 0x24]
    (mov_r64_m64_effect_step_data 0x100000001 0x48 (by decide) 7 (.sib 4 none 0 .none) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x100000001 0x48 (by decide) 7 (.sib 4 none 0 .none) (by decide) (by decide) (by decide))

theorem pinned1 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1 wide).off (op1 wide).raw := by
  change Slice image 0x1 [0x48, 0x8B, 0x3C, 0x24]
  exact sectionAt (by decide +kernel)

noncomputable def op5 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x5 [0x48, 0x8D, 0x74, 0x24, 0x08]
    (lea_r64_effect_step 0x100000005 0x48 (by decide) 6 (.sib 4 none 0 (.d8 0x8)) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100000005 0x48 (by decide) 6 (.sib 4 none 0 (.d8 0x8)) (by decide) (by decide) (by decide))

theorem pinned5 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op5 wide).off (op5 wide).raw := by
  change Slice image 0x5 [0x48, 0x8D, 0x74, 0x24, 0x08]
  exact sectionAt (by decide +kernel)

noncomputable def opa (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xa [0x48, 0x83, 0xE4, 0xF0]
    (and_r64_imm8_effect_step 0x10000000a 0x48 0xe4 0xf0 (by decide) (by decide) (by decide))
    (and_r64_imm8_effect_exact 0x10000000a 0x48 0xe4 0xf0 (by decide) (by decide) (by decide))

theorem pinneda (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opa wide).off (opa wide).raw := by
  change Slice image 0xa [0x48, 0x83, 0xE4, 0xF0]
  exact sectionAt (by decide +kernel)

noncomputable def ope [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xe [0xE8, 0x7E, 0x49, 0x00, 0x00]
    (call_rel32_effect_step_data 0x10000000e 0x497e (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x10000000e 0x497e (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinnede [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (ope wide).off (ope wide).raw := by
  change Slice image 0xe [0xE8, 0x7E, 0x49, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op13 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x13 [0x48, 0x63, 0xF8]
    (movsxd_r64_r32_effect_step 0x100000013 0x48 (by decide) 0xf8 (by decide))
    (movsxd_r64_r32_effect_exact 0x100000013 0x48 (by decide) 0xf8 (by decide))

theorem pinned13 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op13 wide).off (op13 wide).raw := by
  change Slice image 0x13 [0x48, 0x63, 0xF8]
  exact sectionAt (by decide +kernel)

noncomputable def op16 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x16 [0xB8, 0x19, 0x00, 0x00, 0x00]
    (mov_r32_imm32_effect_step 0x100000016 0xb8 (by decide) 0x19)
    (mov_r32_imm32_effect_exact 0x100000016 0xb8 (by decide) 0x19)

theorem pinned16 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op16 wide).off (op16 wide).raw := by
  change Slice image 0x16 [0xB8, 0x19, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

omit [Bindings] in
theorem pinned1b : Slice image 0x1b [0x0F, 0x05] :=
  sectionAt (by decide +kernel)

noncomputable def op4991 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4991 [0x55]
    (push_r64_effect_step_data 0x100004991 0x55 (by decide))
    (push_r64_effect_exact_data 0x100004991 0x55 (by decide))

theorem pinned4991 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4991 wide).off (op4991 wide).raw := by
  change Slice image 0x4991 [0x55]
  exact sectionAt (by decide +kernel)

noncomputable def op4992 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4992 [0x48, 0x89, 0xE5]
    (mov_r64_r64_effect_step 0x100004992 0x48 0xe5 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100004992 0x48 0xe5 (by decide) (by decide))

theorem pinned4992 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4992 wide).off (op4992 wide).raw := by
  change Slice image 0x4992 [0x48, 0x89, 0xE5]
  exact sectionAt (by decide +kernel)

noncomputable def op4995 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4995 [0x41, 0x57]
    (push_r64_rex_effect_step_data 0x100004995 0x41 0x57 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x100004995 0x41 0x57 (by decide) (by decide))

theorem pinned4995 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4995 wide).off (op4995 wide).raw := by
  change Slice image 0x4995 [0x41, 0x57]
  exact sectionAt (by decide +kernel)

noncomputable def op4997 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4997 [0x41, 0x56]
    (push_r64_rex_effect_step_data 0x100004997 0x41 0x56 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x100004997 0x41 0x56 (by decide) (by decide))

theorem pinned4997 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4997 wide).off (op4997 wide).raw := by
  change Slice image 0x4997 [0x41, 0x56]
  exact sectionAt (by decide +kernel)

noncomputable def op4999 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4999 [0x41, 0x55]
    (push_r64_rex_effect_step_data 0x100004999 0x41 0x55 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x100004999 0x41 0x55 (by decide) (by decide))

theorem pinned4999 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4999 wide).off (op4999 wide).raw := by
  change Slice image 0x4999 [0x41, 0x55]
  exact sectionAt (by decide +kernel)

noncomputable def op499b [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x499b [0x41, 0x54]
    (push_r64_rex_effect_step_data 0x10000499b 0x41 0x54 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x10000499b 0x41 0x54 (by decide) (by decide))

theorem pinned499b [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op499b wide).off (op499b wide).raw := by
  change Slice image 0x499b [0x41, 0x54]
  exact sectionAt (by decide +kernel)

noncomputable def op499d [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x499d [0x53]
    (push_r64_effect_step_data 0x10000499d 0x53 (by decide))
    (push_r64_effect_exact_data 0x10000499d 0x53 (by decide))

theorem pinned499d [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op499d wide).off (op499d wide).raw := by
  change Slice image 0x499d [0x53]
  exact sectionAt (by decide +kernel)

noncomputable def op499e (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x499e [0x48, 0x83, 0xEC, 0x28]
    (sub_r64_imm8_effect_step 0x10000499e 0x48 0xec 0x28 (by decide) (by decide) (by decide))
    (sub_r64_imm8_effect_exact 0x10000499e 0x48 0xec 0x28 (by decide) (by decide) (by decide))

theorem pinned499e (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op499e wide).off (op499e wide).raw := by
  change Slice image 0x499e [0x48, 0x83, 0xEC, 0x28]
  exact sectionAt (by decide +kernel)

noncomputable def op49a2 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x49a2 [0x48, 0x8D, 0x3D, 0xFB, 0x2F, 0xDE, 0x00]
    (lea_r64_effect_step 0x1000049a2 0x48 (by decide) 7 (.rip 0xde2ffb) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000049a2 0x48 (by decide) 7 (.rip 0xde2ffb) (by decide) (by decide) (by decide))

theorem pinned49a2 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op49a2 wide).off (op49a2 wide).raw := by
  change Slice image 0x49a2 [0x48, 0x8D, 0x3D, 0xFB, 0x2F, 0xDE, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op49a9 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x49a9 [0x48, 0xBE, 0x00, 0x00, 0xEF, 0x03, 0x01, 0x00, 0x00, 0x00]
    (mov_r64_imm64_effect_step 0x1000049a9 0x48 0xbe (by decide) (by decide) 0x103ef0000)
    (mov_r64_imm64_effect_exact 0x1000049a9 0x48 0xbe (by decide) (by decide) 0x103ef0000)

theorem pinned49a9 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op49a9 wide).off (op49a9 wide).raw := by
  change Slice image 0x49a9 [0x48, 0xBE, 0x00, 0x00, 0xEF, 0x03, 0x01, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op49b3 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x49b3 [0xE8, 0x2D, 0xCF, 0xFF, 0xFF]
    (call_rel32_effect_step_data 0x1000049b3 0xffffcf2d (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x1000049b3 0xffffcf2d (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned49b3 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op49b3 wide).off (op49b3 wide).raw := by
  change Slice image 0x49b3 [0xE8, 0x2D, 0xCF, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op49b8 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x49b8 [0x41, 0x89, 0xC7]
    (mov_r32_r32_rex_effect_step 0x1000049b8 0x41 0xc7 (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x1000049b8 0x41 0xc7 (by decide) (by decide))

theorem pinned49b8 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op49b8 wide).off (op49b8 wide).raw := by
  change Slice image 0x49b8 [0x41, 0x89, 0xC7]
  exact sectionAt (by decide +kernel)

noncomputable def op49bb [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x49bb [0xE8, 0xA4, 0xB7, 0xFF, 0xFF]
    (call_rel32_effect_step_data 0x1000049bb 0xffffb7a4 (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x1000049bb 0xffffb7a4 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned49bb [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op49bb wide).off (op49bb wide).raw := by
  change Slice image 0x49bb [0xE8, 0xA4, 0xB7, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op49c0 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x49c0 [0x49, 0x89, 0xC1]
    (mov_r64_r64_effect_step 0x1000049c0 0x49 0xc1 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000049c0 0x49 0xc1 (by decide) (by decide))

theorem pinned49c0 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op49c0 wide).off (op49c0 wide).raw := by
  change Slice image 0x49c0 [0x49, 0x89, 0xC1]
  exact sectionAt (by decide +kernel)

noncomputable def op49c3 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x49c3 [0x45, 0x85, 0xFF]
    (test_r32_r32_rex_effect_step 0x1000049c3 0x45 0xff (by decide) (by decide))
    (test_r32_r32_rex_effect_exact 0x1000049c3 0x45 0xff (by decide) (by decide))

theorem pinned49c3 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op49c3 wide).off (op49c3 wide).raw := by
  change Slice image 0x49c3 [0x45, 0x85, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op49c6 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x49c6 [0x0F, 0x94, 0xC0]
    (StepEffect.atFlags fun c => (setcc_r8_effect_step 0x1000049c6 4 0xc0 (by decide) (by decide) c))
    (StepExact.atFlags fun c => (setcc_r8_effect_exact 0x1000049c6 4 0xc0 (by decide) (by decide) c))

theorem pinned49c6 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op49c6 wide).off (op49c6 wide).raw := by
  change Slice image 0x49c6 [0x0F, 0x94, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op49c9 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x49c9 [0x4D, 0x85, 0xC9]
    (test_r64_r64_effect_step 0x1000049c9 0x4d 0xc9 (by decide) (by decide))
    (test_r64_r64_effect_exact 0x1000049c9 0x4d 0xc9 (by decide) (by decide))

theorem pinned49c9 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op49c9 wide).off (op49c9 wide).raw := by
  change Slice image 0x49c9 [0x4D, 0x85, 0xC9]
  exact sectionAt (by decide +kernel)

noncomputable def op49cc (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x49cc [0x41, 0x0F, 0x94, 0xC5]
    (StepEffect.atFlags fun c => (setcc_r8_rex_effect_step 0x1000049cc 4 0x41 (by decide) 0xc5 (by decide) c))
    (StepExact.atFlags fun c => (setcc_r8_rex_effect_exact 0x1000049cc 4 0x41 (by decide) 0xc5 (by decide) c))

theorem pinned49cc (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op49cc wide).off (op49cc wide).raw := by
  change Slice image 0x49cc [0x41, 0x0F, 0x94, 0xC5]
  exact sectionAt (by decide +kernel)

noncomputable def op49d0 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x49d0 [0x41, 0x08, 0xC5]
    (or_r8_r8_rex_effect_step 0x1000049d0 0x41 0xc5 (by decide) (by decide))
    (or_r8_r8_rex_effect_exact 0x1000049d0 0x41 0xc5 (by decide) (by decide))

theorem pinned49d0 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op49d0 wide).off (op49d0 wide).raw := by
  change Slice image 0x49d0 [0x41, 0x08, 0xC5]
  exact sectionAt (by decide +kernel)

noncomputable def op49d3 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x49d3 [0x45, 0x31, 0xD2]
    (xor_r32_r32_rex_effect_step 0x1000049d3 0x45 0xd2 (by decide) (by decide))
    (xor_r32_r32_rex_effect_exact 0x1000049d3 0x45 0xd2 (by decide) (by decide))

theorem pinned49d3 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op49d3 wide).off (op49d3 wide).raw := by
  change Slice image 0x49d3 [0x45, 0x31, 0xD2]
  exact sectionAt (by decide +kernel)

noncomputable def op49d6 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x49d6 [0x41, 0xBC, 0x00, 0x00, 0x00, 0x02]
    (mov_r32_imm32_rex_effect_step 0x1000049d6 0x41 0xbc (by decide) (by decide) 0x2000000)
    (mov_r32_imm32_rex_effect_exact 0x1000049d6 0x41 0xbc (by decide) (by decide) 0x2000000)

theorem pinned49d6 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op49d6 wide).off (op49d6 wide).raw := by
  change Slice image 0x49d6 [0x41, 0xBC, 0x00, 0x00, 0x00, 0x02]
  exact sectionAt (by decide +kernel)

noncomputable def op49dc (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x49dc [0x41, 0xBE, 0x00, 0x10, 0x00, 0x00]
    (mov_r32_imm32_rex_effect_step 0x1000049dc 0x41 0xbe (by decide) (by decide) 0x1000)
    (mov_r32_imm32_rex_effect_exact 0x1000049dc 0x41 0xbe (by decide) (by decide) 0x1000)

theorem pinned49dc (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op49dc wide).off (op49dc wide).raw := by
  change Slice image 0x49dc [0x41, 0xBE, 0x00, 0x10, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op49e2 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x49e2 [0x4C, 0x8D, 0x3D, 0xC7, 0x33, 0xDE, 0x00]
    (lea_r64_effect_step 0x1000049e2 0x4c (by decide) 7 (.rip 0xde33c7) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000049e2 0x4c (by decide) 7 (.rip 0xde33c7) (by decide) (by decide) (by decide))

theorem pinned49e2 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op49e2 wide).off (op49e2 wide).raw := by
  change Slice image 0x49e2 [0x4C, 0x8D, 0x3D, 0xC7, 0x33, 0xDE, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op49e9 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x49e9 [0x45, 0x31, 0xC0]
    (xor_r32_r32_rex_effect_step 0x1000049e9 0x45 0xc0 (by decide) (by decide))
    (xor_r32_r32_rex_effect_exact 0x1000049e9 0x45 0xc0 (by decide) (by decide))

theorem pinned49e9 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op49e9 wide).off (op49e9 wide).raw := by
  change Slice image 0x49e9 [0x45, 0x31, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op49ec (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x49ec [0xBA, 0x05, 0x00, 0x00, 0x00]
    (mov_r32_imm32_effect_step 0x1000049ec 0xba (by decide) 0x5)
    (mov_r32_imm32_effect_exact 0x1000049ec 0xba (by decide) 0x5)

theorem pinned49ec (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op49ec wide).off (op49ec wide).raw := by
  change Slice image 0x49ec [0xBA, 0x05, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op49f1 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x49f1 [0x44, 0x29, 0xC2]
    (sub_r32_r32_rex_effect_step 0x1000049f1 0x44 0xc2 (by decide) (by decide))
    (sub_r32_r32_rex_effect_exact 0x1000049f1 0x44 0xc2 (by decide) (by decide))

theorem pinned49f1 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op49f1 wide).off (op49f1 wide).raw := by
  change Slice image 0x49f1 [0x44, 0x29, 0xC2]
  exact sectionAt (by decide +kernel)

noncomputable def op49f4 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x49f4 [0x44, 0x89, 0xC0]
    (mov_r32_r32_rex_effect_step 0x1000049f4 0x44 0xc0 (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x1000049f4 0x44 0xc0 (by decide) (by decide))

theorem pinned49f4 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op49f4 wide).off (op49f4 wide).raw := by
  change Slice image 0x49f4 [0x44, 0x89, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op49f7 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x49f7 [0x48, 0x8D, 0x34, 0x28]
    (lea_r64_effect_step 0x1000049f7 0x48 (by decide) 6 (.sib 0 (some 5) 0 .none) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000049f7 0x48 (by decide) 6 (.sib 0 (some 5) 0 .none) (by decide) (by decide) (by decide))

theorem pinned49f7 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op49f7 wide).off (op49f7 wide).raw := by
  change Slice image 0x49f7 [0x48, 0x8D, 0x34, 0x28]
  exact sectionAt (by decide +kernel)

noncomputable def op49fb (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x49fb [0x48, 0x83, 0xC6, 0xD2]
    (add_r64_imm8_effect_step 0x1000049fb 0x48 0xc6 0xd2 (by decide) (by decide) (by decide))
    (add_r64_imm8_effect_exact 0x1000049fb 0x48 0xc6 0xd2 (by decide) (by decide) (by decide))

theorem pinned49fb (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op49fb wide).off (op49fb wide).raw := by
  change Slice image 0x49fb [0x48, 0x83, 0xC6, 0xD2]
  exact sectionAt (by decide +kernel)

noncomputable def op49ff (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x49ff [0x31, 0xFF]
    (xor_r32_r32_effect_step 0x1000049ff 0xff (by decide))
    (xor_r32_r32_effect_exact 0x1000049ff 0xff (by decide))

theorem pinned49ff (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op49ff wide).off (op49ff wide).raw := by
  change Slice image 0x49ff [0x31, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op4a01 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4a01 [0x31, 0xC0]
    (xor_r32_r32_effect_step 0x100004a01 0xc0 (by decide))
    (xor_r32_r32_effect_exact 0x100004a01 0xc0 (by decide))

theorem pinned4a01 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4a01 wide).off (op4a01 wide).raw := by
  change Slice image 0x4a01 [0x31, 0xC0]
  exact sectionAt (by decide +kernel)

omit [Bindings] in
theorem pinned4a03 : Slice image 0x4a03 [0x0F, 0x05] :=
  sectionAt (by decide +kernel)

noncomputable def op4a05 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4a05 [0x48, 0x85, 0xC0]
    (test_r64_r64_effect_step 0x100004a05 0x48 0xc0 (by decide) (by decide))
    (test_r64_r64_effect_exact 0x100004a05 0x48 0xc0 (by decide) (by decide))

theorem pinned4a05 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4a05 wide).off (op4a05 wide).raw := by
  change Slice image 0x4a05 [0x48, 0x85, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op4a08 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4a08 [0x0F, 0x8E, 0xB3, 0x01, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100004a08)
      (jcc_rel32_effect_step 0x100004a08 14 0x1b3) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100004a08)
      (jcc_rel32_effect_exact 0x100004a08 14 0x1b3) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned4a08 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4a08 wide).off (op4a08 wide).raw := by
  change Slice image 0x4a08 [0x0F, 0x8E, 0xB3, 0x01, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op4a0e (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4a0e [0x48, 0x39, 0xD0]
    (cmp_r64_r64_effect_step 0x100004a0e 0x48 0xd0 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x100004a0e 0x48 0xd0 (by decide) (by decide))

theorem pinned4a0e (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4a0e wide).off (op4a0e wide).raw := by
  change Slice image 0x4a0e [0x48, 0x39, 0xD0]
  exact sectionAt (by decide +kernel)

noncomputable def op4a11 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4a11 [0x0F, 0x8F, 0xAA, 0x01, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100004a11)
      (jcc_rel32_effect_step 0x100004a11 15 0x1aa) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100004a11)
      (jcc_rel32_effect_exact 0x100004a11 15 0x1aa) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned4a11 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4a11 wide).off (op4a11 wide).raw := by
  change Slice image 0x4a11 [0x0F, 0x8F, 0xAA, 0x01, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op4a17 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4a17 [0x41, 0x01, 0xC0]
    (add_r32_r32_rex_effect_step 0x100004a17 0x41 0xc0 (by decide) (by decide))
    (add_r32_r32_rex_effect_exact 0x100004a17 0x41 0xc0 (by decide) (by decide))

theorem pinned4a17 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4a17 wide).off (op4a17 wide).raw := by
  change Slice image 0x4a17 [0x41, 0x01, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op4a1a (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4a1a [0x41, 0x83, 0xF8, 0x04]
    (cmp_r32_imm8_rex_effect_step 0x100004a1a 0x41 0xf8 0x4 (by decide) (by decide) (by decide))
    (cmp_r32_imm8_rex_effect_exact 0x100004a1a 0x41 0xf8 0x4 (by decide) (by decide) (by decide))

theorem pinned4a1a (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4a1a wide).off (op4a1a wide).raw := by
  change Slice image 0x4a1a [0x41, 0x83, 0xF8, 0x04]
  exact sectionAt (by decide +kernel)

noncomputable def op4a1e [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4a1e [0x76, 0xCC]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100004a1e)
      (jcc_rel8_effect_step 0x100004a1e 6 0xcc) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100004a1e)
      (jcc_rel8_effect_exact 0x100004a1e 6 0xcc) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned4a1e [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4a1e wide).off (op4a1e wide).raw := by
  change Slice image 0x4a1e [0x76, 0xCC]
  exact sectionAt (by decide +kernel)

noncomputable def op4a20 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4a20 [0x44, 0x89, 0x65, 0xCC]
    (mov_m32_r32_effect_step_data 0x100004a20 0x44 (by decide) 4 (.base 5 (.d8 0xcc)) (by decide) (by decide) (by decide))
    (mov_m32_r32_effect_exact_data 0x100004a20 0x44 (by decide) 4 (.base 5 (.d8 0xcc)) (by decide) (by decide) (by decide))

theorem pinned4a20 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4a20 wide).off (op4a20 wide).raw := by
  change Slice image 0x4a20 [0x44, 0x89, 0x65, 0xCC]
  exact sectionAt (by decide +kernel)

noncomputable def op4a24 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4a24 [0x80, 0x7D, 0xD2, 0x10]
    (cmp_m8_imm8_effect_step_data 0x100004a24 (.base 5 (.d8 0xd2)) (by decide) (by decide) (by decide) 0x10)
    (cmp_m8_imm8_effect_exact_data 0x100004a24 (.base 5 (.d8 0xd2)) (by decide) (by decide) (by decide) 0x10)

theorem pinned4a24 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4a24 wide).off (op4a24 wide).raw := by
  change Slice image 0x4a24 [0x80, 0x7D, 0xD2, 0x10]
  exact sectionAt (by decide +kernel)

noncomputable def op4a28 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4a28 [0x0F, 0x85, 0xCF, 0x01, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100004a28)
      (jcc_rel32_effect_step 0x100004a28 5 0x1cf) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100004a28)
      (jcc_rel32_effect_exact 0x100004a28 5 0x1cf) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned4a28 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4a28 wide).off (op4a28 wide).raw := by
  change Slice image 0x4a28 [0x0F, 0x85, 0xCF, 0x01, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op4a2e [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4a2e [0x44, 0x8B, 0x65, 0xD3]
    (mov_r32_m32_effect_step_data 0x100004a2e 0x44 (by decide) 4 (.base 5 (.d8 0xd3)) (by decide) (by decide) (by decide))
    (mov_r32_m32_effect_exact_data 0x100004a2e 0x44 (by decide) 4 (.base 5 (.d8 0xd3)) (by decide) (by decide) (by decide))

theorem pinned4a2e [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4a2e wide).off (op4a2e wide).raw := by
  change Slice image 0x4a2e [0x44, 0x8B, 0x65, 0xD3]
  exact sectionAt (by decide +kernel)

noncomputable def op4a32 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4a32 [0x45, 0x85, 0xE4]
    (test_r32_r32_rex_effect_step 0x100004a32 0x45 0xe4 (by decide) (by decide))
    (test_r32_r32_rex_effect_exact 0x100004a32 0x45 0xe4 (by decide) (by decide))

theorem pinned4a32 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4a32 wide).off (op4a32 wide).raw := by
  change Slice image 0x4a32 [0x45, 0x85, 0xE4]
  exact sectionAt (by decide +kernel)

noncomputable def op4a35 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4a35 [0x0F, 0x84, 0xC2, 0x01, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100004a35)
      (jcc_rel32_effect_step 0x100004a35 4 0x1c2) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100004a35)
      (jcc_rel32_effect_exact 0x100004a35 4 0x1c2) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned4a35 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4a35 wide).off (op4a35 wide).raw := by
  change Slice image 0x4a35 [0x0F, 0x84, 0xC2, 0x01, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op4a3b (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4a3b [0x41, 0x81, 0xFC, 0x00, 0x00, 0x20, 0x00]
    (cmp_r32_imm32_rex_effect_step 0x100004a3b 0x41 0xfc 0x200000 (by decide) (by decide) (by decide))
    (cmp_r32_imm32_rex_effect_exact 0x100004a3b 0x41 0xfc 0x200000 (by decide) (by decide) (by decide))

theorem pinned4a3b (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4a3b wide).off (op4a3b wide).raw := by
  change Slice image 0x4a3b [0x41, 0x81, 0xFC, 0x00, 0x00, 0x20, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op4a42 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4a42 [0x0F, 0x87, 0xB5, 0x01, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100004a42)
      (jcc_rel32_effect_step 0x100004a42 7 0x1b5) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100004a42)
      (jcc_rel32_effect_exact 0x100004a42 7 0x1b5) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned4a42 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4a42 wide).off (op4a42 wide).raw := by
  change Slice image 0x4a42 [0x0F, 0x87, 0xB5, 0x01, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op4a48 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4a48 [0x44, 0x88, 0x6D, 0xD7]
    (mov_m8_r8_rex_effect_step_data 0x100004a48 0x44 (by decide) 5 (.base 5 (.d8 0xd7)) (by decide) (by decide) (by decide))
    (mov_m8_r8_rex_effect_exact_data 0x100004a48 0x44 (by decide) 5 (.base 5 (.d8 0xd7)) (by decide) (by decide) (by decide))

theorem pinned4a48 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4a48 wide).off (op4a48 wide).raw := by
  change Slice image 0x4a48 [0x44, 0x88, 0x6D, 0xD7]
  exact sectionAt (by decide +kernel)

noncomputable def op4a4c (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4a4c [0x45, 0x31, 0xC0]
    (xor_r32_r32_rex_effect_step 0x100004a4c 0x45 0xc0 (by decide) (by decide))
    (xor_r32_r32_rex_effect_exact 0x100004a4c 0x45 0xc0 (by decide) (by decide))

theorem pinned4a4c (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4a4c wide).off (op4a4c wide).raw := by
  change Slice image 0x4a4c [0x45, 0x31, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op4a4f (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4a4f [0x44, 0x89, 0xE2]
    (mov_r32_r32_rex_effect_step 0x100004a4f 0x44 0xe2 (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x100004a4f 0x44 0xe2 (by decide) (by decide))

theorem pinned4a4f (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4a4f wide).off (op4a4f wide).raw := by
  change Slice image 0x4a4f [0x44, 0x89, 0xE2]
  exact sectionAt (by decide +kernel)

noncomputable def op4a52 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4a52 [0x44, 0x29, 0xC2]
    (sub_r32_r32_rex_effect_step 0x100004a52 0x44 0xc2 (by decide) (by decide))
    (sub_r32_r32_rex_effect_exact 0x100004a52 0x44 0xc2 (by decide) (by decide))

theorem pinned4a52 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4a52 wide).off (op4a52 wide).raw := by
  change Slice image 0x4a52 [0x44, 0x29, 0xC2]
  exact sectionAt (by decide +kernel)

noncomputable def op4a55 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4a55 [0x44, 0x39, 0xF2]
    (cmp_r32_r32_rex_effect_step 0x100004a55 0x44 0xf2 (by decide) (by decide))
    (cmp_r32_r32_rex_effect_exact 0x100004a55 0x44 0xf2 (by decide) (by decide))

theorem pinned4a55 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4a55 wide).off (op4a55 wide).raw := by
  change Slice image 0x4a55 [0x44, 0x39, 0xF2]
  exact sectionAt (by decide +kernel)

noncomputable def op4a58 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4a58 [0x41, 0x0F, 0x43, 0xD6]
    (StepEffect.atFlags fun c => (cmov_r32_r32_rex_effect_step 0x100004a58 3 0x41 (by decide) 0xd6 (by decide) c))
    (StepExact.atFlags fun c => (cmov_r32_r32_rex_effect_exact 0x100004a58 3 0x41 (by decide) 0xd6 (by decide) c))

theorem pinned4a58 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4a58 wide).off (op4a58 wide).raw := by
  change Slice image 0x4a58 [0x41, 0x0F, 0x43, 0xD6]
  exact sectionAt (by decide +kernel)

noncomputable def op4a5c (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4a5c [0x44, 0x89, 0xC6]
    (mov_r32_r32_rex_effect_step 0x100004a5c 0x44 0xc6 (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x100004a5c 0x44 0xc6 (by decide) (by decide))

theorem pinned4a5c (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4a5c wide).off (op4a5c wide).raw := by
  change Slice image 0x4a5c [0x44, 0x89, 0xC6]
  exact sectionAt (by decide +kernel)

noncomputable def op4a5f (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4a5f [0x4C, 0x01, 0xFE]
    (add_r64_r64_effect_step 0x100004a5f 0x4c 0xfe (by decide) (by decide))
    (add_r64_r64_effect_exact 0x100004a5f 0x4c 0xfe (by decide) (by decide))

theorem pinned4a5f (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4a5f wide).off (op4a5f wide).raw := by
  change Slice image 0x4a5f [0x4C, 0x01, 0xFE]
  exact sectionAt (by decide +kernel)

noncomputable def op4a62 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4a62 [0x31, 0xFF]
    (xor_r32_r32_effect_step 0x100004a62 0xff (by decide))
    (xor_r32_r32_effect_exact 0x100004a62 0xff (by decide))

theorem pinned4a62 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4a62 wide).off (op4a62 wide).raw := by
  change Slice image 0x4a62 [0x31, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op4a64 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4a64 [0x31, 0xC0]
    (xor_r32_r32_effect_step 0x100004a64 0xc0 (by decide))
    (xor_r32_r32_effect_exact 0x100004a64 0xc0 (by decide))

theorem pinned4a64 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4a64 wide).off (op4a64 wide).raw := by
  change Slice image 0x4a64 [0x31, 0xC0]
  exact sectionAt (by decide +kernel)

omit [Bindings] in
theorem pinned4a66 : Slice image 0x4a66 [0x0F, 0x05] :=
  sectionAt (by decide +kernel)

noncomputable def op4a68 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4a68 [0x41, 0xBD, 0x01, 0x00, 0x00, 0x00]
    (mov_r32_imm32_rex_effect_step 0x100004a68 0x41 0xbd (by decide) (by decide) 0x1)
    (mov_r32_imm32_rex_effect_exact 0x100004a68 0x41 0xbd (by decide) (by decide) 0x1)

theorem pinned4a68 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4a68 wide).off (op4a68 wide).raw := by
  change Slice image 0x4a68 [0x41, 0xBD, 0x01, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op4a6e (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4a6e [0x48, 0x85, 0xC0]
    (test_r64_r64_effect_step 0x100004a6e 0x48 0xc0 (by decide) (by decide))
    (test_r64_r64_effect_exact 0x100004a6e 0x48 0xc0 (by decide) (by decide))

theorem pinned4a6e (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4a6e wide).off (op4a6e wide).raw := by
  change Slice image 0x4a6e [0x48, 0x85, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op4a71 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4a71 [0x0F, 0x8E, 0x5C, 0x01, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100004a71)
      (jcc_rel32_effect_step 0x100004a71 14 0x15c) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100004a71)
      (jcc_rel32_effect_exact 0x100004a71 14 0x15c) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned4a71 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4a71 wide).off (op4a71 wide).raw := by
  change Slice image 0x4a71 [0x0F, 0x8E, 0x5C, 0x01, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op4a77 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4a77 [0x48, 0x39, 0xD0]
    (cmp_r64_r64_effect_step 0x100004a77 0x48 0xd0 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x100004a77 0x48 0xd0 (by decide) (by decide))

theorem pinned4a77 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4a77 wide).off (op4a77 wide).raw := by
  change Slice image 0x4a77 [0x48, 0x39, 0xD0]
  exact sectionAt (by decide +kernel)

noncomputable def op4a7a [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4a7a [0x0F, 0x8F, 0x53, 0x01, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100004a7a)
      (jcc_rel32_effect_step 0x100004a7a 15 0x153) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100004a7a)
      (jcc_rel32_effect_exact 0x100004a7a 15 0x153) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned4a7a [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4a7a wide).off (op4a7a wide).raw := by
  change Slice image 0x4a7a [0x0F, 0x8F, 0x53, 0x01, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op4a80 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4a80 [0x41, 0x01, 0xC0]
    (add_r32_r32_rex_effect_step 0x100004a80 0x41 0xc0 (by decide) (by decide))
    (add_r32_r32_rex_effect_exact 0x100004a80 0x41 0xc0 (by decide) (by decide))

theorem pinned4a80 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4a80 wide).off (op4a80 wide).raw := by
  change Slice image 0x4a80 [0x41, 0x01, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op4a83 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4a83 [0x45, 0x39, 0xE0]
    (cmp_r32_r32_rex_effect_step 0x100004a83 0x45 0xe0 (by decide) (by decide))
    (cmp_r32_r32_rex_effect_exact 0x100004a83 0x45 0xe0 (by decide) (by decide))

theorem pinned4a83 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4a83 wide).off (op4a83 wide).raw := by
  change Slice image 0x4a83 [0x45, 0x39, 0xE0]
  exact sectionAt (by decide +kernel)

noncomputable def op4a86 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4a86 [0x72, 0xC7]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100004a86)
      (jcc_rel8_effect_step 0x100004a86 2 0xc7) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100004a86)
      (jcc_rel8_effect_exact 0x100004a86 2 0xc7) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned4a86 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4a86 wide).off (op4a86 wide).raw := by
  change Slice image 0x4a86 [0x72, 0xC7]
  exact sectionAt (by decide +kernel)

noncomputable def op4a88 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4a88 [0x4C, 0x89, 0x55, 0xB8]
    (mov_m64_r64_effect_step_data 0x100004a88 0x4c (by decide) 2 (.base 5 (.d8 0xb8)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x100004a88 0x4c (by decide) 2 (.base 5 (.d8 0xb8)) (by decide) (by decide) (by decide))

theorem pinned4a88 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4a88 wide).off (op4a88 wide).raw := by
  change Slice image 0x4a88 [0x4C, 0x89, 0x55, 0xB8]
  exact sectionAt (by decide +kernel)

noncomputable def op4a8c [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4a8c [0x4C, 0x89, 0x4D, 0xC0]
    (mov_m64_r64_effect_step_data 0x100004a8c 0x4c (by decide) 1 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x100004a8c 0x4c (by decide) 1 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide))

theorem pinned4a8c [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4a8c wide).off (op4a8c wide).raw := by
  change Slice image 0x4a8c [0x4C, 0x89, 0x4D, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op4a90 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4a90 [0xE8, 0xCF, 0xB6, 0xFF, 0xFF]
    (call_rel32_effect_step_data 0x100004a90 0xffffb6cf (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x100004a90 0xffffb6cf (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned4a90 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4a90 wide).off (op4a90 wide).raw := by
  change Slice image 0x4a90 [0xE8, 0xCF, 0xB6, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op4a95 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4a95 [0x48, 0x2B, 0x45, 0xC0]
    (sub_r64_m64_effect_step_data 0x100004a95 0x48 (by decide) 0 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide))
    (sub_r64_m64_effect_exact_data 0x100004a95 0x48 (by decide) 0 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide))

theorem pinned4a95 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4a95 wide).off (op4a95 wide).raw := by
  change Slice image 0x4a95 [0x48, 0x2B, 0x45, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op4a99 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4a99 [0x0F, 0x92, 0xC1]
    (StepEffect.atFlags fun c => (setcc_r8_effect_step 0x100004a99 2 0xc1 (by decide) (by decide) c))
    (StepExact.atFlags fun c => (setcc_r8_effect_exact 0x100004a99 2 0xc1 (by decide) (by decide) c))

theorem pinned4a99 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4a99 wide).off (op4a99 wide).raw := by
  change Slice image 0x4a99 [0x0F, 0x92, 0xC1]
  exact sectionAt (by decide +kernel)

noncomputable def op4a9c [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4a9c [0x0A, 0x4D, 0xD7]
    (or_r8_m8_effect_step_data 0x100004a9c 1 (by decide) (.base 5 (.d8 0xd7)) (by decide) (by decide) (by decide))
    (or_r8_m8_effect_exact_data 0x100004a9c 1 (by decide) (.base 5 (.d8 0xd7)) (by decide) (by decide) (by decide))

theorem pinned4a9c [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4a9c wide).off (op4a9c wide).raw := by
  change Slice image 0x4a9c [0x0A, 0x4D, 0xD7]
  exact sectionAt (by decide +kernel)

noncomputable def op4a9f (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4a9f [0x80, 0xF9, 0x01]
    (cmp_r8_imm8_effect_step 0x100004a9f 0xf9 1 (by decide) (by decide) (by decide))
    (cmp_r8_imm8_effect_exact 0x100004a9f 0xf9 1 (by decide) (by decide) (by decide))

theorem pinned4a9f (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4a9f wide).off (op4a9f wide).raw := by
  change Slice image 0x4a9f [0x80, 0xF9, 0x01]
  exact sectionAt (by decide +kernel)

noncomputable def op4aa2 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4aa2 [0x0F, 0x84, 0x4E, 0x01, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100004aa2)
      (jcc_rel32_effect_step 0x100004aa2 4 0x14e) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100004aa2)
      (jcc_rel32_effect_exact 0x100004aa2 4 0x14e) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned4aa2 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4aa2 wide).off (op4aa2 wide).raw := by
  change Slice image 0x4aa2 [0x0F, 0x84, 0x4E, 0x01, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op4aa8 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4aa8 [0xEB, 0x0b]
    (jmp_rel8_effect_step_data 0x100004aa8 0x0b (Nat.lt_of_lt_of_le (by decide) wide))
    (jmp_rel8_effect_exact_data 0x100004aa8 0x0b (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned4aa8 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4aa8 wide).off (op4aa8 wide).raw := by
  change Slice image 0x4aa8 [0xEB, 0x0b]
  exact sectionAt (by decide +kernel)

noncomputable def op4ab5 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4ab5 [0x4C, 0x89, 0xFF]
    (mov_r64_r64_effect_step 0x100004ab5 0x4c 0xff (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100004ab5 0x4c 0xff (by decide) (by decide))

theorem pinned4ab5 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4ab5 wide).off (op4ab5 wide).raw := by
  change Slice image 0x4ab5 [0x4C, 0x89, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op4ab8 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4ab8 [0x44, 0x89, 0xE6]
    (mov_r32_r32_rex_effect_step 0x100004ab8 0x44 0xe6 (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x100004ab8 0x44 0xe6 (by decide) (by decide))

theorem pinned4ab8 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4ab8 wide).off (op4ab8 wide).raw := by
  change Slice image 0x4ab8 [0x44, 0x89, 0xE6]
  exact sectionAt (by decide +kernel)

noncomputable def op4abb [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4abb [0xE8, 0xEA, 0xD8, 0xFF, 0xFF]
    (call_rel32_effect_step_data 0x100004abb 0xffffd8ea (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x100004abb 0xffffd8ea (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned4abb [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4abb wide).off (op4abb wide).raw := by
  change Slice image 0x4abb [0xE8, 0xEA, 0xD8, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op4ac0 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4ac0 [0x41, 0x89, 0xD4]
    (mov_r32_r32_rex_effect_step 0x100004ac0 0x41 0xd4 (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x100004ac0 0x41 0xd4 (by decide) (by decide))

theorem pinned4ac0 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4ac0 wide).off (op4ac0 wide).raw := by
  change Slice image 0x4ac0 [0x41, 0x89, 0xD4]
  exact sectionAt (by decide +kernel)

noncomputable def op4ac3 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4ac3 [0x41, 0x8D, 0x4C, 0x24, 0xFF]
    (lea_r32_rex_effect_step 0x100004ac3 0x41 (by decide) 1 (.sib 12 none 0 (.d8 0xff)) (by decide) (by decide) (by decide))
    (lea_r32_rex_effect_exact 0x100004ac3 0x41 (by decide) 1 (.sib 12 none 0 (.d8 0xff)) (by decide) (by decide) (by decide))

theorem pinned4ac3 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4ac3 wide).off (op4ac3 wide).raw := by
  change Slice image 0x4ac3 [0x41, 0x8D, 0x4C, 0x24, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op4ac8 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4ac8 [0x3B, 0x4D, 0xCC]
    (cmp_r32_m32_effect_step_data 0x100004ac8 1 (.base 5 (.d8 0xcc)) (by decide) (by decide) (by decide))
    (cmp_r32_m32_effect_exact_data 0x100004ac8 1 (.base 5 (.d8 0xcc)) (by decide) (by decide) (by decide))

theorem pinned4ac8 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4ac8 wide).off (op4ac8 wide).raw := by
  change Slice image 0x4ac8 [0x3B, 0x4D, 0xCC]
  exact sectionAt (by decide +kernel)

noncomputable def op4acb [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4acb [0x0F, 0x83, 0x25, 0x01, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100004acb)
      (jcc_rel32_effect_step 0x100004acb 3 0x125) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100004acb)
      (jcc_rel32_effect_exact 0x100004acb 3 0x125) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned4acb [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4acb wide).off (op4acb wide).raw := by
  change Slice image 0x4acb [0x0F, 0x83, 0x25, 0x01, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op4ad1 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4ad1 [0x48, 0x8D, 0x3D, 0xCC, 0x2E, 0xDE, 0x00]
    (lea_r64_effect_step 0x100004ad1 0x48 (by decide) 7 (.rip 0xde2ecc) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100004ad1 0x48 (by decide) 7 (.rip 0xde2ecc) (by decide) (by decide) (by decide))

theorem pinned4ad1 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4ad1 wide).off (op4ad1 wide).raw := by
  change Slice image 0x4ad1 [0x48, 0x8D, 0x3D, 0xCC, 0x2E, 0xDE, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op4ad8 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4ad8 [0x48, 0x89, 0xC6]
    (mov_r64_r64_effect_step 0x100004ad8 0x48 0xc6 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100004ad8 0x48 0xc6 (by decide) (by decide))

theorem pinned4ad8 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4ad8 wide).off (op4ad8 wide).raw := by
  change Slice image 0x4ad8 [0x48, 0x89, 0xC6]
  exact sectionAt (by decide +kernel)

noncomputable def op4adb (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4adb [0x44, 0x89, 0xE2]
    (mov_r32_r32_rex_effect_step 0x100004adb 0x44 0xe2 (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x100004adb 0x44 0xe2 (by decide) (by decide))

theorem pinned4adb (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4adb wide).off (op4adb wide).raw := by
  change Slice image 0x4adb [0x44, 0x89, 0xE2]
  exact sectionAt (by decide +kernel)

noncomputable def op4ade (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4ade [0x48, 0x8D, 0x1D, 0xCB, 0x32, 0xFE, 0x00]
    (lea_r64_effect_step 0x100004ade 0x48 (by decide) 3 (.rip 0xfe32cb) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100004ade 0x48 (by decide) 3 (.rip 0xfe32cb) (by decide) (by decide) (by decide))

theorem pinned4ade (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4ade wide).off (op4ade wide).raw := by
  change Slice image 0x4ade [0x48, 0x8D, 0x1D, 0xCB, 0x32, 0xFE, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op4ae5 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4ae5 [0x48, 0x89, 0xD9]
    (mov_r64_r64_effect_step 0x100004ae5 0x48 0xd9 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100004ae5 0x48 0xd9 (by decide) (by decide))

theorem pinned4ae5 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4ae5 wide).off (op4ae5 wide).raw := by
  change Slice image 0x4ae5 [0x48, 0x89, 0xD9]
  exact sectionAt (by decide +kernel)

noncomputable def op4ae8 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4ae8 [0xE8, 0x95, 0xCF, 0xFF, 0xFF]
    (call_rel32_effect_step_data 0x100004ae8 0xffffcf95 (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x100004ae8 0xffffcf95 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned4ae8 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4ae8 wide).off (op4ae8 wide).raw := by
  change Slice image 0x4ae8 [0xE8, 0x95, 0xCF, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op4aed (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4aed [0x85, 0xC0]
    (test_r32_r32_effect_step 0x100004aed 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x100004aed 0xc0 (by decide))

theorem pinned4aed (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4aed wide).off (op4aed wide).raw := by
  change Slice image 0x4aed [0x85, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op4aef [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4aef [0x0F, 0x84, 0x01, 0x01, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100004aef)
      (jcc_rel32_effect_step 0x100004aef 4 0x101) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100004aef)
      (jcc_rel32_effect_exact 0x100004aef 4 0x101) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned4aef [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4aef wide).off (op4aef wide).raw := by
  change Slice image 0x4aef [0x0F, 0x84, 0x01, 0x01, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op4af5 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4af5 [0x48, 0x89, 0xDF]
    (mov_r64_r64_effect_step 0x100004af5 0x48 0xdf (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100004af5 0x48 0xdf (by decide) (by decide))

theorem pinned4af5 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4af5 wide).off (op4af5 wide).raw := by
  change Slice image 0x4af5 [0x48, 0x89, 0xDF]
  exact sectionAt (by decide +kernel)

noncomputable def op4af8 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4af8 [0x89, 0xC6]
    (mov_r32_r32_effect_step 0x100004af8 0xc6 (by decide))
    (mov_r32_r32_effect_exact 0x100004af8 0xc6 (by decide))

theorem pinned4af8 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4af8 wide).off (op4af8 wide).raw := by
  change Slice image 0x4af8 [0x89, 0xC6]
  exact sectionAt (by decide +kernel)

noncomputable def op4afa [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4afa [0xE8, 0xC8, 0xE0, 0xFF, 0xFF]
    (call_rel32_effect_step_data 0x100004afa 0xffffe0c8 (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x100004afa 0xffffe0c8 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned4afa [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4afa wide).off (op4afa wide).raw := by
  change Slice image 0x4afa [0xE8, 0xC8, 0xE0, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op4aff (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4aff [0x85, 0xD2]
    (test_r32_r32_effect_step 0x100004aff 0xd2 (by decide))
    (test_r32_r32_effect_exact 0x100004aff 0xd2 (by decide))

theorem pinned4aff (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4aff wide).off (op4aff wide).raw := by
  change Slice image 0x4aff [0x85, 0xD2]
  exact sectionAt (by decide +kernel)

noncomputable def op4b01 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4b01 [0x0F, 0x84, 0xEF, 0x00, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100004b01)
      (jcc_rel32_effect_step 0x100004b01 4 0xef) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100004b01)
      (jcc_rel32_effect_exact 0x100004b01 4 0xef) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned4b01 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4b01 wide).off (op4b01 wide).raw := by
  change Slice image 0x4b01 [0x0F, 0x84, 0xEF, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op4b07 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4b07 [0x49, 0x89, 0xC0]
    (mov_r64_r64_effect_step 0x100004b07 0x49 0xc0 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100004b07 0x49 0xc0 (by decide) (by decide))

theorem pinned4b07 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4b07 wide).off (op4b07 wide).raw := by
  change Slice image 0x4b07 [0x49, 0x89, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op4b0a (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4b0a [0x41, 0x89, 0xD1]
    (mov_r32_r32_rex_effect_step 0x100004b0a 0x41 0xd1 (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x100004b0a 0x41 0xd1 (by decide) (by decide))

theorem pinned4b0a (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4b0a wide).off (op4b0a wide).raw := by
  change Slice image 0x4b0a [0x41, 0x89, 0xD1]
  exact sectionAt (by decide +kernel)

noncomputable def op4b0d [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4b0d [0x8B, 0x5D, 0xCC]
    (mov_r32_m32_low_effect_step_data 0x100004b0d 3 (.base 5 (.d8 0xcc)) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x100004b0d 3 (.base 5 (.d8 0xcc)) (by decide) (by decide) (by decide))

theorem pinned4b0d [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4b0d wide).off (op4b0d wide).raw := by
  change Slice image 0x4b0d [0x8B, 0x5D, 0xCC]
  exact sectionAt (by decide +kernel)

noncomputable def op4b10 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4b10 [0x44, 0x29, 0xE3]
    (sub_r32_r32_rex_effect_step 0x100004b10 0x44 0xe3 (by decide) (by decide))
    (sub_r32_r32_rex_effect_exact 0x100004b10 0x44 0xe3 (by decide) (by decide))

theorem pinned4b10 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4b10 wide).off (op4b10 wide).raw := by
  change Slice image 0x4b10 [0x44, 0x29, 0xE3]
  exact sectionAt (by decide +kernel)

noncomputable def op4b13 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4b13 [0x41, 0x89, 0xDC]
    (mov_r32_r32_rex_effect_step 0x100004b13 0x41 0xdc (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x100004b13 0x41 0xdc (by decide) (by decide))

theorem pinned4b13 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4b13 wide).off (op4b13 wide).raw := by
  change Slice image 0x4b13 [0x41, 0x89, 0xDC]
  exact sectionAt (by decide +kernel)

noncomputable def op4b16 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4b16 [0xC6, 0x45, 0xD2, 0x11]
    (mov_m8_imm8_effect_step_data 0x100004b16 (.base 5 (.d8 0xd2)) (by decide) (by decide) (by decide) 0x11)
    (mov_m8_imm8_effect_exact_data 0x100004b16 (.base 5 (.d8 0xd2)) (by decide) (by decide) (by decide) 0x11)

theorem pinned4b16 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4b16 wide).off (op4b16 wide).raw := by
  change Slice image 0x4b16 [0xC6, 0x45, 0xD2, 0x11]
  exact sectionAt (by decide +kernel)

noncomputable def op4b1a (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4b1a [0x48, 0x8D, 0x45, 0xD3]
    (lea_r64_effect_step 0x100004b1a 0x48 (by decide) 0 (.base 5 (.d8 0xd3)) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100004b1a 0x48 (by decide) 0 (.base 5 (.d8 0xd3)) (by decide) (by decide) (by decide))

theorem pinned4b1a (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4b1a wide).off (op4b1a wide).raw := by
  change Slice image 0x4b1a [0x48, 0x8D, 0x45, 0xD3]
  exact sectionAt (by decide +kernel)

noncomputable def op4b1e (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4b1e [0x31, 0xC9]
    (xor_r32_r32_effect_step 0x100004b1e 0xc9 (by decide))
    (xor_r32_r32_effect_exact 0x100004b1e 0xc9 (by decide))

theorem pinned4b1e (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4b1e wide).off (op4b1e wide).raw := by
  change Slice image 0x4b1e [0x31, 0xC9]
  exact sectionAt (by decide +kernel)

noncomputable def op4b20 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4b20 [0x44, 0x89, 0xCA]
    (mov_r32_r32_rex_effect_step 0x100004b20 0x44 0xca (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x100004b20 0x44 0xca (by decide) (by decide))

theorem pinned4b20 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4b20 wide).off (op4b20 wide).raw := by
  change Slice image 0x4b20 [0x44, 0x89, 0xCA]
  exact sectionAt (by decide +kernel)

noncomputable def op4b23 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4b23 [0xD3, 0xEA]
    (shr_r32_cl_effect_step 0x100004b23 0xea (by decide) (by decide))
    (shr_r32_cl_effect_exact 0x100004b23 0xea (by decide) (by decide))

theorem pinned4b23 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4b23 wide).off (op4b23 wide).raw := by
  change Slice image 0x4b23 [0xD3, 0xEA]
  exact sectionAt (by decide +kernel)

noncomputable def op4b25 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4b25 [0x88, 0x10]
    (mov_m8_r8_effect_step_data 0x100004b25 2 (by decide) (.base 0 .none) (by decide) (by decide) (by decide))
    (mov_m8_r8_effect_exact_data 0x100004b25 2 (by decide) (.base 0 .none) (by decide) (by decide) (by decide))

theorem pinned4b25 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4b25 wide).off (op4b25 wide).raw := by
  change Slice image 0x4b25 [0x88, 0x10]
  exact sectionAt (by decide +kernel)

noncomputable def op4b27 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4b27 [0x48, 0x83, 0xC1, 0x08]
    (add_r64_imm8_effect_step 0x100004b27 0x48 0xc1 0x8 (by decide) (by decide) (by decide))
    (add_r64_imm8_effect_exact 0x100004b27 0x48 0xc1 0x8 (by decide) (by decide) (by decide))

theorem pinned4b27 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4b27 wide).off (op4b27 wide).raw := by
  change Slice image 0x4b27 [0x48, 0x83, 0xC1, 0x08]
  exact sectionAt (by decide +kernel)

noncomputable def op4b2b (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4b2b [0x48, 0xFF, 0xC0]
    (inc_r64_effect_step 0x100004b2b 0x48 0xc0 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x100004b2b 0x48 0xc0 (by decide) (by decide) (by decide))

theorem pinned4b2b (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4b2b wide).off (op4b2b wide).raw := by
  change Slice image 0x4b2b [0x48, 0xFF, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op4b2e (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4b2e [0x48, 0x83, 0xF9, 0x20]
    (cmp_r64_imm8_effect_step 0x100004b2e 0x48 0xf9 0x20 (by decide) (by decide) (by decide))
    (cmp_r64_imm8_effect_exact 0x100004b2e 0x48 0xf9 0x20 (by decide) (by decide) (by decide))

theorem pinned4b2e (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4b2e wide).off (op4b2e wide).raw := by
  change Slice image 0x4b2e [0x48, 0x83, 0xF9, 0x20]
  exact sectionAt (by decide +kernel)

noncomputable def op4b32 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4b32 [0x75, 0xEC]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100004b32)
      (jcc_rel8_effect_step 0x100004b32 5 0xec) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100004b32)
      (jcc_rel8_effect_exact 0x100004b32 5 0xec) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned4b32 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4b32 wide).off (op4b32 wide).raw := by
  change Slice image 0x4b32 [0x75, 0xEC]
  exact sectionAt (by decide +kernel)

noncomputable def op4b34 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4b34 [0x45, 0x31, 0xD2]
    (xor_r32_r32_rex_effect_step 0x100004b34 0x45 0xd2 (by decide) (by decide))
    (xor_r32_r32_rex_effect_exact 0x100004b34 0x45 0xd2 (by decide) (by decide))

theorem pinned4b34 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4b34 wide).off (op4b34 wide).raw := by
  change Slice image 0x4b34 [0x45, 0x31, 0xD2]
  exact sectionAt (by decide +kernel)

noncomputable def op4b37 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4b37 [0xBA, 0x05, 0x00, 0x00, 0x00]
    (mov_r32_imm32_effect_step 0x100004b37 0xba (by decide) 0x5)
    (mov_r32_imm32_effect_exact 0x100004b37 0xba (by decide) 0x5)

theorem pinned4b37 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4b37 wide).off (op4b37 wide).raw := by
  change Slice image 0x4b37 [0xBA, 0x05, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op4b3c (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4b3c [0x44, 0x29, 0xD2]
    (sub_r32_r32_rex_effect_step 0x100004b3c 0x44 0xd2 (by decide) (by decide))
    (sub_r32_r32_rex_effect_exact 0x100004b3c 0x44 0xd2 (by decide) (by decide))

theorem pinned4b3c (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4b3c wide).off (op4b3c wide).raw := by
  change Slice image 0x4b3c [0x44, 0x29, 0xD2]
  exact sectionAt (by decide +kernel)

noncomputable def op4b3f (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4b3f [0x44, 0x89, 0xD0]
    (mov_r32_r32_rex_effect_step 0x100004b3f 0x44 0xd0 (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x100004b3f 0x44 0xd0 (by decide) (by decide))

theorem pinned4b3f (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4b3f wide).off (op4b3f wide).raw := by
  change Slice image 0x4b3f [0x44, 0x89, 0xD0]
  exact sectionAt (by decide +kernel)

noncomputable def op4b42 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4b42 [0x48, 0x8D, 0x34, 0x28]
    (lea_r64_effect_step 0x100004b42 0x48 (by decide) 6 (.sib 0 (some 5) 0 .none) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100004b42 0x48 (by decide) 6 (.sib 0 (some 5) 0 .none) (by decide) (by decide) (by decide))

theorem pinned4b42 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4b42 wide).off (op4b42 wide).raw := by
  change Slice image 0x4b42 [0x48, 0x8D, 0x34, 0x28]
  exact sectionAt (by decide +kernel)

noncomputable def op4b46 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4b46 [0x48, 0x83, 0xC6, 0xD2]
    (add_r64_imm8_effect_step 0x100004b46 0x48 0xc6 0xd2 (by decide) (by decide) (by decide))
    (add_r64_imm8_effect_exact 0x100004b46 0x48 0xc6 0xd2 (by decide) (by decide) (by decide))

theorem pinned4b46 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4b46 wide).off (op4b46 wide).raw := by
  change Slice image 0x4b46 [0x48, 0x83, 0xC6, 0xD2]
  exact sectionAt (by decide +kernel)

noncomputable def op4b4a (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4b4a [0xBF, 0x01, 0x00, 0x00, 0x00]
    (mov_r32_imm32_effect_step 0x100004b4a 0xbf (by decide) 0x1)
    (mov_r32_imm32_effect_exact 0x100004b4a 0xbf (by decide) 0x1)

theorem pinned4b4a (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4b4a wide).off (op4b4a wide).raw := by
  change Slice image 0x4b4a [0xBF, 0x01, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op4b4f (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4b4f [0xB8, 0x01, 0x00, 0x00, 0x00]
    (mov_r32_imm32_effect_step 0x100004b4f 0xb8 (by decide) 0x1)
    (mov_r32_imm32_effect_exact 0x100004b4f 0xb8 (by decide) 0x1)

theorem pinned4b4f (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4b4f wide).off (op4b4f wide).raw := by
  change Slice image 0x4b4f [0xB8, 0x01, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

omit [Bindings] in
theorem pinned4b54 : Slice image 0x4b54 [0x0F, 0x05] :=
  sectionAt (by decide +kernel)

noncomputable def op4b56 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4b56 [0x48, 0x85, 0xC0]
    (test_r64_r64_effect_step 0x100004b56 0x48 0xc0 (by decide) (by decide))
    (test_r64_r64_effect_exact 0x100004b56 0x48 0xc0 (by decide) (by decide))

theorem pinned4b56 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4b56 wide).off (op4b56 wide).raw := by
  change Slice image 0x4b56 [0x48, 0x85, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op4b59 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4b59 [0x7E, 0x78]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100004b59)
      (jcc_rel8_effect_step 0x100004b59 14 0x78) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100004b59)
      (jcc_rel8_effect_exact 0x100004b59 14 0x78) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned4b59 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4b59 wide).off (op4b59 wide).raw := by
  change Slice image 0x4b59 [0x7E, 0x78]
  exact sectionAt (by decide +kernel)

noncomputable def op4b5b (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4b5b [0x48, 0x39, 0xD0]
    (cmp_r64_r64_effect_step 0x100004b5b 0x48 0xd0 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x100004b5b 0x48 0xd0 (by decide) (by decide))

theorem pinned4b5b (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4b5b wide).off (op4b5b wide).raw := by
  change Slice image 0x4b5b [0x48, 0x39, 0xD0]
  exact sectionAt (by decide +kernel)

noncomputable def op4b5e [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4b5e [0x7F, 0x73]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100004b5e)
      (jcc_rel8_effect_step 0x100004b5e 15 0x73) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100004b5e)
      (jcc_rel8_effect_exact 0x100004b5e 15 0x73) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned4b5e [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4b5e wide).off (op4b5e wide).raw := by
  change Slice image 0x4b5e [0x7F, 0x73]
  exact sectionAt (by decide +kernel)

noncomputable def op4b60 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4b60 [0x41, 0x01, 0xC2]
    (add_r32_r32_rex_effect_step 0x100004b60 0x41 0xc2 (by decide) (by decide))
    (add_r32_r32_rex_effect_exact 0x100004b60 0x41 0xc2 (by decide) (by decide))

theorem pinned4b60 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4b60 wide).off (op4b60 wide).raw := by
  change Slice image 0x4b60 [0x41, 0x01, 0xC2]
  exact sectionAt (by decide +kernel)

noncomputable def op4b63 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4b63 [0x41, 0x83, 0xFA, 0x05]
    (cmp_r32_imm8_rex_effect_step 0x100004b63 0x41 0xfa 0x5 (by decide) (by decide) (by decide))
    (cmp_r32_imm8_rex_effect_exact 0x100004b63 0x41 0xfa 0x5 (by decide) (by decide) (by decide))

theorem pinned4b63 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4b63 wide).off (op4b63 wide).raw := by
  change Slice image 0x4b63 [0x41, 0x83, 0xFA, 0x05]
  exact sectionAt (by decide +kernel)

noncomputable def op4b67 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4b67 [0x72, 0xCE]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100004b67)
      (jcc_rel8_effect_step 0x100004b67 2 0xce) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100004b67)
      (jcc_rel8_effect_exact 0x100004b67 2 0xce) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned4b67 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4b67 wide).off (op4b67 wide).raw := by
  change Slice image 0x4b67 [0x72, 0xCE]
  exact sectionAt (by decide +kernel)

noncomputable def op4b69 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4b69 [0x45, 0x31, 0xD2]
    (xor_r32_r32_rex_effect_step 0x100004b69 0x45 0xd2 (by decide) (by decide))
    (xor_r32_r32_rex_effect_exact 0x100004b69 0x45 0xd2 (by decide) (by decide))

theorem pinned4b69 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4b69 wide).off (op4b69 wide).raw := by
  change Slice image 0x4b69 [0x45, 0x31, 0xD2]
  exact sectionAt (by decide +kernel)

noncomputable def op4b6c (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4b6c [0x44, 0x89, 0xCA]
    (mov_r32_r32_rex_effect_step 0x100004b6c 0x44 0xca (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x100004b6c 0x44 0xca (by decide) (by decide))

theorem pinned4b6c (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4b6c wide).off (op4b6c wide).raw := by
  change Slice image 0x4b6c [0x44, 0x89, 0xCA]
  exact sectionAt (by decide +kernel)

noncomputable def op4b6f (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4b6f [0x44, 0x29, 0xD2]
    (sub_r32_r32_rex_effect_step 0x100004b6f 0x44 0xd2 (by decide) (by decide))
    (sub_r32_r32_rex_effect_exact 0x100004b6f 0x44 0xd2 (by decide) (by decide))

theorem pinned4b6f (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4b6f wide).off (op4b6f wide).raw := by
  change Slice image 0x4b6f [0x44, 0x29, 0xD2]
  exact sectionAt (by decide +kernel)

noncomputable def op4b72 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4b72 [0x44, 0x39, 0xF2]
    (cmp_r32_r32_rex_effect_step 0x100004b72 0x44 0xf2 (by decide) (by decide))
    (cmp_r32_r32_rex_effect_exact 0x100004b72 0x44 0xf2 (by decide) (by decide))

theorem pinned4b72 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4b72 wide).off (op4b72 wide).raw := by
  change Slice image 0x4b72 [0x44, 0x39, 0xF2]
  exact sectionAt (by decide +kernel)

noncomputable def op4b75 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4b75 [0x41, 0x0F, 0x43, 0xD6]
    (StepEffect.atFlags fun c => (cmov_r32_r32_rex_effect_step 0x100004b75 3 0x41 (by decide) 0xd6 (by decide) c))
    (StepExact.atFlags fun c => (cmov_r32_r32_rex_effect_exact 0x100004b75 3 0x41 (by decide) 0xd6 (by decide) c))

theorem pinned4b75 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4b75 wide).off (op4b75 wide).raw := by
  change Slice image 0x4b75 [0x41, 0x0F, 0x43, 0xD6]
  exact sectionAt (by decide +kernel)

noncomputable def op4b79 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4b79 [0x44, 0x89, 0xD6]
    (mov_r32_r32_rex_effect_step 0x100004b79 0x44 0xd6 (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x100004b79 0x44 0xd6 (by decide) (by decide))

theorem pinned4b79 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4b79 wide).off (op4b79 wide).raw := by
  change Slice image 0x4b79 [0x44, 0x89, 0xD6]
  exact sectionAt (by decide +kernel)

noncomputable def op4b7c (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4b7c [0x4C, 0x01, 0xC6]
    (add_r64_r64_effect_step 0x100004b7c 0x4c 0xc6 (by decide) (by decide))
    (add_r64_r64_effect_exact 0x100004b7c 0x4c 0xc6 (by decide) (by decide))

theorem pinned4b7c (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4b7c wide).off (op4b7c wide).raw := by
  change Slice image 0x4b7c [0x4C, 0x01, 0xC6]
  exact sectionAt (by decide +kernel)

noncomputable def op4b7f (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4b7f [0xBF, 0x01, 0x00, 0x00, 0x00]
    (mov_r32_imm32_effect_step 0x100004b7f 0xbf (by decide) 0x1)
    (mov_r32_imm32_effect_exact 0x100004b7f 0xbf (by decide) 0x1)

theorem pinned4b7f (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4b7f wide).off (op4b7f wide).raw := by
  change Slice image 0x4b7f [0xBF, 0x01, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op4b84 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4b84 [0xB8, 0x01, 0x00, 0x00, 0x00]
    (mov_r32_imm32_effect_step 0x100004b84 0xb8 (by decide) 0x1)
    (mov_r32_imm32_effect_exact 0x100004b84 0xb8 (by decide) 0x1)

theorem pinned4b84 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4b84 wide).off (op4b84 wide).raw := by
  change Slice image 0x4b84 [0xB8, 0x01, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

omit [Bindings] in
theorem pinned4b89 : Slice image 0x4b89 [0x0F, 0x05] :=
  sectionAt (by decide +kernel)

noncomputable def op4b8b (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4b8b [0x48, 0x85, 0xC0]
    (test_r64_r64_effect_step 0x100004b8b 0x48 0xc0 (by decide) (by decide))
    (test_r64_r64_effect_exact 0x100004b8b 0x48 0xc0 (by decide) (by decide))

theorem pinned4b8b (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4b8b wide).off (op4b8b wide).raw := by
  change Slice image 0x4b8b [0x48, 0x85, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op4b8e [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4b8e [0x7E, 0x43]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100004b8e)
      (jcc_rel8_effect_step 0x100004b8e 14 0x43) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100004b8e)
      (jcc_rel8_effect_exact 0x100004b8e 14 0x43) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned4b8e [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4b8e wide).off (op4b8e wide).raw := by
  change Slice image 0x4b8e [0x7E, 0x43]
  exact sectionAt (by decide +kernel)

noncomputable def op4b90 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4b90 [0x48, 0x39, 0xD0]
    (cmp_r64_r64_effect_step 0x100004b90 0x48 0xd0 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x100004b90 0x48 0xd0 (by decide) (by decide))

theorem pinned4b90 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4b90 wide).off (op4b90 wide).raw := by
  change Slice image 0x4b90 [0x48, 0x39, 0xD0]
  exact sectionAt (by decide +kernel)

noncomputable def op4b93 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4b93 [0x7F, 0x3E]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100004b93)
      (jcc_rel8_effect_step 0x100004b93 15 0x3e) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100004b93)
      (jcc_rel8_effect_exact 0x100004b93 15 0x3e) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned4b93 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4b93 wide).off (op4b93 wide).raw := by
  change Slice image 0x4b93 [0x7F, 0x3E]
  exact sectionAt (by decide +kernel)

noncomputable def op4b95 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4b95 [0x41, 0x01, 0xC2]
    (add_r32_r32_rex_effect_step 0x100004b95 0x41 0xc2 (by decide) (by decide))
    (add_r32_r32_rex_effect_exact 0x100004b95 0x41 0xc2 (by decide) (by decide))

theorem pinned4b95 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4b95 wide).off (op4b95 wide).raw := by
  change Slice image 0x4b95 [0x41, 0x01, 0xC2]
  exact sectionAt (by decide +kernel)

noncomputable def op4b98 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4b98 [0x45, 0x39, 0xCA]
    (cmp_r32_r32_rex_effect_step 0x100004b98 0x45 0xca (by decide) (by decide))
    (cmp_r32_r32_rex_effect_exact 0x100004b98 0x45 0xca (by decide) (by decide))

theorem pinned4b98 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4b98 wide).off (op4b98 wide).raw := by
  change Slice image 0x4b98 [0x45, 0x39, 0xCA]
  exact sectionAt (by decide +kernel)

noncomputable def op4b9b [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4b9b [0x72, 0xCF]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100004b9b)
      (jcc_rel8_effect_step 0x100004b9b 2 0xcf) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100004b9b)
      (jcc_rel8_effect_exact 0x100004b9b 2 0xcf) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned4b9b [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4b9b wide).off (op4b9b wide).raw := by
  change Slice image 0x4b9b [0x72, 0xCF]
  exact sectionAt (by decide +kernel)

noncomputable def op4b9d [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4b9d [0xE8, 0xA6, 0xE3, 0xFF, 0xFF]
    (call_rel32_effect_step_data 0x100004b9d 0xffffe3a6 (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x100004b9d 0xffffe3a6 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned4b9d [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4b9d wide).off (op4b9d wide).raw := by
  change Slice image 0x4b9d [0xE8, 0xA6, 0xE3, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op4ba2 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4ba2 [0x85, 0xC0]
    (test_r32_r32_effect_step 0x100004ba2 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x100004ba2 0xc0 (by decide))

theorem pinned4ba2 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4ba2 wide).off (op4ba2 wide).raw := by
  change Slice image 0x4ba2 [0x85, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op4ba4 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4ba4 [0x4C, 0x8B, 0x55, 0xB8]
    (mov_r64_m64_effect_step_data 0x100004ba4 0x4c (by decide) 2 (.base 5 (.d8 0xb8)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x100004ba4 0x4c (by decide) 2 (.base 5 (.d8 0xb8)) (by decide) (by decide) (by decide))

theorem pinned4ba4 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4ba4 wide).off (op4ba4 wide).raw := by
  change Slice image 0x4ba4 [0x4C, 0x8B, 0x55, 0xB8]
  exact sectionAt (by decide +kernel)

noncomputable def op4ba8 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4ba8 [0x75, 0x60]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100004ba8)
      (jcc_rel8_effect_step 0x100004ba8 5 0x60) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100004ba8)
      (jcc_rel8_effect_exact 0x100004ba8 5 0x60) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned4ba8 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4ba8 wide).off (op4ba8 wide).raw := by
  change Slice image 0x4ba8 [0x75, 0x60]
  exact sectionAt (by decide +kernel)

noncomputable def op4baa (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4baa [0x41, 0xFF, 0xC2]
    (inc_r32_rex_effect_step 0x100004baa 0x41 0xc2 (by decide) (by decide) (by decide))
    (inc_r32_rex_effect_exact 0x100004baa 0x41 0xc2 (by decide) (by decide) (by decide))

theorem pinned4baa (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4baa wide).off (op4baa wide).raw := by
  change Slice image 0x4baa [0x41, 0xFF, 0xC2]
  exact sectionAt (by decide +kernel)

noncomputable def op4bad (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4bad [0x41, 0x83, 0xFA, 0xFF]
    (cmp_r32_imm8_rex_effect_step 0x100004bad 0x41 0xfa 0xff (by decide) (by decide) (by decide))
    (cmp_r32_imm8_rex_effect_exact 0x100004bad 0x41 0xfa 0xff (by decide) (by decide) (by decide))

theorem pinned4bad (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4bad wide).off (op4bad wide).raw := by
  change Slice image 0x4bad [0x41, 0x83, 0xFA, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op4bb1 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4bb1 [0x4C, 0x8B, 0x4D, 0xC0]
    (mov_r64_m64_effect_step_data 0x100004bb1 0x4c (by decide) 1 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x100004bb1 0x4c (by decide) 1 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide))

theorem pinned4bb1 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4bb1 wide).off (op4bb1 wide).raw := by
  change Slice image 0x4bb1 [0x4C, 0x8B, 0x4D, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op4bb5 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4bb5 [0x44, 0x8A, 0x6D, 0xD7]
    (mov_r8_m8_rex_effect_step_data 0x100004bb5 0x44 (by decide) 5 (.base 5 (.d8 0xd7)) (by decide) (by decide) (by decide))
    (mov_r8_m8_rex_effect_exact_data 0x100004bb5 0x44 (by decide) 5 (.base 5 (.d8 0xd7)) (by decide) (by decide) (by decide))

theorem pinned4bb5 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4bb5 wide).off (op4bb5 wide).raw := by
  change Slice image 0x4bb5 [0x44, 0x8A, 0x6D, 0xD7]
  exact sectionAt (by decide +kernel)

noncomputable def op4bb9 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4bb9 [0x0F, 0x85, 0x2A, 0xFE, 0xFF, 0xFF]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100004bb9)
      (jcc_rel32_effect_step 0x100004bb9 5 0xfffffe2a) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100004bb9)
      (jcc_rel32_effect_exact 0x100004bb9 5 0xfffffe2a) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned4bb9 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4bb9 wide).off (op4bb9 wide).raw := by
  change Slice image 0x4bb9 [0x0F, 0x85, 0x2A, 0xFE, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op4bbf [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4bbf [0xEB, 0x41]
    (jmp_rel8_effect_step_data 0x100004bbf 0x41 (Nat.lt_of_lt_of_le (by decide) wide))
    (jmp_rel8_effect_exact_data 0x100004bbf 0x41 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned4bbf [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4bbf wide).off (op4bbf wide).raw := by
  change Slice image 0x4bbf [0xEB, 0x41]
  exact sectionAt (by decide +kernel)

noncomputable def op4bc1 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4bc1 [0x48, 0x85, 0xC0]
    (test_r64_r64_effect_step 0x100004bc1 0x48 0xc0 (by decide) (by decide))
    (test_r64_r64_effect_exact 0x100004bc1 0x48 0xc0 (by decide) (by decide))

theorem pinned4bc1 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4bc1 wide).off (op4bc1 wide).raw := by
  change Slice image 0x4bc1 [0x48, 0x85, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op4bc4 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4bc4 [0x0F, 0x95, 0xC0]
    (StepEffect.atFlags fun c => (setcc_r8_effect_step 0x100004bc4 5 0xc0 (by decide) (by decide) c))
    (StepExact.atFlags fun c => (setcc_r8_effect_exact 0x100004bc4 5 0xc0 (by decide) (by decide) c))

theorem pinned4bc4 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4bc4 wide).off (op4bc4 wide).raw := by
  change Slice image 0x4bc4 [0x0F, 0x95, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op4bc7 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4bc7 [0x45, 0x85, 0xC0]
    (test_r32_r32_rex_effect_step 0x100004bc7 0x45 0xc0 (by decide) (by decide))
    (test_r32_r32_rex_effect_exact 0x100004bc7 0x45 0xc0 (by decide) (by decide))

theorem pinned4bc7 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4bc7 wide).off (op4bc7 wide).raw := by
  change Slice image 0x4bc7 [0x45, 0x85, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op4bca (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4bca [0x0F, 0x95, 0xC1]
    (StepEffect.atFlags fun c => (setcc_r8_effect_step 0x100004bca 5 0xc1 (by decide) (by decide) c))
    (StepExact.atFlags fun c => (setcc_r8_effect_exact 0x100004bca 5 0xc1 (by decide) (by decide) c))

theorem pinned4bca (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4bca wide).off (op4bca wide).raw := by
  change Slice image 0x4bca [0x0F, 0x95, 0xC1]
  exact sectionAt (by decide +kernel)

noncomputable def op4bcd (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4bcd [0x08, 0xC1]
    (or_r8_r8_effect_step 0x100004bcd 0xc1 (by decide) (by decide) (by decide))
    (or_r8_r8_effect_exact 0x100004bcd 0xc1 (by decide) (by decide) (by decide))

theorem pinned4bcd (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4bcd wide).off (op4bcd wide).raw := by
  change Slice image 0x4bcd [0x08, 0xC1]
  exact sectionAt (by decide +kernel)

noncomputable def op4bcf (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4bcf [0x44, 0x0F, 0xB6, 0xE9]
    (movzx_r32_r8_rex_effect_step 0x100004bcf 0x44 (by decide) 0xe9 (by decide))
    (movzx_r32_r8_rex_effect_exact 0x100004bcf 0x44 (by decide) 0xe9 (by decide))

theorem pinned4bcf (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4bcf wide).off (op4bcf wide).raw := by
  change Slice image 0x4bcf [0x44, 0x0F, 0xB6, 0xE9]
  exact sectionAt (by decide +kernel)

noncomputable def op4bd3 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4bd3 [0x48, 0x8D, 0x3D, 0xCA, 0x2D, 0xDE, 0x00]
    (lea_r64_effect_step 0x100004bd3 0x48 (by decide) 7 (.rip 0xde2dca) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100004bd3 0x48 (by decide) 7 (.rip 0xde2dca) (by decide) (by decide) (by decide))

theorem pinned4bd3 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4bd3 wide).off (op4bd3 wide).raw := by
  change Slice image 0x4bd3 [0x48, 0x8D, 0x3D, 0xCA, 0x2D, 0xDE, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op4bda (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4bda [0xBE, 0x0C, 0x04, 0x00, 0x00]
    (mov_r32_imm32_effect_step 0x100004bda 0xbe (by decide) 0x40c)
    (mov_r32_imm32_effect_exact 0x100004bda 0xbe (by decide) 0x40c)

theorem pinned4bda (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4bda wide).off (op4bda wide).raw := by
  change Slice image 0x4bda [0xBE, 0x0C, 0x04, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op4bdf [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4bdf [0xE8, 0xE8, 0xCC, 0xFF, 0xFF]
    (call_rel32_effect_step_data 0x100004bdf 0xffffcce8 (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x100004bdf 0xffffcce8 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned4bdf [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4bdf wide).off (op4bdf wide).raw := by
  change Slice image 0x4bdf [0xE8, 0xE8, 0xCC, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op4be4 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4be4 [0x44, 0x89, 0xE8]
    (mov_r32_r32_rex_effect_step 0x100004be4 0x44 0xe8 (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x100004be4 0x44 0xe8 (by decide) (by decide))

theorem pinned4be4 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4be4 wide).off (op4be4 wide).raw := by
  change Slice image 0x4be4 [0x44, 0x89, 0xE8]
  exact sectionAt (by decide +kernel)

noncomputable def op4be7 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4be7 [0x48, 0x83, 0xC4, 0x28]
    (add_r64_imm8_effect_step 0x100004be7 0x48 0xc4 0x28 (by decide) (by decide) (by decide))
    (add_r64_imm8_effect_exact 0x100004be7 0x48 0xc4 0x28 (by decide) (by decide) (by decide))

theorem pinned4be7 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4be7 wide).off (op4be7 wide).raw := by
  change Slice image 0x4be7 [0x48, 0x83, 0xC4, 0x28]
  exact sectionAt (by decide +kernel)

noncomputable def op4beb [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4beb [0x5B]
    (pop_r64_effect_step_data 0x100004beb 0x5b (by decide) (by decide))
    (pop_r64_effect_exact_data 0x100004beb 0x5b (by decide))

theorem pinned4beb [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4beb wide).off (op4beb wide).raw := by
  change Slice image 0x4beb [0x5B]
  exact sectionAt (by decide +kernel)

noncomputable def op4bec [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4bec [0x41, 0x5C]
    (pop_r64_rex_effect_step_data 0x100004bec 0x41 0x5c (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x100004bec 0x41 0x5c (by decide) (by decide))

theorem pinned4bec [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4bec wide).off (op4bec wide).raw := by
  change Slice image 0x4bec [0x41, 0x5C]
  exact sectionAt (by decide +kernel)

noncomputable def op4bee [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4bee [0x41, 0x5D]
    (pop_r64_rex_effect_step_data 0x100004bee 0x41 0x5d (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x100004bee 0x41 0x5d (by decide) (by decide))

theorem pinned4bee [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4bee wide).off (op4bee wide).raw := by
  change Slice image 0x4bee [0x41, 0x5D]
  exact sectionAt (by decide +kernel)

noncomputable def op4bf0 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4bf0 [0x41, 0x5E]
    (pop_r64_rex_effect_step_data 0x100004bf0 0x41 0x5e (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x100004bf0 0x41 0x5e (by decide) (by decide))

theorem pinned4bf0 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4bf0 wide).off (op4bf0 wide).raw := by
  change Slice image 0x4bf0 [0x41, 0x5E]
  exact sectionAt (by decide +kernel)

noncomputable def op4bf2 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4bf2 [0x41, 0x5F]
    (pop_r64_rex_effect_step_data 0x100004bf2 0x41 0x5f (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x100004bf2 0x41 0x5f (by decide) (by decide))

theorem pinned4bf2 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4bf2 wide).off (op4bf2 wide).raw := by
  change Slice image 0x4bf2 [0x41, 0x5F]
  exact sectionAt (by decide +kernel)

noncomputable def op4bf4 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4bf4 [0x5D]
    (pop_r64_effect_step_data 0x100004bf4 0x5d (by decide) (by decide))
    (pop_r64_effect_exact_data 0x100004bf4 0x5d (by decide))

theorem pinned4bf4 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4bf4 wide).off (op4bf4 wide).raw := by
  change Slice image 0x4bf4 [0x5D]
  exact sectionAt (by decide +kernel)

noncomputable def op4bf5 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4bf5 [0xC3]
    (ret_effect_step_data 0x100004bf5)
    (ret_effect_exact_data 0x100004bf5)

theorem pinned4bf5 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4bf5 wide).off (op4bf5 wide).raw := by
  change Slice image 0x4bf5 [0xC3]
  exact sectionAt (by decide +kernel)

noncomputable def op4bf6 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4bf6 [0xE8, 0x14, 0x00, 0x00, 0x00]
    (call_rel32_effect_step_data 0x100004bf6 0x14 (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x100004bf6 0x14 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned4bf6 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4bf6 wide).off (op4bf6 wide).raw := by
  change Slice image 0x4bf6 [0xE8, 0x14, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op4bfb [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4bfb [0xEB, 0xD6]
    (jmp_rel8_effect_step_data 0x100004bfb 0xd6 (Nat.lt_of_lt_of_le (by decide) wide))
    (jmp_rel8_effect_exact_data 0x100004bfb 0xd6 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned4bfb [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4bfb wide).off (op4bfb wide).raw := by
  change Slice image 0x4bfb [0xEB, 0xD6]
  exact sectionAt (by decide +kernel)

noncomputable def op4bfd [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4bfd [0xE8, 0x0D, 0x00, 0x00, 0x00]
    (call_rel32_effect_step_data 0x100004bfd 0xd (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x100004bfd 0xd (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned4bfd [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4bfd wide).off (op4bfd wide).raw := by
  change Slice image 0x4bfd [0xE8, 0x0D, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op4c02 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4c02 [0x41, 0xBD, 0x01, 0x00, 0x00, 0x00]
    (mov_r32_imm32_rex_effect_step 0x100004c02 0x41 0xbd (by decide) (by decide) 0x1)
    (mov_r32_imm32_rex_effect_exact 0x100004c02 0x41 0xbd (by decide) (by decide) 0x1)

theorem pinned4c02 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4c02 wide).off (op4c02 wide).raw := by
  change Slice image 0x4c02 [0x41, 0xBD, 0x01, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op4c08 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4c08 [0xEB, 0xC9]
    (jmp_rel8_effect_step_data 0x100004c08 0xc9 (Nat.lt_of_lt_of_le (by decide) wide))
    (jmp_rel8_effect_exact_data 0x100004c08 0xc9 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned4c08 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4c08 wide).off (op4c08 wide).raw := by
  change Slice image 0x4c08 [0xEB, 0xC9]
  exact sectionAt (by decide +kernel)

noncomputable def op4c0a (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4c0a [0x45, 0x31, 0xED]
    (xor_r32_r32_rex_effect_step 0x100004c0a 0x45 0xed (by decide) (by decide))
    (xor_r32_r32_rex_effect_exact 0x100004c0a 0x45 0xed (by decide) (by decide))

theorem pinned4c0a (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4c0a wide).off (op4c0a wide).raw := by
  change Slice image 0x4c0a [0x45, 0x31, 0xED]
  exact sectionAt (by decide +kernel)

noncomputable def op4c0d [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4c0d [0xEB, 0xC4]
    (jmp_rel8_effect_step_data 0x100004c0d 0xc4 (Nat.lt_of_lt_of_le (by decide) wide))
    (jmp_rel8_effect_exact_data 0x100004c0d 0xc4 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned4c0d [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4c0d wide).off (op4c0d wide).raw := by
  change Slice image 0x4c0d [0xEB, 0xC4]
  exact sectionAt (by decide +kernel)

noncomputable def op4c0f [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4c0f [0x55]
    (push_r64_effect_step_data 0x100004c0f 0x55 (by decide))
    (push_r64_effect_exact_data 0x100004c0f 0x55 (by decide))

theorem pinned4c0f [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4c0f wide).off (op4c0f wide).raw := by
  change Slice image 0x4c0f [0x55]
  exact sectionAt (by decide +kernel)

noncomputable def op4c10 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4c10 [0x48, 0x89, 0xE5]
    (mov_r64_r64_effect_step 0x100004c10 0x48 0xe5 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100004c10 0x48 0xe5 (by decide) (by decide))

theorem pinned4c10 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4c10 wide).off (op4c10 wide).raw := by
  change Slice image 0x4c10 [0x48, 0x89, 0xE5]
  exact sectionAt (by decide +kernel)

noncomputable def op4c13 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4c13 [0x48, 0x83, 0xEC, 0x10]
    (sub_r64_imm8_effect_step 0x100004c13 0x48 0xec 0x10 (by decide) (by decide) (by decide))
    (sub_r64_imm8_effect_exact 0x100004c13 0x48 0xec 0x10 (by decide) (by decide) (by decide))

theorem pinned4c13 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4c13 wide).off (op4c13 wide).raw := by
  change Slice image 0x4c13 [0x48, 0x83, 0xEC, 0x10]
  exact sectionAt (by decide +kernel)

noncomputable def op4c17 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4c17 [0xC6, 0x45, 0xFC, 0x00]
    (mov_m8_imm8_effect_step_data 0x100004c17 (.base 5 (.d8 0xfc)) (by decide) (by decide) (by decide) 0x0)
    (mov_m8_imm8_effect_exact_data 0x100004c17 (.base 5 (.d8 0xfc)) (by decide) (by decide) (by decide) 0x0)

theorem pinned4c17 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4c17 wide).off (op4c17 wide).raw := by
  change Slice image 0x4c17 [0xC6, 0x45, 0xFC, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op4c1b [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4c1b [0xC7, 0x45, 0xF8, 0x12, 0x00, 0x00, 0x00]
    (mov_m32_imm32_effect_step_data 0x100004c1b (.base 5 (.d8 0xf8)) (by decide) (by decide) (by decide) 0x12)
    (mov_m32_imm32_effect_exact_data 0x100004c1b (.base 5 (.d8 0xf8)) (by decide) (by decide) (by decide) 0x12)

theorem pinned4c1b [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4c1b wide).off (op4c1b wide).raw := by
  change Slice image 0x4c1b [0xC7, 0x45, 0xF8, 0x12, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op4c22 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4c22 [0x48, 0x8D, 0x3D, 0x7B, 0x2D, 0xDE, 0x00]
    (lea_r64_effect_step 0x100004c22 0x48 (by decide) 7 (.rip 0xde2d7b) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100004c22 0x48 (by decide) 7 (.rip 0xde2d7b) (by decide) (by decide) (by decide))

theorem pinned4c22 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4c22 wide).off (op4c22 wide).raw := by
  change Slice image 0x4c22 [0x48, 0x8D, 0x3D, 0x7B, 0x2D, 0xDE, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op4c29 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4c29 [0xBE, 0x0C, 0x04, 0x00, 0x00]
    (mov_r32_imm32_effect_step 0x100004c29 0xbe (by decide) 0x40c)
    (mov_r32_imm32_effect_exact 0x100004c29 0xbe (by decide) 0x40c)

theorem pinned4c29 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4c29 wide).off (op4c29 wide).raw := by
  change Slice image 0x4c29 [0xBE, 0x0C, 0x04, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op4c2e [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4c2e [0xE8, 0x99, 0xCC, 0xFF, 0xFF]
    (call_rel32_effect_step_data 0x100004c2e 0xffffcc99 (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x100004c2e 0xffffcc99 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned4c2e [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4c2e wide).off (op4c2e wide).raw := by
  change Slice image 0x4c2e [0xE8, 0x99, 0xCC, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op4c33 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4c33 [0x45, 0x31, 0xC0]
    (xor_r32_r32_rex_effect_step 0x100004c33 0x45 0xc0 (by decide) (by decide))
    (xor_r32_r32_rex_effect_exact 0x100004c33 0x45 0xc0 (by decide) (by decide))

theorem pinned4c33 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4c33 wide).off (op4c33 wide).raw := by
  change Slice image 0x4c33 [0x45, 0x31, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op4c36 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4c36 [0xBF, 0x01, 0x00, 0x00, 0x00]
    (mov_r32_imm32_effect_step 0x100004c36 0xbf (by decide) 0x1)
    (mov_r32_imm32_effect_exact 0x100004c36 0xbf (by decide) 0x1)

theorem pinned4c36 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4c36 wide).off (op4c36 wide).raw := by
  change Slice image 0x4c36 [0xBF, 0x01, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op4c3b (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4c3b [0xBA, 0x05, 0x00, 0x00, 0x00]
    (mov_r32_imm32_effect_step 0x100004c3b 0xba (by decide) 0x5)
    (mov_r32_imm32_effect_exact 0x100004c3b 0xba (by decide) 0x5)

theorem pinned4c3b (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4c3b wide).off (op4c3b wide).raw := by
  change Slice image 0x4c3b [0xBA, 0x05, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op4c40 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4c40 [0x44, 0x29, 0xC2]
    (sub_r32_r32_rex_effect_step 0x100004c40 0x44 0xc2 (by decide) (by decide))
    (sub_r32_r32_rex_effect_exact 0x100004c40 0x44 0xc2 (by decide) (by decide))

theorem pinned4c40 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4c40 wide).off (op4c40 wide).raw := by
  change Slice image 0x4c40 [0x44, 0x29, 0xC2]
  exact sectionAt (by decide +kernel)

noncomputable def op4c43 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4c43 [0x44, 0x89, 0xC0]
    (mov_r32_r32_rex_effect_step 0x100004c43 0x44 0xc0 (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x100004c43 0x44 0xc0 (by decide) (by decide))

theorem pinned4c43 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4c43 wide).off (op4c43 wide).raw := by
  change Slice image 0x4c43 [0x44, 0x89, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op4c46 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4c46 [0x48, 0x8D, 0x34, 0x28]
    (lea_r64_effect_step 0x100004c46 0x48 (by decide) 6 (.sib 0 (some 5) 0 .none) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100004c46 0x48 (by decide) 6 (.sib 0 (some 5) 0 .none) (by decide) (by decide) (by decide))

theorem pinned4c46 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4c46 wide).off (op4c46 wide).raw := by
  change Slice image 0x4c46 [0x48, 0x8D, 0x34, 0x28]
  exact sectionAt (by decide +kernel)

noncomputable def op4c4a (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4c4a [0x48, 0x83, 0xC6, 0xF8]
    (add_r64_imm8_effect_step 0x100004c4a 0x48 0xc6 0xf8 (by decide) (by decide) (by decide))
    (add_r64_imm8_effect_exact 0x100004c4a 0x48 0xc6 0xf8 (by decide) (by decide) (by decide))

theorem pinned4c4a (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4c4a wide).off (op4c4a wide).raw := by
  change Slice image 0x4c4a [0x48, 0x83, 0xC6, 0xF8]
  exact sectionAt (by decide +kernel)

noncomputable def op4c4e (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4c4e [0xB8, 0x01, 0x00, 0x00, 0x00]
    (mov_r32_imm32_effect_step 0x100004c4e 0xb8 (by decide) 0x1)
    (mov_r32_imm32_effect_exact 0x100004c4e 0xb8 (by decide) 0x1)

theorem pinned4c4e (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4c4e wide).off (op4c4e wide).raw := by
  change Slice image 0x4c4e [0xB8, 0x01, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

omit [Bindings] in
theorem pinned4c53 : Slice image 0x4c53 [0x0F, 0x05] :=
  sectionAt (by decide +kernel)

noncomputable def op4c55 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4c55 [0x48, 0x85, 0xC0]
    (test_r64_r64_effect_step 0x100004c55 0x48 0xc0 (by decide) (by decide))
    (test_r64_r64_effect_exact 0x100004c55 0x48 0xc0 (by decide) (by decide))

theorem pinned4c55 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4c55 wide).off (op4c55 wide).raw := by
  change Slice image 0x4c55 [0x48, 0x85, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op4c58 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4c58 [0x7E, 0x0E]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100004c58)
      (jcc_rel8_effect_step 0x100004c58 14 0xe) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100004c58)
      (jcc_rel8_effect_exact 0x100004c58 14 0xe) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned4c58 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4c58 wide).off (op4c58 wide).raw := by
  change Slice image 0x4c58 [0x7E, 0x0E]
  exact sectionAt (by decide +kernel)

noncomputable def op4c5a (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4c5a [0x48, 0x39, 0xD0]
    (cmp_r64_r64_effect_step 0x100004c5a 0x48 0xd0 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x100004c5a 0x48 0xd0 (by decide) (by decide))

theorem pinned4c5a (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4c5a wide).off (op4c5a wide).raw := by
  change Slice image 0x4c5a [0x48, 0x39, 0xD0]
  exact sectionAt (by decide +kernel)

noncomputable def op4c5d [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4c5d [0x7F, 0x09]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100004c5d)
      (jcc_rel8_effect_step 0x100004c5d 15 0x9) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100004c5d)
      (jcc_rel8_effect_exact 0x100004c5d 15 0x9) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned4c5d [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4c5d wide).off (op4c5d wide).raw := by
  change Slice image 0x4c5d [0x7F, 0x09]
  exact sectionAt (by decide +kernel)

noncomputable def op4c5f (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4c5f [0x41, 0x01, 0xC0]
    (add_r32_r32_rex_effect_step 0x100004c5f 0x41 0xc0 (by decide) (by decide))
    (add_r32_r32_rex_effect_exact 0x100004c5f 0x41 0xc0 (by decide) (by decide))

theorem pinned4c5f (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4c5f wide).off (op4c5f wide).raw := by
  change Slice image 0x4c5f [0x41, 0x01, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op4c62 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4c62 [0x41, 0x83, 0xF8, 0x05]
    (cmp_r32_imm8_rex_effect_step 0x100004c62 0x41 0xf8 0x5 (by decide) (by decide) (by decide))
    (cmp_r32_imm8_rex_effect_exact 0x100004c62 0x41 0xf8 0x5 (by decide) (by decide) (by decide))

theorem pinned4c62 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4c62 wide).off (op4c62 wide).raw := by
  change Slice image 0x4c62 [0x41, 0x83, 0xF8, 0x05]
  exact sectionAt (by decide +kernel)

noncomputable def op4c66 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4c66 [0x72, 0xD3]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100004c66)
      (jcc_rel8_effect_step 0x100004c66 2 0xd3) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100004c66)
      (jcc_rel8_effect_exact 0x100004c66 2 0xd3) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned4c66 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4c66 wide).off (op4c66 wide).raw := by
  change Slice image 0x4c66 [0x72, 0xD3]
  exact sectionAt (by decide +kernel)

noncomputable def op4c68 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4c68 [0x48, 0x83, 0xC4, 0x10]
    (add_r64_imm8_effect_step 0x100004c68 0x48 0xc4 0x10 (by decide) (by decide) (by decide))
    (add_r64_imm8_effect_exact 0x100004c68 0x48 0xc4 0x10 (by decide) (by decide) (by decide))

theorem pinned4c68 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4c68 wide).off (op4c68 wide).raw := by
  change Slice image 0x4c68 [0x48, 0x83, 0xC4, 0x10]
  exact sectionAt (by decide +kernel)

noncomputable def op4c6c [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4c6c [0x5D]
    (pop_r64_effect_step_data 0x100004c6c 0x5d (by decide) (by decide))
    (pop_r64_effect_exact_data 0x100004c6c 0x5d (by decide))

theorem pinned4c6c [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4c6c wide).off (op4c6c wide).raw := by
  change Slice image 0x4c6c [0x5D]
  exact sectionAt (by decide +kernel)

noncomputable def op4c6d [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4c6d [0xC3]
    (ret_effect_step_data 0x100004c6d)
    (ret_effect_exact_data 0x100004c6d)

theorem pinned4c6d [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4c6d wide).off (op4c6d wide).raw := by
  change Slice image 0x4c6d [0xC3]
  exact sectionAt (by decide +kernel)

end JobChannel.HTTPS.Agent.ServiceElf.Ops
