import Harness.Proofs.ServiceElfOpsSecure
import X86Proofs.Instructions.Add.Generated.Imm8.Triple
import X86Proofs.Instructions.Add.Generated.MR.Triple
import X86Proofs.Instructions.Add.Generated.RR.Triple
import X86Proofs.Instructions.Branch.Triple
import X86Proofs.Instructions.Call.Triple
import X86Proofs.Instructions.Cmov.Generated.RR.Triple
import X86Proofs.Instructions.Cmp.Generated.Imm32.Triple
import X86Proofs.Instructions.Cmp.Generated.Imm8.Triple
import X86Proofs.Instructions.Cmp.Generated.RM.Triple
import X86Proofs.Instructions.Cmp.Generated.RR.Triple
import X86Proofs.Instructions.Lea.Triple
import X86Proofs.Instructions.Mov.Generated.RM.Triple
import X86Proofs.Instructions.Mov.Triple
import X86Proofs.Instructions.MovLoad.Triple
import X86Proofs.Instructions.Pop.Triple
import X86Proofs.Instructions.Push.Triple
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

noncomputable def opc22 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xc22 [0x8B, 0x0D, 0x9C, 0xE6, 0x02, 0x00]
    (mov_r32_m32_low_effect_step_data 0x100000c22 1 (.rip 0x2e69c) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x100000c22 1 (.rip 0x2e69c) (by decide) (by decide) (by decide))

theorem pinnedc22 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opc22 wide).off (opc22 wide).raw := by
  change Slice image 0xc22 [0x8B, 0x0D, 0x9C, 0xE6, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def opc28 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xc28 [0x83, 0xC1, 0xFC]
    (add_r32_imm8_effect_step 0x100000c28 0xc1 0xfc (by decide) (by decide))
    (add_r32_imm8_effect_exact 0x100000c28 0xc1 0xfc (by decide) (by decide))

theorem pinnedc28 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opc28 wide).off (opc28 wide).raw := by
  change Slice image 0xc28 [0x83, 0xC1, 0xFC]
  exact sectionAt (by decide +kernel)

noncomputable def opc2b (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xc2b [0x48, 0xC7, 0xC0, 0xFF, 0xFF, 0xFF, 0xFF]
    (mov_r64_imm32_effect_step 0x100000c2b 0x48 0xc0 (by decide) (by decide) (by decide) 0xffffffff)
    (mov_r64_imm32_effect_exact 0x100000c2b 0x48 0xc0 (by decide) (by decide) (by decide) 0xffffffff)

theorem pinnedc2b (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opc2b wide).off (opc2b wide).raw := by
  change Slice image 0xc2b [0x48, 0xC7, 0xC0, 0xFF, 0xFF, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def opc32 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xc32 [0x83, 0xF9, 0xFE]
    (cmp_r32_imm8_effect_step 0x100000c32 0xf9 0xfe (by decide) (by decide))
    (cmp_r32_imm8_effect_exact 0x100000c32 0xf9 0xfe (by decide) (by decide))

theorem pinnedc32 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opc32 wide).off (opc32 wide).raw := by
  change Slice image 0xc32 [0x83, 0xF9, 0xFE]
  exact sectionAt (by decide +kernel)

noncomputable def opc35 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xc35 [0x0F, 0x82, 0xAF, 0x00, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000c35)
      (jcc_rel32_effect_step 0x100000c35 2 0xaf) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000c35)
      (jcc_rel32_effect_exact 0x100000c35 2 0xaf) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinnedc35 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opc35 wide).off (opc35 wide).raw := by
  change Slice image 0xc35 [0x0F, 0x82, 0xAF, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def opc3b [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xc3b [0x55]
    (push_r64_effect_step_data 0x100000c3b 0x55 (by decide))
    (push_r64_effect_exact_data 0x100000c3b 0x55 (by decide))

theorem pinnedc3b [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opc3b wide).off (opc3b wide).raw := by
  change Slice image 0xc3b [0x55]
  exact sectionAt (by decide +kernel)

noncomputable def opc3c (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xc3c [0x48, 0x89, 0xE5]
    (mov_r64_r64_effect_step 0x100000c3c 0x48 0xe5 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100000c3c 0x48 0xe5 (by decide) (by decide))

theorem pinnedc3c (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opc3c wide).off (opc3c wide).raw := by
  change Slice image 0xc3c [0x48, 0x89, 0xE5]
  exact sectionAt (by decide +kernel)

noncomputable def opc3f [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xc3f [0x41, 0x57]
    (push_r64_rex_effect_step_data 0x100000c3f 0x41 0x57 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x100000c3f 0x41 0x57 (by decide) (by decide))

theorem pinnedc3f [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opc3f wide).off (opc3f wide).raw := by
  change Slice image 0xc3f [0x41, 0x57]
  exact sectionAt (by decide +kernel)

noncomputable def opc41 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xc41 [0x41, 0x56]
    (push_r64_rex_effect_step_data 0x100000c41 0x41 0x56 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x100000c41 0x41 0x56 (by decide) (by decide))

theorem pinnedc41 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opc41 wide).off (opc41 wide).raw := by
  change Slice image 0xc41 [0x41, 0x56]
  exact sectionAt (by decide +kernel)

noncomputable def opc43 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xc43 [0x41, 0x55]
    (push_r64_rex_effect_step_data 0x100000c43 0x41 0x55 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x100000c43 0x41 0x55 (by decide) (by decide))

theorem pinnedc43 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opc43 wide).off (opc43 wide).raw := by
  change Slice image 0xc43 [0x41, 0x55]
  exact sectionAt (by decide +kernel)

noncomputable def opc45 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xc45 [0x41, 0x54]
    (push_r64_rex_effect_step_data 0x100000c45 0x41 0x54 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x100000c45 0x41 0x54 (by decide) (by decide))

theorem pinnedc45 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opc45 wide).off (opc45 wide).raw := by
  change Slice image 0xc45 [0x41, 0x54]
  exact sectionAt (by decide +kernel)

noncomputable def opc47 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xc47 [0x53]
    (push_r64_effect_step_data 0x100000c47 0x53 (by decide))
    (push_r64_effect_exact_data 0x100000c47 0x53 (by decide))

theorem pinnedc47 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opc47 wide).off (opc47 wide).raw := by
  change Slice image 0xc47 [0x53]
  exact sectionAt (by decide +kernel)

noncomputable def opc48 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xc48 [0x50]
    (push_r64_effect_step_data 0x100000c48 0x50 (by decide))
    (push_r64_effect_exact_data 0x100000c48 0x50 (by decide))

theorem pinnedc48 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opc48 wide).off (opc48 wide).raw := by
  change Slice image 0xc48 [0x50]
  exact sectionAt (by decide +kernel)

noncomputable def opc49 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xc49 [0x49, 0x89, 0xF6]
    (mov_r64_r64_effect_step 0x100000c49 0x49 0xf6 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100000c49 0x49 0xf6 (by decide) (by decide))

theorem pinnedc49 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opc49 wide).off (opc49 wide).raw := by
  change Slice image 0xc49 [0x49, 0x89, 0xF6]
  exact sectionAt (by decide +kernel)

noncomputable def opc4c (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xc4c [0x48, 0x85, 0xF6]
    (test_r64_r64_effect_step 0x100000c4c 0x48 0xf6 (by decide) (by decide))
    (test_r64_r64_effect_exact 0x100000c4c 0x48 0xf6 (by decide) (by decide))

theorem pinnedc4c (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opc4c wide).off (opc4c wide).raw := by
  change Slice image 0xc4c [0x48, 0x85, 0xF6]
  exact sectionAt (by decide +kernel)

noncomputable def opc4f [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xc4f [0x0F, 0x84, 0x85, 0x00, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000c4f)
      (jcc_rel32_effect_step 0x100000c4f 4 0x85) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000c4f)
      (jcc_rel32_effect_exact 0x100000c4f 4 0x85) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinnedc4f [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opc4f wide).off (opc4f wide).raw := by
  change Slice image 0xc4f [0x0F, 0x84, 0x85, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def opc55 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xc55 [0x48, 0x89, 0xFA]
    (mov_r64_r64_effect_step 0x100000c55 0x48 0xfa (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100000c55 0x48 0xfa (by decide) (by decide))

theorem pinnedc55 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opc55 wide).off (opc55 wide).raw := by
  change Slice image 0xc55 [0x48, 0x89, 0xFA]
  exact sectionAt (by decide +kernel)

noncomputable def opc58 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xc58 [0x48, 0x8B, 0x3D, 0x41, 0xE6, 0x02, 0x00]
    (mov_r64_m64_effect_step_data 0x100000c58 0x48 (by decide) 7 (.rip 0x2e641) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x100000c58 0x48 (by decide) 7 (.rip 0x2e641) (by decide) (by decide) (by decide))

theorem pinnedc58 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opc58 wide).off (opc58 wide).raw := by
  change Slice image 0xc58 [0x48, 0x8B, 0x3D, 0x41, 0xE6, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def opc5f (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xc5f [0x45, 0x31, 0xED]
    (xor_r32_r32_rex_effect_step 0x100000c5f 0x45 0xed (by decide) (by decide))
    (xor_r32_r32_rex_effect_exact 0x100000c5f 0x45 0xed (by decide) (by decide))

theorem pinnedc5f (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opc5f wide).off (opc5f wide).raw := by
  change Slice image 0xc5f [0x45, 0x31, 0xED]
  exact sectionAt (by decide +kernel)

noncomputable def opc62 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xc62 [0x48, 0x8D, 0x0D, 0xB7, 0xE6, 0x02, 0x00]
    (lea_r64_effect_step 0x100000c62 0x48 (by decide) 1 (.rip 0x2e6b7) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100000c62 0x48 (by decide) 1 (.rip 0x2e6b7) (by decide) (by decide) (by decide))

theorem pinnedc62 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opc62 wide).off (opc62 wide).raw := by
  change Slice image 0xc62 [0x48, 0x8D, 0x0D, 0xB7, 0xE6, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def opc69 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xc69 [0xB8, 0x00, 0x00, 0x02, 0x00]
    (mov_r32_imm32_effect_step 0x100000c69 0xb8 (by decide) 0x20000)
    (mov_r32_imm32_effect_exact 0x100000c69 0xb8 (by decide) 0x20000)

theorem pinnedc69 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opc69 wide).off (opc69 wide).raw := by
  change Slice image 0xc69 [0xB8, 0x00, 0x00, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def opc6e (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xc6e [0x48, 0x29, 0xF8]
    (sub_r64_r64_effect_step 0x100000c6e 0x48 0xf8 (by decide) (by decide))
    (sub_r64_r64_effect_exact 0x100000c6e 0x48 0xf8 (by decide) (by decide))

theorem pinnedc6e (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opc6e wide).off (opc6e wide).raw := by
  change Slice image 0xc6e [0x48, 0x29, 0xF8]
  exact sectionAt (by decide +kernel)

noncomputable def opc71 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xc71 [0x4D, 0x89, 0xF4]
    (mov_r64_r64_effect_step 0x100000c71 0x4d 0xf4 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100000c71 0x4d 0xf4 (by decide) (by decide))

theorem pinnedc71 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opc71 wide).off (opc71 wide).raw := by
  change Slice image 0xc71 [0x4D, 0x89, 0xF4]
  exact sectionAt (by decide +kernel)

noncomputable def opc74 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xc74 [0x4D, 0x29, 0xEC]
    (sub_r64_r64_effect_step 0x100000c74 0x4d 0xec (by decide) (by decide))
    (sub_r64_r64_effect_exact 0x100000c74 0x4d 0xec (by decide) (by decide))

theorem pinnedc74 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opc74 wide).off (opc74 wide).raw := by
  change Slice image 0xc74 [0x4D, 0x29, 0xEC]
  exact sectionAt (by decide +kernel)

noncomputable def opc77 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xc77 [0x49, 0x39, 0xC4]
    (cmp_r64_r64_effect_step 0x100000c77 0x49 0xc4 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x100000c77 0x49 0xc4 (by decide) (by decide))

theorem pinnedc77 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opc77 wide).off (opc77 wide).raw := by
  change Slice image 0xc77 [0x49, 0x39, 0xC4]
  exact sectionAt (by decide +kernel)

noncomputable def opc7a (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xc7a [0x4C, 0x0F, 0x43, 0xE0]
    (StepEffect.atFlags fun c => (cmov_r64_r64_effect_step 0x100000c7a 3 0x4c (by decide) 0xe0 (by decide) c))
    (StepExact.atFlags fun c => (cmov_r64_r64_effect_exact 0x100000c7a 3 0x4c (by decide) 0xe0 (by decide) c))

theorem pinnedc7a (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opc7a wide).off (opc7a wide).raw := by
  change Slice image 0xc7a [0x4C, 0x0F, 0x43, 0xE0]
  exact sectionAt (by decide +kernel)

noncomputable def opc7e (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xc7e [0x49, 0x89, 0xCF]
    (mov_r64_r64_effect_step 0x100000c7e 0x49 0xcf (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100000c7e 0x49 0xcf (by decide) (by decide))

theorem pinnedc7e (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opc7e wide).off (opc7e wide).raw := by
  change Slice image 0xc7e [0x49, 0x89, 0xCF]
  exact sectionAt (by decide +kernel)

noncomputable def opc81 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xc81 [0x48, 0x01, 0xCF]
    (add_r64_r64_effect_step 0x100000c81 0x48 0xcf (by decide) (by decide))
    (add_r64_r64_effect_exact 0x100000c81 0x48 0xcf (by decide) (by decide))

theorem pinnedc81 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opc81 wide).off (opc81 wide).raw := by
  change Slice image 0xc81 [0x48, 0x01, 0xCF]
  exact sectionAt (by decide +kernel)

noncomputable def opc84 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xc84 [0x48, 0x89, 0xD3]
    (mov_r64_r64_effect_step 0x100000c84 0x48 0xd3 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100000c84 0x48 0xd3 (by decide) (by decide))

theorem pinnedc84 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opc84 wide).off (opc84 wide).raw := by
  change Slice image 0xc84 [0x48, 0x89, 0xD3]
  exact sectionAt (by decide +kernel)

noncomputable def opc87 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xc87 [0x4A, 0x8D, 0x34, 0x2A]
    (lea_r64_effect_step 0x100000c87 0x4a (by decide) 6 (.sib 2 (some 13) 0 .none) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100000c87 0x4a (by decide) 6 (.sib 2 (some 13) 0 .none) (by decide) (by decide) (by decide))

theorem pinnedc87 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opc87 wide).off (opc87 wide).raw := by
  change Slice image 0xc87 [0x4A, 0x8D, 0x34, 0x2A]
  exact sectionAt (by decide +kernel)

noncomputable def opc8b (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xc8b [0x4C, 0x89, 0xE2]
    (mov_r64_r64_effect_step 0x100000c8b 0x4c 0xe2 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100000c8b 0x4c 0xe2 (by decide) (by decide))

theorem pinnedc8b (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opc8b wide).off (opc8b wide).raw := by
  change Slice image 0xc8b [0x4C, 0x89, 0xE2]
  exact sectionAt (by decide +kernel)

noncomputable def opc8e [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xc8e [0xE8, 0x8C, 0xF3, 0xFF, 0xFF]
    (call_rel32_effect_step_data 0x100000c8e 0xfffff38c (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x100000c8e 0xfffff38c (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinnedc8e [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opc8e wide).off (opc8e wide).raw := by
  change Slice image 0xc8e [0xE8, 0x8C, 0xF3, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def opc93 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xc93 [0x4C, 0x01, 0x25, 0x06, 0xE6, 0x02, 0x00]
    (add_m64_r64_effect_step_data 0x100000c93 0x4c (by decide) 4 (.rip 0x2e606) (by decide) (by decide) (by decide))
    (add_m64_r64_effect_exact_data 0x100000c93 0x4c (by decide) 4 (.rip 0x2e606) (by decide) (by decide) (by decide))

theorem pinnedc93 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opc93 wide).off (opc93 wide).raw := by
  change Slice image 0xc93 [0x4C, 0x01, 0x25, 0x06, 0xE6, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def opc9a [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xc9a [0xE8, 0x4C, 0x00, 0x00, 0x00]
    (call_rel32_effect_step_data 0x100000c9a 0x4c (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x100000c9a 0x4c (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinnedc9a [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opc9a wide).off (opc9a wide).raw := by
  change Slice image 0xc9a [0xE8, 0x4C, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def opc9f (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xc9f [0x85, 0xC0]
    (test_r32_r32_effect_step 0x100000c9f 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x100000c9f 0xc0 (by decide))

theorem pinnedc9f (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opc9f wide).off (opc9f wide).raw := by
  change Slice image 0xc9f [0x85, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def opca1 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xca1 [0x78, 0x2E]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000ca1)
      (jcc_rel8_effect_step 0x100000ca1 8 0x2e) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000ca1)
      (jcc_rel8_effect_exact 0x100000ca1 8 0x2e) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinnedca1 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opca1 wide).off (opca1 wide).raw := by
  change Slice image 0xca1 [0x78, 0x2E]
  exact sectionAt (by decide +kernel)

noncomputable def opca3 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xca3 [0x4D, 0x01, 0xE5]
    (add_r64_r64_effect_step 0x100000ca3 0x4d 0xe5 (by decide) (by decide))
    (add_r64_r64_effect_exact 0x100000ca3 0x4d 0xe5 (by decide) (by decide))

theorem pinnedca3 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opca3 wide).off (opca3 wide).raw := by
  change Slice image 0xca3 [0x4D, 0x01, 0xE5]
  exact sectionAt (by decide +kernel)

noncomputable def opca6 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xca6 [0x48, 0x8B, 0x3D, 0xF3, 0xE5, 0x02, 0x00]
    (mov_r64_m64_effect_step_data 0x100000ca6 0x48 (by decide) 7 (.rip 0x2e5f3) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x100000ca6 0x48 (by decide) 7 (.rip 0x2e5f3) (by decide) (by decide) (by decide))

theorem pinnedca6 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opca6 wide).off (opca6 wide).raw := by
  change Slice image 0xca6 [0x48, 0x8B, 0x3D, 0xF3, 0xE5, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def opcad (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xcad [0x48, 0x81, 0xFF, 0x00, 0x00, 0x02, 0x00]
    (cmp_r64_imm32_effect_step 0x100000cad 0x48 0xff 0x20000 (by decide) (by decide) (by decide))
    (cmp_r64_imm32_effect_exact 0x100000cad 0x48 0xff 0x20000 (by decide) (by decide) (by decide))

theorem pinnedcad (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opcad wide).off (opcad wide).raw := by
  change Slice image 0xcad [0x48, 0x81, 0xFF, 0x00, 0x00, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def opcb4 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xcb4 [0x75, 0x0B]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000cb4)
      (jcc_rel8_effect_step 0x100000cb4 5 0xb) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000cb4)
      (jcc_rel8_effect_exact 0x100000cb4 5 0xb) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinnedcb4 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opcb4 wide).off (opcb4 wide).raw := by
  change Slice image 0xcb4 [0x75, 0x0B]
  exact sectionAt (by decide +kernel)

noncomputable def opcb6 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xcb6 [0xE8, 0xA2, 0xFA, 0xFF, 0xFF]
    (call_rel32_effect_step_data 0x100000cb6 0xfffffaa2 (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x100000cb6 0xfffffaa2 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinnedcb6 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opcb6 wide).off (opcb6 wide).raw := by
  change Slice image 0xcb6 [0xE8, 0xA2, 0xFA, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def opcbb (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xcbb [0x85, 0xC0]
    (test_r32_r32_effect_step 0x100000cbb 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x100000cbb 0xc0 (by decide))

theorem pinnedcbb (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opcbb wide).off (opcbb wide).raw := by
  change Slice image 0xcbb [0x85, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def opcbd [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xcbd [0x79, 0xE7]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000cbd)
      (jcc_rel8_effect_step 0x100000cbd 9 0xe7) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000cbd)
      (jcc_rel8_effect_exact 0x100000cbd 9 0xe7) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinnedcbd [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opcbd wide).off (opcbd wide).raw := by
  change Slice image 0xcbd [0x79, 0xE7]
  exact sectionAt (by decide +kernel)

noncomputable def opcbf [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xcbf [0xEB, 0x10]
    (jmp_rel8_effect_step_data 0x100000cbf 0x10 (Nat.lt_of_lt_of_le (by decide) wide))
    (jmp_rel8_effect_exact_data 0x100000cbf 0x10 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinnedcbf [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opcbf wide).off (opcbf wide).raw := by
  change Slice image 0xcbf [0xEB, 0x10]
  exact sectionAt (by decide +kernel)

noncomputable def opcc1 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xcc1 [0x4D, 0x39, 0xF5]
    (cmp_r64_r64_effect_step 0x100000cc1 0x4d 0xf5 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x100000cc1 0x4d 0xf5 (by decide) (by decide))

theorem pinnedcc1 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opcc1 wide).off (opcc1 wide).raw := by
  change Slice image 0xcc1 [0x4D, 0x39, 0xF5]
  exact sectionAt (by decide +kernel)

noncomputable def opcc4 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xcc4 [0x4C, 0x89, 0xF9]
    (mov_r64_r64_effect_step 0x100000cc4 0x4c 0xf9 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100000cc4 0x4c 0xf9 (by decide) (by decide))

theorem pinnedcc4 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opcc4 wide).off (opcc4 wide).raw := by
  change Slice image 0xcc4 [0x4C, 0x89, 0xF9]
  exact sectionAt (by decide +kernel)

noncomputable def opcc7 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xcc7 [0x48, 0x89, 0xDA]
    (mov_r64_r64_effect_step 0x100000cc7 0x48 0xda (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100000cc7 0x48 0xda (by decide) (by decide))

theorem pinnedcc7 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opcc7 wide).off (opcc7 wide).raw := by
  change Slice image 0xcc7 [0x48, 0x89, 0xDA]
  exact sectionAt (by decide +kernel)

noncomputable def opcca [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xcca [0x72, 0x9D]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000cca)
      (jcc_rel8_effect_step 0x100000cca 2 0x9d) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000cca)
      (jcc_rel8_effect_exact 0x100000cca 2 0x9d) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinnedcca [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opcca wide).off (opcca wide).raw := by
  change Slice image 0xcca [0x72, 0x9D]
  exact sectionAt (by decide +kernel)

noncomputable def opccc (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xccc [0x4C, 0x89, 0xF0]
    (mov_r64_r64_effect_step 0x100000ccc 0x4c 0xf0 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100000ccc 0x4c 0xf0 (by decide) (by decide))

theorem pinnedccc (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opccc wide).off (opccc wide).raw := by
  change Slice image 0xccc [0x4C, 0x89, 0xF0]
  exact sectionAt (by decide +kernel)

noncomputable def opccf [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xccf [0xEB, 0x0B]
    (jmp_rel8_effect_step_data 0x100000ccf 0xb (Nat.lt_of_lt_of_le (by decide) wide))
    (jmp_rel8_effect_exact_data 0x100000ccf 0xb (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinnedccf [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opccf wide).off (opccf wide).raw := by
  change Slice image 0xccf [0xEB, 0x0B]
  exact sectionAt (by decide +kernel)

noncomputable def opcd1 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xcd1 [0x48, 0xC7, 0xC0, 0xFF, 0xFF, 0xFF, 0xFF]
    (mov_r64_imm32_effect_step 0x100000cd1 0x48 0xc0 (by decide) (by decide) (by decide) 0xffffffff)
    (mov_r64_imm32_effect_exact 0x100000cd1 0x48 0xc0 (by decide) (by decide) (by decide) 0xffffffff)

theorem pinnedcd1 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opcd1 wide).off (opcd1 wide).raw := by
  change Slice image 0xcd1 [0x48, 0xC7, 0xC0, 0xFF, 0xFF, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def opcd8 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xcd8 [0xEB, 0x02]
    (jmp_rel8_effect_step_data 0x100000cd8 0x2 (Nat.lt_of_lt_of_le (by decide) wide))
    (jmp_rel8_effect_exact_data 0x100000cd8 0x2 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinnedcd8 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opcd8 wide).off (opcd8 wide).raw := by
  change Slice image 0xcd8 [0xEB, 0x02]
  exact sectionAt (by decide +kernel)

noncomputable def opcda (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xcda [0x31, 0xC0]
    (xor_r32_r32_effect_step 0x100000cda 0xc0 (by decide))
    (xor_r32_r32_effect_exact 0x100000cda 0xc0 (by decide))

theorem pinnedcda (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opcda wide).off (opcda wide).raw := by
  change Slice image 0xcda [0x31, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def opcdc (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xcdc [0x48, 0x83, 0xC4, 0x08]
    (add_r64_imm8_effect_step 0x100000cdc 0x48 0xc4 0x8 (by decide) (by decide) (by decide))
    (add_r64_imm8_effect_exact 0x100000cdc 0x48 0xc4 0x8 (by decide) (by decide) (by decide))

theorem pinnedcdc (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opcdc wide).off (opcdc wide).raw := by
  change Slice image 0xcdc [0x48, 0x83, 0xC4, 0x08]
  exact sectionAt (by decide +kernel)

noncomputable def opce0 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xce0 [0x5B]
    (pop_r64_effect_step_data 0x100000ce0 0x5b (by decide) (by decide))
    (pop_r64_effect_exact_data 0x100000ce0 0x5b (by decide))

theorem pinnedce0 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opce0 wide).off (opce0 wide).raw := by
  change Slice image 0xce0 [0x5B]
  exact sectionAt (by decide +kernel)

noncomputable def opce1 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xce1 [0x41, 0x5C]
    (pop_r64_rex_effect_step_data 0x100000ce1 0x41 0x5c (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x100000ce1 0x41 0x5c (by decide) (by decide))

theorem pinnedce1 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opce1 wide).off (opce1 wide).raw := by
  change Slice image 0xce1 [0x41, 0x5C]
  exact sectionAt (by decide +kernel)

noncomputable def opce3 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xce3 [0x41, 0x5D]
    (pop_r64_rex_effect_step_data 0x100000ce3 0x41 0x5d (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x100000ce3 0x41 0x5d (by decide) (by decide))

theorem pinnedce3 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opce3 wide).off (opce3 wide).raw := by
  change Slice image 0xce3 [0x41, 0x5D]
  exact sectionAt (by decide +kernel)

noncomputable def opce5 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xce5 [0x41, 0x5E]
    (pop_r64_rex_effect_step_data 0x100000ce5 0x41 0x5e (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x100000ce5 0x41 0x5e (by decide) (by decide))

theorem pinnedce5 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opce5 wide).off (opce5 wide).raw := by
  change Slice image 0xce5 [0x41, 0x5E]
  exact sectionAt (by decide +kernel)

noncomputable def opce7 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xce7 [0x41, 0x5F]
    (pop_r64_rex_effect_step_data 0x100000ce7 0x41 0x5f (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x100000ce7 0x41 0x5f (by decide) (by decide))

theorem pinnedce7 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opce7 wide).off (opce7 wide).raw := by
  change Slice image 0xce7 [0x41, 0x5F]
  exact sectionAt (by decide +kernel)

noncomputable def opce9 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xce9 [0x5D]
    (pop_r64_effect_step_data 0x100000ce9 0x5d (by decide) (by decide))
    (pop_r64_effect_exact_data 0x100000ce9 0x5d (by decide))

theorem pinnedce9 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opce9 wide).off (opce9 wide).raw := by
  change Slice image 0xce9 [0x5D]
  exact sectionAt (by decide +kernel)

noncomputable def opcea [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xcea [0xC3]
    (ret_effect_step_data 0x100000cea)
    (ret_effect_exact_data 0x100000cea)

theorem pinnedcea [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opcea wide).off (opcea wide).raw := by
  change Slice image 0xcea [0xC3]
  exact sectionAt (by decide +kernel)

end JobChannel.HTTPS.Agent.ServiceElf.Ops
