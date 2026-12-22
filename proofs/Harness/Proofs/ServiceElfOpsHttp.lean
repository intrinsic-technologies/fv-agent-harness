import Harness.Proofs.ServiceElfSteps
import X86Proofs.Instructions.Add.Generated.Imm32.Triple
import X86Proofs.Instructions.Add.Generated.Imm8.Triple
import X86Proofs.Instructions.Add.Generated.RM.Triple
import X86Proofs.Instructions.Add.Generated.RR.Triple
import X86Proofs.Instructions.Branch.Triple
import X86Proofs.Instructions.Call.Triple
import X86Proofs.Instructions.Cmov.Generated.RM.Triple
import X86Proofs.Instructions.Cmov.Generated.RR.Triple
import X86Proofs.Instructions.Cmp.Generated.AccImm32.Triple
import X86Proofs.Instructions.Cmp.Generated.AccImm8.Triple
import X86Proofs.Instructions.Cmp.Generated.Imm32.Triple
import X86Proofs.Instructions.Cmp.Generated.Imm8.Triple
import X86Proofs.Instructions.Cmp.Generated.M8Imm8.Triple
import X86Proofs.Instructions.Cmp.Generated.MImm8.Triple
import X86Proofs.Instructions.Cmp.Generated.R8Imm8.Triple
import X86Proofs.Instructions.Cmp.Generated.RM.Triple
import X86Proofs.Instructions.Cmp.Generated.RR.Triple
import X86Proofs.Instructions.Dec.Generated.R.Triple
import X86Proofs.Instructions.Div.Generated.R.Triple
import X86Proofs.Instructions.Imul.Generated.RR.Triple
import X86Proofs.Instructions.Inc.Generated.R.Triple
import X86Proofs.Instructions.Lea.Generated.RM.Triple
import X86Proofs.Instructions.Lea.Triple
import X86Proofs.Instructions.Mov.Generated.M8R8.Triple
import X86Proofs.Instructions.Mov.Generated.MImm32C7.Triple
import X86Proofs.Instructions.Mov.Generated.MR.Triple
import X86Proofs.Instructions.Mov.Generated.R8M8.Triple
import X86Proofs.Instructions.Mov.Generated.RM.Triple
import X86Proofs.Instructions.Mov.Triple
import X86Proofs.Instructions.MovLoad.Triple
import X86Proofs.Instructions.MovStore.Triple
import X86Proofs.Instructions.Movsx.Generated.RM8.Triple
import X86Proofs.Instructions.Movsx.Generated.RR8.Triple
import X86Proofs.Instructions.Movzx.Generated.RM8.Triple
import X86Proofs.Instructions.Or.Generated.RM.Triple
import X86Proofs.Instructions.Pop.Triple
import X86Proofs.Instructions.Push.Triple
import X86Proofs.Instructions.Setcc.Generated.R8.Triple
import X86Proofs.Instructions.Sub.Generated.Imm32.Triple
import X86Proofs.Instructions.Sub.Generated.Imm8.Triple
import X86Proofs.Instructions.Sub.Generated.RR.Triple
import X86Proofs.Instructions.Test.Generated.R8.Triple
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

noncomputable def op1a82 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1a82 [0x55]
    (push_r64_effect_step_data 0x100001a82 0x55 (by decide))
    (push_r64_effect_exact_data 0x100001a82 0x55 (by decide))

theorem pinned1a82 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1a82 wide).off (op1a82 wide).raw := by
  change Slice image 0x1a82 [0x55]
  exact sectionAt (by decide +kernel)

noncomputable def op1a83 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1a83 [0x48, 0x89, 0xE5]
    (mov_r64_r64_effect_step 0x100001a83 0x48 0xe5 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001a83 0x48 0xe5 (by decide) (by decide))

theorem pinned1a83 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1a83 wide).off (op1a83 wide).raw := by
  change Slice image 0x1a83 [0x48, 0x89, 0xE5]
  exact sectionAt (by decide +kernel)

noncomputable def op1a86 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1a86 [0x41, 0x57]
    (push_r64_rex_effect_step_data 0x100001a86 0x41 0x57 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x100001a86 0x41 0x57 (by decide) (by decide))

theorem pinned1a86 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1a86 wide).off (op1a86 wide).raw := by
  change Slice image 0x1a86 [0x41, 0x57]
  exact sectionAt (by decide +kernel)

noncomputable def op1a88 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1a88 [0x41, 0x56]
    (push_r64_rex_effect_step_data 0x100001a88 0x41 0x56 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x100001a88 0x41 0x56 (by decide) (by decide))

theorem pinned1a88 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1a88 wide).off (op1a88 wide).raw := by
  change Slice image 0x1a88 [0x41, 0x56]
  exact sectionAt (by decide +kernel)

noncomputable def op1a8a [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1a8a [0x41, 0x55]
    (push_r64_rex_effect_step_data 0x100001a8a 0x41 0x55 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x100001a8a 0x41 0x55 (by decide) (by decide))

theorem pinned1a8a [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1a8a wide).off (op1a8a wide).raw := by
  change Slice image 0x1a8a [0x41, 0x55]
  exact sectionAt (by decide +kernel)

noncomputable def op1a8c [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1a8c [0x41, 0x54]
    (push_r64_rex_effect_step_data 0x100001a8c 0x41 0x54 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x100001a8c 0x41 0x54 (by decide) (by decide))

theorem pinned1a8c [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1a8c wide).off (op1a8c wide).raw := by
  change Slice image 0x1a8c [0x41, 0x54]
  exact sectionAt (by decide +kernel)

noncomputable def op1a8e [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1a8e [0x53]
    (push_r64_effect_step_data 0x100001a8e 0x53 (by decide))
    (push_r64_effect_exact_data 0x100001a8e 0x53 (by decide))

theorem pinned1a8e [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1a8e wide).off (op1a8e wide).raw := by
  change Slice image 0x1a8e [0x53]
  exact sectionAt (by decide +kernel)

noncomputable def op1a8f (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1a8f [0x48, 0x81, 0xEC, 0xA8, 0x05, 0x00, 0x00]
    (sub_r64_imm32_effect_step 0x100001a8f 0x48 0xec 0x5a8 (by decide) (by decide) (by decide))
    (sub_r64_imm32_effect_exact 0x100001a8f 0x48 0xec 0x5a8 (by decide) (by decide) (by decide))

theorem pinned1a8f (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1a8f wide).off (op1a8f wide).raw := by
  change Slice image 0x1a8f [0x48, 0x81, 0xEC, 0xA8, 0x05, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1a96 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1a96 [0x8B, 0x47, 0x08]
    (mov_r32_m32_low_effect_step_data 0x100001a96 0 (.base 7 (.d8 0x8)) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x100001a96 0 (.base 7 (.d8 0x8)) (by decide) (by decide) (by decide))

theorem pinned1a96 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1a96 wide).off (op1a96 wide).raw := by
  change Slice image 0x1a96 [0x8B, 0x47, 0x08]
  exact sectionAt (by decide +kernel)

noncomputable def op1a99 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1a99 [0x31, 0xDB]
    (xor_r32_r32_effect_step 0x100001a99 0xdb (by decide))
    (xor_r32_r32_effect_exact 0x100001a99 0xdb (by decide))

theorem pinned1a99 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1a99 wide).off (op1a99 wide).raw := by
  change Slice image 0x1a99 [0x31, 0xDB]
  exact sectionAt (by decide +kernel)

noncomputable def op1a9b (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1a9b [0x85, 0xC0]
    (test_r32_r32_effect_step 0x100001a9b 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x100001a9b 0xc0 (by decide))

theorem pinned1a9b (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1a9b wide).off (op1a9b wide).raw := by
  change Slice image 0x1a9b [0x85, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op1a9d [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1a9d [0x0F, 0x84, 0xF4, 0x00, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001a9d)
      (jcc_rel32_effect_step 0x100001a9d 4 0xf4) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001a9d)
      (jcc_rel32_effect_exact 0x100001a9d 4 0xf4) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned1a9d [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1a9d wide).off (op1a9d wide).raw := by
  change Slice image 0x1a9d [0x0F, 0x84, 0xF4, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1aa3 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1aa3 [0x49, 0x89, 0xCE]
    (mov_r64_r64_effect_step 0x100001aa3 0x49 0xce (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001aa3 0x49 0xce (by decide) (by decide))

theorem pinned1aa3 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1aa3 wide).off (op1aa3 wide).raw := by
  change Slice image 0x1aa3 [0x49, 0x89, 0xCE]
  exact sectionAt (by decide +kernel)

noncomputable def op1aa6 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1aa6 [0x41, 0x89, 0xD4]
    (mov_r32_r32_rex_effect_step 0x100001aa6 0x41 0xd4 (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x100001aa6 0x41 0xd4 (by decide) (by decide))

theorem pinned1aa6 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1aa6 wide).off (op1aa6 wide).raw := by
  change Slice image 0x1aa6 [0x41, 0x89, 0xD4]
  exact sectionAt (by decide +kernel)

noncomputable def op1aa9 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1aa9 [0x41, 0x8D, 0x8C, 0x24, 0xFF, 0xFF, 0xBF, 0xFF]
    (lea_r32_rex_effect_step 0x100001aa9 0x41 (by decide) 1 (.sib 12 none 0 (.d32 0xffbfffff)) (by decide) (by decide) (by decide))
    (lea_r32_rex_effect_exact 0x100001aa9 0x41 (by decide) 1 (.sib 12 none 0 (.d32 0xffbfffff)) (by decide) (by decide) (by decide))

theorem pinned1aa9 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1aa9 wide).off (op1aa9 wide).raw := by
  change Slice image 0x1aa9 [0x41, 0x8D, 0x8C, 0x24, 0xFF, 0xFF, 0xBF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op1ab1 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1ab1 [0x81, 0xF9, 0x00, 0x00, 0xC0, 0xFF]
    (cmp_r32_imm32_effect_step 0x100001ab1 0xf9 0xffc00000 (by decide) (by decide))
    (cmp_r32_imm32_effect_exact 0x100001ab1 0xf9 0xffc00000 (by decide) (by decide))

theorem pinned1ab1 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1ab1 wide).off (op1ab1 wide).raw := by
  change Slice image 0x1ab1 [0x81, 0xF9, 0x00, 0x00, 0xC0, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op1ab7 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1ab7 [0x0F, 0x82, 0xDA, 0x00, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001ab7)
      (jcc_rel32_effect_step 0x100001ab7 2 0xda) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001ab7)
      (jcc_rel32_effect_exact 0x100001ab7 2 0xda) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned1ab7 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1ab7 wide).off (op1ab7 wide).raw := by
  change Slice image 0x1ab7 [0x0F, 0x82, 0xDA, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1abd (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1abd [0x3D, 0x00, 0x04, 0x00, 0x00]
    (cmp_eax_imm32_effect_step 0x100001abd 0x400)
    (cmp_eax_imm32_effect_exact 0x100001abd 0x400)

theorem pinned1abd (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1abd wide).off (op1abd wide).raw := by
  change Slice image 0x1abd [0x3D, 0x00, 0x04, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1ac2 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1ac2 [0x0F, 0x87, 0xCF, 0x00, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001ac2)
      (jcc_rel32_effect_step 0x100001ac2 7 0xcf) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001ac2)
      (jcc_rel32_effect_exact 0x100001ac2 7 0xcf) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned1ac2 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1ac2 wide).off (op1ac2 wide).raw := by
  change Slice image 0x1ac2 [0x0F, 0x87, 0xCF, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1ac8 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1ac8 [0x49, 0x89, 0xF7]
    (mov_r64_r64_effect_step 0x100001ac8 0x49 0xf7 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001ac8 0x49 0xf7 (by decide) (by decide))

theorem pinned1ac8 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1ac8 wide).off (op1ac8 wide).raw := by
  change Slice image 0x1ac8 [0x49, 0x89, 0xF7]
  exact sectionAt (by decide +kernel)

noncomputable def op1acb (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1acb [0x49, 0x89, 0xFD]
    (mov_r64_r64_effect_step 0x100001acb 0x49 0xfd (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001acb 0x49 0xfd (by decide) (by decide))

theorem pinned1acb (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1acb wide).off (op1acb wide).raw := by
  change Slice image 0x1acb [0x49, 0x89, 0xFD]
  exact sectionAt (by decide +kernel)

noncomputable def op1ace (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1ace [0x48, 0x8D, 0x85, 0x30, 0xFA, 0xFF, 0xFF]
    (lea_r64_effect_step 0x100001ace 0x48 (by decide) 0 (.base 5 (.d32 0xfffffa30)) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001ace 0x48 (by decide) 0 (.base 5 (.d32 0xfffffa30)) (by decide) (by decide) (by decide))

theorem pinned1ace (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1ace wide).off (op1ace wide).raw := by
  change Slice image 0x1ace [0x48, 0x8D, 0x85, 0x30, 0xFA, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op1ad5 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1ad5 [0x48, 0x89, 0x45, 0xB8]
    (mov_m64_r64_effect_step_data 0x100001ad5 0x48 (by decide) 0 (.base 5 (.d8 0xb8)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x100001ad5 0x48 (by decide) 0 (.base 5 (.d8 0xb8)) (by decide) (by decide) (by decide))

theorem pinned1ad5 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1ad5 wide).off (op1ad5 wide).raw := by
  change Slice image 0x1ad5 [0x48, 0x89, 0x45, 0xB8]
  exact sectionAt (by decide +kernel)

noncomputable def op1ad9 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1ad9 [0x48, 0xC7, 0x45, 0xC0, 0x00, 0x00, 0x00, 0x00]
    (mov_m64_imm32_effect_step_data 0x100001ad9 0x48 (by decide) (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide) 0x0)
    (mov_m64_imm32_effect_exact_data 0x100001ad9 0x48 (by decide) (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide) 0x0)

theorem pinned1ad9 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1ad9 wide).off (op1ad9 wide).raw := by
  change Slice image 0x1ad9 [0x48, 0xC7, 0x45, 0xC0, 0x00, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1ae1 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1ae1 [0x48, 0xC7, 0x45, 0xC8, 0x80, 0x05, 0x00, 0x00]
    (mov_m64_imm32_effect_step_data 0x100001ae1 0x48 (by decide) (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide) 0x580)
    (mov_m64_imm32_effect_exact_data 0x100001ae1 0x48 (by decide) (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide) 0x580)

theorem pinned1ae1 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1ae1 wide).off (op1ae1 wide).raw := by
  change Slice image 0x1ae1 [0x48, 0xC7, 0x45, 0xC8, 0x80, 0x05, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1ae9 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1ae9 [0xC7, 0x45, 0xD0, 0x00, 0x00, 0x00, 0x00]
    (mov_m32_imm32_effect_step_data 0x100001ae9 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide) 0x0)
    (mov_m32_imm32_effect_exact_data 0x100001ae9 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide) 0x0)

theorem pinned1ae9 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1ae9 wide).off (op1ae9 wide).raw := by
  change Slice image 0x1ae9 [0xC7, 0x45, 0xD0, 0x00, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1af0 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1af0 [0xE8, 0x30, 0xF8, 0xFF, 0xFF]
    (call_rel32_effect_step_data 0x100001af0 0xfffff830 (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x100001af0 0xfffff830 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned1af0 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1af0 wide).off (op1af0 wide).raw := by
  change Slice image 0x1af0 [0xE8, 0x30, 0xF8, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op1af5 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1af5 [0x31, 0xDB]
    (xor_r32_r32_effect_step 0x100001af5 0xdb (by decide))
    (xor_r32_r32_effect_exact 0x100001af5 0xdb (by decide))

theorem pinned1af5 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1af5 wide).off (op1af5 wide).raw := by
  change Slice image 0x1af5 [0x31, 0xDB]
  exact sectionAt (by decide +kernel)

noncomputable def op1af7 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1af7 [0x85, 0xC0]
    (test_r32_r32_effect_step 0x100001af7 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x100001af7 0xc0 (by decide))

theorem pinned1af7 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1af7 wide).off (op1af7 wide).raw := by
  change Slice image 0x1af7 [0x85, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op1af9 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1af9 [0x74, 0x64]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001af9)
      (jcc_rel8_effect_step 0x100001af9 4 0x64) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001af9)
      (jcc_rel8_effect_exact 0x100001af9 4 0x64) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned1af9 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1af9 wide).off (op1af9 wide).raw := by
  change Slice image 0x1af9 [0x74, 0x64]
  exact sectionAt (by decide +kernel)

noncomputable def op1afb [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1afb [0xE8, 0xD6, 0xF7, 0xFF, 0xFF]
    (call_rel32_effect_step_data 0x100001afb 0xfffff7d6 (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x100001afb 0xfffff7d6 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned1afb [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1afb wide).off (op1afb wide).raw := by
  change Slice image 0x1afb [0xE8, 0xD6, 0xF7, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op1b00 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1b00 [0x85, 0xC0]
    (test_r32_r32_effect_step 0x100001b00 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x100001b00 0xc0 (by decide))

theorem pinned1b00 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1b00 wide).off (op1b00 wide).raw := by
  change Slice image 0x1b00 [0x85, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op1b02 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1b02 [0x74, 0x5B]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001b02)
      (jcc_rel8_effect_step 0x100001b02 4 0x5b) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001b02)
      (jcc_rel8_effect_exact 0x100001b02 4 0x5b) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned1b02 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1b02 wide).off (op1b02 wide).raw := by
  change Slice image 0x1b02 [0x74, 0x5B]
  exact sectionAt (by decide +kernel)

noncomputable def op1b04 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1b04 [0x48, 0x8D, 0x35, 0xD2, 0x5C, 0x02, 0x00]
    (lea_r64_effect_step 0x100001b04 0x48 (by decide) 6 (.rip 0x25cd2) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001b04 0x48 (by decide) 6 (.rip 0x25cd2) (by decide) (by decide) (by decide))

theorem pinned1b04 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1b04 wide).off (op1b04 wide).raw := by
  change Slice image 0x1b04 [0x48, 0x8D, 0x35, 0xD2, 0x5C, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1b0b (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1b0b [0x48, 0x8D, 0x7D, 0xB8]
    (lea_r64_effect_step 0x100001b0b 0x48 (by decide) 7 (.base 5 (.d8 0xb8)) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001b0b 0x48 (by decide) 7 (.base 5 (.d8 0xb8)) (by decide) (by decide) (by decide))

theorem pinned1b0b (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1b0b wide).off (op1b0b wide).raw := by
  change Slice image 0x1b0b [0x48, 0x8D, 0x7D, 0xB8]
  exact sectionAt (by decide +kernel)

noncomputable def op1b0f [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1b0f [0xE8, 0xD4, 0xE6, 0xFF, 0xFF]
    (call_rel32_effect_step_data 0x100001b0f 0xffffe6d4 (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x100001b0f 0xffffe6d4 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned1b0f [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1b0f wide).off (op1b0f wide).raw := by
  change Slice image 0x1b0f [0xE8, 0xD4, 0xE6, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op1b14 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1b14 [0x41, 0x8B, 0x55, 0x08]
    (mov_r32_m32_effect_step_data 0x100001b14 0x41 (by decide) 2 (.base 13 (.d8 0x8)) (by decide) (by decide) (by decide))
    (mov_r32_m32_effect_exact_data 0x100001b14 0x41 (by decide) 2 (.base 13 (.d8 0x8)) (by decide) (by decide) (by decide))

theorem pinned1b14 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1b14 wide).off (op1b14 wide).raw := by
  change Slice image 0x1b14 [0x41, 0x8B, 0x55, 0x08]
  exact sectionAt (by decide +kernel)

noncomputable def op1b18 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1b18 [0x49, 0x83, 0xC5, 0x0C]
    (add_r64_imm8_effect_step 0x100001b18 0x49 0xc5 0xc (by decide) (by decide) (by decide))
    (add_r64_imm8_effect_exact 0x100001b18 0x49 0xc5 0xc (by decide) (by decide) (by decide))

theorem pinned1b18 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1b18 wide).off (op1b18 wide).raw := by
  change Slice image 0x1b18 [0x49, 0x83, 0xC5, 0x0C]
  exact sectionAt (by decide +kernel)

noncomputable def op1b1c (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1b1c [0x48, 0x8D, 0x7D, 0xB8]
    (lea_r64_effect_step 0x100001b1c 0x48 (by decide) 7 (.base 5 (.d8 0xb8)) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001b1c 0x48 (by decide) 7 (.base 5 (.d8 0xb8)) (by decide) (by decide) (by decide))

theorem pinned1b1c (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1b1c wide).off (op1b1c wide).raw := by
  change Slice image 0x1b1c [0x48, 0x8D, 0x7D, 0xB8]
  exact sectionAt (by decide +kernel)

noncomputable def op1b20 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1b20 [0x4C, 0x89, 0xEE]
    (mov_r64_r64_effect_step 0x100001b20 0x4c 0xee (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001b20 0x4c 0xee (by decide) (by decide))

theorem pinned1b20 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1b20 wide).off (op1b20 wide).raw := by
  change Slice image 0x1b20 [0x4C, 0x89, 0xEE]
  exact sectionAt (by decide +kernel)

noncomputable def op1b23 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1b23 [0xE8, 0x68, 0xE6, 0xFF, 0xFF]
    (call_rel32_effect_step_data 0x100001b23 0xffffe668 (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x100001b23 0xffffe668 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned1b23 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1b23 wide).off (op1b23 wide).raw := by
  change Slice image 0x1b23 [0xE8, 0x68, 0xE6, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op1b28 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1b28 [0x48, 0x8D, 0x35, 0xE3, 0x56, 0x02, 0x00]
    (lea_r64_effect_step 0x100001b28 0x48 (by decide) 6 (.rip 0x256e3) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001b28 0x48 (by decide) 6 (.rip 0x256e3) (by decide) (by decide) (by decide))

theorem pinned1b28 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1b28 wide).off (op1b28 wide).raw := by
  change Slice image 0x1b28 [0x48, 0x8D, 0x35, 0xE3, 0x56, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1b2f (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1b2f [0x4C, 0x8D, 0x6D, 0xB8]
    (lea_r64_effect_step 0x100001b2f 0x4c (by decide) 5 (.base 5 (.d8 0xb8)) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001b2f 0x4c (by decide) 5 (.base 5 (.d8 0xb8)) (by decide) (by decide) (by decide))

theorem pinned1b2f (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1b2f wide).off (op1b2f wide).raw := by
  change Slice image 0x1b2f [0x4C, 0x8D, 0x6D, 0xB8]
  exact sectionAt (by decide +kernel)

noncomputable def op1b33 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1b33 [0x4C, 0x89, 0xEF]
    (mov_r64_r64_effect_step 0x100001b33 0x4c 0xef (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001b33 0x4c 0xef (by decide) (by decide))

theorem pinned1b33 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1b33 wide).off (op1b33 wide).raw := by
  change Slice image 0x1b33 [0x4C, 0x89, 0xEF]
  exact sectionAt (by decide +kernel)

noncomputable def op1b36 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1b36 [0xE8, 0xAD, 0xE6, 0xFF, 0xFF]
    (call_rel32_effect_step_data 0x100001b36 0xffffe6ad (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x100001b36 0xffffe6ad (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned1b36 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1b36 wide).off (op1b36 wide).raw := by
  change Slice image 0x1b36 [0xE8, 0xAD, 0xE6, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op1b3b (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1b3b [0x45, 0x89, 0xE4]
    (mov_r32_r32_rex_effect_step 0x100001b3b 0x45 0xe4 (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x100001b3b 0x45 0xe4 (by decide) (by decide))

theorem pinned1b3b (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1b3b wide).off (op1b3b wide).raw := by
  change Slice image 0x1b3b [0x45, 0x89, 0xE4]
  exact sectionAt (by decide +kernel)

noncomputable def op1b3e (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1b3e [0x4C, 0x89, 0xEF]
    (mov_r64_r64_effect_step 0x100001b3e 0x4c 0xef (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001b3e 0x4c 0xef (by decide) (by decide))

theorem pinned1b3e (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1b3e wide).off (op1b3e wide).raw := by
  change Slice image 0x1b3e [0x4C, 0x89, 0xEF]
  exact sectionAt (by decide +kernel)

noncomputable def op1b41 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1b41 [0x4C, 0x89, 0xE6]
    (mov_r64_r64_effect_step 0x100001b41 0x4c 0xe6 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001b41 0x4c 0xe6 (by decide) (by decide))

theorem pinned1b41 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1b41 wide).off (op1b41 wide).raw := by
  change Slice image 0x1b41 [0x4C, 0x89, 0xE6]
  exact sectionAt (by decide +kernel)

noncomputable def op1b44 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1b44 [0xE8, 0xBB, 0xE6, 0xFF, 0xFF]
    (call_rel32_effect_step_data 0x100001b44 0xffffe6bb (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x100001b44 0xffffe6bb (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned1b44 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1b44 wide).off (op1b44 wide).raw := by
  change Slice image 0x1b44 [0xE8, 0xBB, 0xE6, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op1b49 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1b49 [0x48, 0x8D, 0x35, 0xDB, 0x54, 0x02, 0x00]
    (lea_r64_effect_step 0x100001b49 0x48 (by decide) 6 (.rip 0x254db) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001b49 0x48 (by decide) 6 (.rip 0x254db) (by decide) (by decide) (by decide))

theorem pinned1b49 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1b49 wide).off (op1b49 wide).raw := by
  change Slice image 0x1b49 [0x48, 0x8D, 0x35, 0xDB, 0x54, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1b50 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1b50 [0x4C, 0x89, 0xEF]
    (mov_r64_r64_effect_step 0x100001b50 0x4c 0xef (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001b50 0x4c 0xef (by decide) (by decide))

theorem pinned1b50 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1b50 wide).off (op1b50 wide).raw := by
  change Slice image 0x1b50 [0x4C, 0x89, 0xEF]
  exact sectionAt (by decide +kernel)

noncomputable def op1b53 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1b53 [0xE8, 0x90, 0xE6, 0xFF, 0xFF]
    (call_rel32_effect_step_data 0x100001b53 0xffffe690 (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x100001b53 0xffffe690 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned1b53 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1b53 wide).off (op1b53 wide).raw := by
  change Slice image 0x1b53 [0xE8, 0x90, 0xE6, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op1b58 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1b58 [0x41, 0x83, 0x7D, 0x18, 0x00]
    (cmp_m32_imm8_rex_effect_step_data 0x100001b58 0x41 (by decide) (.base 13 (.d8 0x18)) (by decide) (by decide) (by decide) 0x0)
    (cmp_m32_imm8_rex_effect_exact_data 0x100001b58 0x41 (by decide) (.base 13 (.d8 0x18)) (by decide) (by decide) (by decide) 0x0)

theorem pinned1b58 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1b58 wide).off (op1b58 wide).raw := by
  change Slice image 0x1b58 [0x41, 0x83, 0x7D, 0x18, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1b5d [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1b5d [0x74, 0x4C]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001b5d)
      (jcc_rel8_effect_step 0x100001b5d 4 0x4c) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001b5d)
      (jcc_rel8_effect_exact 0x100001b5d 4 0x4c) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned1b5d [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1b5d wide).off (op1b5d wide).raw := by
  change Slice image 0x1b5d [0x74, 0x4C]
  exact sectionAt (by decide +kernel)

noncomputable def op1b5f (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1b5f [0x48, 0x8D, 0xBD, 0x30, 0xFA, 0xFF, 0xFF]
    (lea_r64_effect_step 0x100001b5f 0x48 (by decide) 7 (.base 5 (.d32 0xfffffa30)) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001b5f 0x48 (by decide) 7 (.base 5 (.d32 0xfffffa30)) (by decide) (by decide) (by decide))

theorem pinned1b5f (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1b5f wide).off (op1b5f wide).raw := by
  change Slice image 0x1b5f [0x48, 0x8D, 0xBD, 0x30, 0xFA, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op1b66 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1b66 [0xBE, 0x80, 0x05, 0x00, 0x00]
    (mov_r32_imm32_effect_step 0x100001b66 0xbe (by decide) 0x580)
    (mov_r32_imm32_effect_exact 0x100001b66 0xbe (by decide) 0x580)

theorem pinned1b66 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1b66 wide).off (op1b66 wide).raw := by
  change Slice image 0x1b66 [0xBE, 0x80, 0x05, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1b6b [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1b6b [0xE8, 0x5C, 0xFD, 0xFF, 0xFF]
    (call_rel32_effect_step_data 0x100001b6b 0xfffffd5c (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x100001b6b 0xfffffd5c (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned1b6b [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1b6b wide).off (op1b6b wide).raw := by
  change Slice image 0x1b6b [0xE8, 0x5C, 0xFD, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op1b70 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1b70 [0x48, 0x8D, 0x3D, 0x05, 0xEB, 0x15, 0x00]
    (lea_r64_effect_step 0x100001b70 0x48 (by decide) 7 (.rip 0x15eb05) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001b70 0x48 (by decide) 7 (.rip 0x15eb05) (by decide) (by decide) (by decide))

theorem pinned1b70 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1b70 wide).off (op1b70 wide).raw := by
  change Slice image 0x1b70 [0x48, 0x8D, 0x3D, 0x05, 0xEB, 0x15, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1b77 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1b77 [0xBE, 0x0C, 0x40, 0x00, 0x00]
    (mov_r32_imm32_effect_step 0x100001b77 0xbe (by decide) 0x400c)
    (mov_r32_imm32_effect_exact 0x100001b77 0xbe (by decide) 0x400c)

theorem pinned1b77 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1b77 wide).off (op1b77 wide).raw := by
  change Slice image 0x1b77 [0xBE, 0x0C, 0x40, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1b7c [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1b7c [0xE8, 0x4B, 0xFD, 0xFF, 0xFF]
    (call_rel32_effect_step_data 0x100001b7c 0xfffffd4b (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x100001b7c 0xfffffd4b (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned1b7c [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1b7c wide).off (op1b7c wide).raw := by
  change Slice image 0x1b7c [0xE8, 0x4B, 0xFD, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op1b81 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1b81 [0x48, 0x8D, 0x3D, 0x08, 0x2B, 0x16, 0x00]
    (lea_r64_effect_step 0x100001b81 0x48 (by decide) 7 (.rip 0x162b08) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001b81 0x48 (by decide) 7 (.rip 0x162b08) (by decide) (by decide) (by decide))

theorem pinned1b81 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1b81 wide).off (op1b81 wide).raw := by
  change Slice image 0x1b81 [0x48, 0x8D, 0x3D, 0x08, 0x2B, 0x16, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1b88 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1b88 [0xBE, 0x01, 0x20, 0x00, 0x00]
    (mov_r32_imm32_effect_step 0x100001b88 0xbe (by decide) 0x2001)
    (mov_r32_imm32_effect_exact 0x100001b88 0xbe (by decide) 0x2001)

theorem pinned1b88 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1b88 wide).off (op1b88 wide).raw := by
  change Slice image 0x1b88 [0xBE, 0x01, 0x20, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1b8d [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1b8d [0xE8, 0x3A, 0xFD, 0xFF, 0xFF]
    (call_rel32_effect_step_data 0x100001b8d 0xfffffd3a (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x100001b8d 0xfffffd3a (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned1b8d [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1b8d wide).off (op1b8d wide).raw := by
  change Slice image 0x1b8d [0xE8, 0x3A, 0xFD, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op1b92 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1b92 [0xE8, 0x88, 0xFC, 0xFF, 0xFF]
    (call_rel32_effect_step_data 0x100001b92 0xfffffc88 (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x100001b92 0xfffffc88 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned1b92 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1b92 wide).off (op1b92 wide).raw := by
  change Slice image 0x1b92 [0xE8, 0x88, 0xFC, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op1b97 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1b97 [0x89, 0xD8]
    (mov_r32_r32_effect_step 0x100001b97 0xd8 (by decide))
    (mov_r32_r32_effect_exact 0x100001b97 0xd8 (by decide))

theorem pinned1b97 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1b97 wide).off (op1b97 wide).raw := by
  change Slice image 0x1b97 [0x89, 0xD8]
  exact sectionAt (by decide +kernel)

noncomputable def op1b99 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1b99 [0x48, 0x81, 0xC4, 0xA8, 0x05, 0x00, 0x00]
    (add_r64_imm32_effect_step 0x100001b99 0x48 0xc4 0x5a8 (by decide) (by decide) (by decide))
    (add_r64_imm32_effect_exact 0x100001b99 0x48 0xc4 0x5a8 (by decide) (by decide) (by decide))

theorem pinned1b99 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1b99 wide).off (op1b99 wide).raw := by
  change Slice image 0x1b99 [0x48, 0x81, 0xC4, 0xA8, 0x05, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1ba0 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1ba0 [0x5B]
    (pop_r64_effect_step_data 0x100001ba0 0x5b (by decide) (by decide))
    (pop_r64_effect_exact_data 0x100001ba0 0x5b (by decide))

theorem pinned1ba0 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1ba0 wide).off (op1ba0 wide).raw := by
  change Slice image 0x1ba0 [0x5B]
  exact sectionAt (by decide +kernel)

noncomputable def op1ba1 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1ba1 [0x41, 0x5C]
    (pop_r64_rex_effect_step_data 0x100001ba1 0x41 0x5c (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x100001ba1 0x41 0x5c (by decide) (by decide))

theorem pinned1ba1 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1ba1 wide).off (op1ba1 wide).raw := by
  change Slice image 0x1ba1 [0x41, 0x5C]
  exact sectionAt (by decide +kernel)

noncomputable def op1ba3 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1ba3 [0x41, 0x5D]
    (pop_r64_rex_effect_step_data 0x100001ba3 0x41 0x5d (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x100001ba3 0x41 0x5d (by decide) (by decide))

theorem pinned1ba3 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1ba3 wide).off (op1ba3 wide).raw := by
  change Slice image 0x1ba3 [0x41, 0x5D]
  exact sectionAt (by decide +kernel)

noncomputable def op1ba5 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1ba5 [0x41, 0x5E]
    (pop_r64_rex_effect_step_data 0x100001ba5 0x41 0x5e (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x100001ba5 0x41 0x5e (by decide) (by decide))

theorem pinned1ba5 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1ba5 wide).off (op1ba5 wide).raw := by
  change Slice image 0x1ba5 [0x41, 0x5E]
  exact sectionAt (by decide +kernel)

noncomputable def op1ba7 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1ba7 [0x41, 0x5F]
    (pop_r64_rex_effect_step_data 0x100001ba7 0x41 0x5f (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x100001ba7 0x41 0x5f (by decide) (by decide))

theorem pinned1ba7 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1ba7 wide).off (op1ba7 wide).raw := by
  change Slice image 0x1ba7 [0x41, 0x5F]
  exact sectionAt (by decide +kernel)

noncomputable def op1ba9 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1ba9 [0x5D]
    (pop_r64_effect_step_data 0x100001ba9 0x5d (by decide) (by decide))
    (pop_r64_effect_exact_data 0x100001ba9 0x5d (by decide))

theorem pinned1ba9 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1ba9 wide).off (op1ba9 wide).raw := by
  change Slice image 0x1ba9 [0x5D]
  exact sectionAt (by decide +kernel)

noncomputable def op1baa [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1baa [0xC3]
    (ret_effect_step_data 0x100001baa)
    (ret_effect_exact_data 0x100001baa)

theorem pinned1baa [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1baa wide).off (op1baa wide).raw := by
  change Slice image 0x1baa [0xC3]
  exact sectionAt (by decide +kernel)

noncomputable def op1bab [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1bab [0x48, 0x8B, 0x75, 0xC0]
    (mov_r64_m64_effect_step_data 0x100001bab 0x48 (by decide) 6 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x100001bab 0x48 (by decide) 6 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide))

theorem pinned1bab [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1bab wide).off (op1bab wide).raw := by
  change Slice image 0x1bab [0x48, 0x8B, 0x75, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op1baf (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1baf [0x48, 0x8D, 0xBD, 0x30, 0xFA, 0xFF, 0xFF]
    (lea_r64_effect_step 0x100001baf 0x48 (by decide) 7 (.base 5 (.d32 0xfffffa30)) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001baf 0x48 (by decide) 7 (.base 5 (.d32 0xfffffa30)) (by decide) (by decide) (by decide))

theorem pinned1baf (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1baf wide).off (op1baf wide).raw := by
  change Slice image 0x1baf [0x48, 0x8D, 0xBD, 0x30, 0xFA, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op1bb6 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1bb6 [0xE8, 0x42, 0xFB, 0xFF, 0xFF]
    (call_rel32_effect_step_data 0x100001bb6 0xfffffb42 (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x100001bb6 0xfffffb42 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned1bb6 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1bb6 wide).off (op1bb6 wide).raw := by
  change Slice image 0x1bb6 [0xE8, 0x42, 0xFB, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op1bbb (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1bbb [0x85, 0xC0]
    (test_r32_r32_effect_step 0x100001bbb 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x100001bbb 0xc0 (by decide))

theorem pinned1bbb (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1bbb wide).off (op1bbb wide).raw := by
  change Slice image 0x1bbb [0x85, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op1bbd [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1bbd [0x74, 0xA0]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001bbd)
      (jcc_rel8_effect_step 0x100001bbd 4 0xa0) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001bbd)
      (jcc_rel8_effect_exact 0x100001bbd 4 0xa0) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned1bbd [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1bbd wide).off (op1bbd wide).raw := by
  change Slice image 0x1bbd [0x74, 0xA0]
  exact sectionAt (by decide +kernel)

noncomputable def op1bbf (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1bbf [0x4C, 0x89, 0xFF]
    (mov_r64_r64_effect_step 0x100001bbf 0x4c 0xff (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001bbf 0x4c 0xff (by decide) (by decide))

theorem pinned1bbf (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1bbf wide).off (op1bbf wide).raw := by
  change Slice image 0x1bbf [0x4C, 0x89, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op1bc2 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1bc2 [0x4C, 0x89, 0xE6]
    (mov_r64_r64_effect_step 0x100001bc2 0x4c 0xe6 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001bc2 0x4c 0xe6 (by decide) (by decide))

theorem pinned1bc2 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1bc2 wide).off (op1bc2 wide).raw := by
  change Slice image 0x1bc2 [0x4C, 0x89, 0xE6]
  exact sectionAt (by decide +kernel)

noncomputable def op1bc5 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1bc5 [0xE8, 0x33, 0xFB, 0xFF, 0xFF]
    (call_rel32_effect_step_data 0x100001bc5 0xfffffb33 (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x100001bc5 0xfffffb33 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned1bc5 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1bc5 wide).off (op1bc5 wide).raw := by
  change Slice image 0x1bc5 [0xE8, 0x33, 0xFB, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op1bca (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1bca [0x85, 0xC0]
    (test_r32_r32_effect_step 0x100001bca 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x100001bca 0xc0 (by decide))

theorem pinned1bca (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1bca wide).off (op1bca wide).raw := by
  change Slice image 0x1bca [0x85, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op1bcc [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1bcc [0x74, 0x91]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001bcc)
      (jcc_rel8_effect_step 0x100001bcc 4 0x91) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001bcc)
      (jcc_rel8_effect_exact 0x100001bcc 4 0x91) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned1bcc [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1bcc wide).off (op1bcc wide).raw := by
  change Slice image 0x1bcc [0x74, 0x91]
  exact sectionAt (by decide +kernel)

noncomputable def op1bce (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1bce [0x4C, 0x89, 0xF7]
    (mov_r64_r64_effect_step 0x100001bce 0x4c 0xf7 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001bce 0x4c 0xf7 (by decide) (by decide))

theorem pinned1bce (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1bce wide).off (op1bce wide).raw := by
  change Slice image 0x1bce [0x4C, 0x89, 0xF7]
  exact sectionAt (by decide +kernel)

noncomputable def op1bd1 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1bd1 [0xE8, 0x04, 0x00, 0x00, 0x00]
    (call_rel32_effect_step_data 0x100001bd1 0x4 (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x100001bd1 0x4 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned1bd1 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1bd1 wide).off (op1bd1 wide).raw := by
  change Slice image 0x1bd1 [0xE8, 0x04, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1bd6 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1bd6 [0x89, 0xC3]
    (mov_r32_r32_effect_step 0x100001bd6 0xc3 (by decide))
    (mov_r32_r32_effect_exact 0x100001bd6 0xc3 (by decide))

theorem pinned1bd6 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1bd6 wide).off (op1bd6 wide).raw := by
  change Slice image 0x1bd6 [0x89, 0xC3]
  exact sectionAt (by decide +kernel)

noncomputable def op1bd8 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1bd8 [0xEB, 0x85]
    (jmp_rel8_effect_step_data 0x100001bd8 0x85 (Nat.lt_of_lt_of_le (by decide) wide))
    (jmp_rel8_effect_exact_data 0x100001bd8 0x85 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned1bd8 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1bd8 wide).off (op1bd8 wide).raw := by
  change Slice image 0x1bd8 [0xEB, 0x85]
  exact sectionAt (by decide +kernel)

noncomputable def op1bda [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1bda [0x55]
    (push_r64_effect_step_data 0x100001bda 0x55 (by decide))
    (push_r64_effect_exact_data 0x100001bda 0x55 (by decide))

theorem pinned1bda [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1bda wide).off (op1bda wide).raw := by
  change Slice image 0x1bda [0x55]
  exact sectionAt (by decide +kernel)

noncomputable def op1bdb (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1bdb [0x48, 0x89, 0xE5]
    (mov_r64_r64_effect_step 0x100001bdb 0x48 0xe5 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001bdb 0x48 0xe5 (by decide) (by decide))

theorem pinned1bdb (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1bdb wide).off (op1bdb wide).raw := by
  change Slice image 0x1bdb [0x48, 0x89, 0xE5]
  exact sectionAt (by decide +kernel)

noncomputable def op1bde [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1bde [0x41, 0x57]
    (push_r64_rex_effect_step_data 0x100001bde 0x41 0x57 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x100001bde 0x41 0x57 (by decide) (by decide))

theorem pinned1bde [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1bde wide).off (op1bde wide).raw := by
  change Slice image 0x1bde [0x41, 0x57]
  exact sectionAt (by decide +kernel)

noncomputable def op1be0 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1be0 [0x41, 0x56]
    (push_r64_rex_effect_step_data 0x100001be0 0x41 0x56 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x100001be0 0x41 0x56 (by decide) (by decide))

theorem pinned1be0 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1be0 wide).off (op1be0 wide).raw := by
  change Slice image 0x1be0 [0x41, 0x56]
  exact sectionAt (by decide +kernel)

noncomputable def op1be2 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1be2 [0x41, 0x55]
    (push_r64_rex_effect_step_data 0x100001be2 0x41 0x55 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x100001be2 0x41 0x55 (by decide) (by decide))

theorem pinned1be2 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1be2 wide).off (op1be2 wide).raw := by
  change Slice image 0x1be2 [0x41, 0x55]
  exact sectionAt (by decide +kernel)

noncomputable def op1be4 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1be4 [0x41, 0x54]
    (push_r64_rex_effect_step_data 0x100001be4 0x41 0x54 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x100001be4 0x41 0x54 (by decide) (by decide))

theorem pinned1be4 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1be4 wide).off (op1be4 wide).raw := by
  change Slice image 0x1be4 [0x41, 0x54]
  exact sectionAt (by decide +kernel)

noncomputable def op1be6 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1be6 [0x53]
    (push_r64_effect_step_data 0x100001be6 0x53 (by decide))
    (push_r64_effect_exact_data 0x100001be6 0x53 (by decide))

theorem pinned1be6 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1be6 wide).off (op1be6 wide).raw := by
  change Slice image 0x1be6 [0x53]
  exact sectionAt (by decide +kernel)

noncomputable def op1be7 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1be7 [0x48, 0x83, 0xEC, 0x38]
    (sub_r64_imm8_effect_step 0x100001be7 0x48 0xec 0x38 (by decide) (by decide) (by decide))
    (sub_r64_imm8_effect_exact 0x100001be7 0x48 0xec 0x38 (by decide) (by decide) (by decide))

theorem pinned1be7 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1be7 wide).off (op1be7 wide).raw := by
  change Slice image 0x1be7 [0x48, 0x83, 0xEC, 0x38]
  exact sectionAt (by decide +kernel)

noncomputable def op1beb (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1beb [0x48, 0x89, 0xFB]
    (mov_r64_r64_effect_step 0x100001beb 0x48 0xfb (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001beb 0x48 0xfb (by decide) (by decide))

theorem pinned1beb (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1beb wide).off (op1beb wide).raw := by
  change Slice image 0x1beb [0x48, 0x89, 0xFB]
  exact sectionAt (by decide +kernel)

noncomputable def op1bee [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1bee [0xC7, 0x45, 0xB4, 0x00, 0x00, 0x00, 0x00]
    (mov_m32_imm32_effect_step_data 0x100001bee (.base 5 (.d8 0xb4)) (by decide) (by decide) (by decide) 0x0)
    (mov_m32_imm32_effect_exact_data 0x100001bee (.base 5 (.d8 0xb4)) (by decide) (by decide) (by decide) 0x0)

theorem pinned1bee [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1bee wide).off (op1bee wide).raw := by
  change Slice image 0x1bee [0xC7, 0x45, 0xB4, 0x00, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1bf5 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1bf5 [0xE8, 0xF4, 0x05, 0x00, 0x00]
    (call_rel32_effect_step_data 0x100001bf5 0x5f4 (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x100001bf5 0x5f4 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned1bf5 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1bf5 wide).off (op1bf5 wide).raw := by
  change Slice image 0x1bf5 [0xE8, 0xF4, 0x05, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1bfa (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1bfa [0x45, 0x31, 0xED]
    (xor_r32_r32_rex_effect_step 0x100001bfa 0x45 0xed (by decide) (by decide))
    (xor_r32_r32_rex_effect_exact 0x100001bfa 0x45 0xed (by decide) (by decide))

theorem pinned1bfa (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1bfa wide).off (op1bfa wide).raw := by
  change Slice image 0x1bfa [0x45, 0x31, 0xED]
  exact sectionAt (by decide +kernel)

noncomputable def op1bfd (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1bfd [0x85, 0xC0]
    (test_r32_r32_effect_step 0x100001bfd 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x100001bfd 0xc0 (by decide))

theorem pinned1bfd (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1bfd wide).off (op1bfd wide).raw := by
  change Slice image 0x1bfd [0x85, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op1bff [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1bff [0x0F, 0x84, 0x5F, 0x05, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001bff)
      (jcc_rel32_effect_step 0x100001bff 4 0x55f) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001bff)
      (jcc_rel32_effect_exact 0x100001bff 4 0x55f) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned1bff [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1bff wide).off (op1bff wide).raw := by
  change Slice image 0x1bff [0x0F, 0x84, 0x5F, 0x05, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1c05 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1c05 [0x48, 0x89, 0x5D, 0xA8]
    (mov_m64_r64_effect_step_data 0x100001c05 0x48 (by decide) 3 (.base 5 (.d8 0xa8)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x100001c05 0x48 (by decide) 3 (.base 5 (.d8 0xa8)) (by decide) (by decide) (by decide))

theorem pinned1c05 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1c05 wide).off (op1c05 wide).raw := by
  change Slice image 0x1c05 [0x48, 0x89, 0x5D, 0xA8]
  exact sectionAt (by decide +kernel)

noncomputable def op1c09 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1c09 [0x48, 0x8D, 0x3D, 0x80, 0x2A, 0x16, 0x00]
    (lea_r64_effect_step 0x100001c09 0x48 (by decide) 7 (.rip 0x162a80) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001c09 0x48 (by decide) 7 (.rip 0x162a80) (by decide) (by decide) (by decide))

theorem pinned1c09 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1c09 wide).off (op1c09 wide).raw := by
  change Slice image 0x1c09 [0x48, 0x8D, 0x3D, 0x80, 0x2A, 0x16, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1c10 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1c10 [0x48, 0x8D, 0x35, 0xBE, 0x5A, 0x02, 0x00]
    (lea_r64_effect_step 0x100001c10 0x48 (by decide) 6 (.rip 0x25abe) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001c10 0x48 (by decide) 6 (.rip 0x25abe) (by decide) (by decide) (by decide))

theorem pinned1c10 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1c10 wide).off (op1c10 wide).raw := by
  change Slice image 0x1c10 [0x48, 0x8D, 0x35, 0xBE, 0x5A, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1c17 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1c17 [0xBA, 0x0D, 0x00, 0x00, 0x00]
    (mov_r32_imm32_effect_step 0x100001c17 0xba (by decide) 0xd)
    (mov_r32_imm32_effect_exact 0x100001c17 0xba (by decide) 0xd)

theorem pinned1c17 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1c17 wide).off (op1c17 wide).raw := by
  change Slice image 0x1c17 [0xBA, 0x0D, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1c1c [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1c1c [0xE8, 0xEC, 0xE4, 0xFF, 0xFF]
    (call_rel32_effect_step_data 0x100001c1c 0xffffe4ec (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x100001c1c 0xffffe4ec (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned1c1c [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1c1c wide).off (op1c1c wide).raw := by
  change Slice image 0x1c1c [0xE8, 0xEC, 0xE4, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op1c21 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1c21 [0x85, 0xC0]
    (test_r32_r32_effect_step 0x100001c21 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x100001c21 0xc0 (by decide))

theorem pinned1c21 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1c21 wide).off (op1c21 wide).raw := by
  change Slice image 0x1c21 [0x85, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op1c23 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1c23 [0x0F, 0x85, 0x3B, 0x05, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001c23)
      (jcc_rel32_effect_step 0x100001c23 5 0x53b) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001c23)
      (jcc_rel32_effect_exact 0x100001c23 5 0x53b) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned1c23 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1c23 wide).off (op1c23 wide).raw := by
  change Slice image 0x1c23 [0x0F, 0x85, 0x3B, 0x05, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1c29 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1c29 [0x4C, 0x8D, 0x3D, 0xFA, 0x57, 0x02, 0x00]
    (lea_r64_effect_step 0x100001c29 0x4c (by decide) 7 (.rip 0x257fa) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001c29 0x4c (by decide) 7 (.rip 0x257fa) (by decide) (by decide) (by decide))

theorem pinned1c29 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1c29 wide).off (op1c29 wide).raw := by
  change Slice image 0x1c29 [0x4C, 0x8D, 0x3D, 0xFA, 0x57, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1c30 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1c30 [0x48, 0x8D, 0x1D, 0xBD, 0x56, 0x02, 0x00]
    (lea_r64_effect_step 0x100001c30 0x48 (by decide) 3 (.rip 0x256bd) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001c30 0x48 (by decide) 3 (.rip 0x256bd) (by decide) (by decide) (by decide))

theorem pinned1c30 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1c30 wide).off (op1c30 wide).raw := by
  change Slice image 0x1c30 [0x48, 0x8D, 0x1D, 0xBD, 0x56, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1c37 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1c37 [0x31, 0xC0]
    (xor_r32_r32_effect_step 0x100001c37 0xc0 (by decide))
    (xor_r32_r32_effect_exact 0x100001c37 0xc0 (by decide))

theorem pinned1c37 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1c37 wide).off (op1c37 wide).raw := by
  change Slice image 0x1c37 [0x31, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op1c39 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1c39 [0x48, 0x89, 0x45, 0xC0]
    (mov_m64_r64_effect_step_data 0x100001c39 0x48 (by decide) 0 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x100001c39 0x48 (by decide) 0 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide))

theorem pinned1c39 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1c39 wide).off (op1c39 wide).raw := by
  change Slice image 0x1c39 [0x48, 0x89, 0x45, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op1c3d (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1c3d [0x45, 0x31, 0xED]
    (xor_r32_r32_rex_effect_step 0x100001c3d 0x45 0xed (by decide) (by decide))
    (xor_r32_r32_rex_effect_exact 0x100001c3d 0x45 0xed (by decide) (by decide))

theorem pinned1c3d (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1c3d wide).off (op1c3d wide).raw := by
  change Slice image 0x1c3d [0x45, 0x31, 0xED]
  exact sectionAt (by decide +kernel)

noncomputable def op1c40 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1c40 [0xC7, 0x45, 0xB8, 0x00, 0x00, 0x00, 0x00]
    (mov_m32_imm32_effect_step_data 0x100001c40 (.base 5 (.d8 0xb8)) (by decide) (by decide) (by decide) 0x0)
    (mov_m32_imm32_effect_exact_data 0x100001c40 (.base 5 (.d8 0xb8)) (by decide) (by decide) (by decide) 0x0)

theorem pinned1c40 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1c40 wide).off (op1c40 wide).raw := by
  change Slice image 0x1c40 [0xC7, 0x45, 0xB8, 0x00, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1c47 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1c47 [0xC7, 0x45, 0xD4, 0x00, 0x00, 0x00, 0x00]
    (mov_m32_imm32_effect_step_data 0x100001c47 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide) 0x0)
    (mov_m32_imm32_effect_exact_data 0x100001c47 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide) 0x0)

theorem pinned1c47 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1c47 wide).off (op1c47 wide).raw := by
  change Slice image 0x1c47 [0xC7, 0x45, 0xD4, 0x00, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1c4e [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1c4e [0xC7, 0x45, 0xCC, 0x00, 0x00, 0x00, 0x00]
    (mov_m32_imm32_effect_step_data 0x100001c4e (.base 5 (.d8 0xcc)) (by decide) (by decide) (by decide) 0x0)
    (mov_m32_imm32_effect_exact_data 0x100001c4e (.base 5 (.d8 0xcc)) (by decide) (by decide) (by decide) 0x0)

theorem pinned1c4e [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1c4e wide).off (op1c4e wide).raw := by
  change Slice image 0x1c4e [0xC7, 0x45, 0xCC, 0x00, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1c55 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1c55 [0xC7, 0x45, 0xD0, 0x00, 0x00, 0x00, 0x00]
    (mov_m32_imm32_effect_step_data 0x100001c55 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide) 0x0)
    (mov_m32_imm32_effect_exact_data 0x100001c55 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide) 0x0)

theorem pinned1c55 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1c55 wide).off (op1c55 wide).raw := by
  change Slice image 0x1c55 [0xC7, 0x45, 0xD0, 0x00, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1c5c [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1c5c [0xE8, 0x8D, 0x05, 0x00, 0x00]
    (call_rel32_effect_step_data 0x100001c5c 0x58d (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x100001c5c 0x58d (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned1c5c [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1c5c wide).off (op1c5c wide).raw := by
  change Slice image 0x1c5c [0xE8, 0x8D, 0x05, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1c61 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1c61 [0x85, 0xC0]
    (test_r32_r32_effect_step 0x100001c61 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x100001c61 0xc0 (by decide))

theorem pinned1c61 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1c61 wide).off (op1c61 wide).raw := by
  change Slice image 0x1c61 [0x85, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op1c63 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1c63 [0x0F, 0x84, 0xF8, 0x04, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001c63)
      (jcc_rel32_effect_step 0x100001c63 4 0x4f8) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001c63)
      (jcc_rel32_effect_exact 0x100001c63 4 0x4f8) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned1c63 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1c63 wide).off (op1c63 wide).raw := by
  change Slice image 0x1c63 [0x0F, 0x84, 0xF8, 0x04, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1c69 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1c69 [0x80, 0x3D, 0x20, 0x2A, 0x16, 0x00, 0x00]
    (cmp_m8_imm8_effect_step_data 0x100001c69 (.rip 0x162a20) (by decide) (by decide) (by decide) 0x0)
    (cmp_m8_imm8_effect_exact_data 0x100001c69 (.rip 0x162a20) (by decide) (by decide) (by decide) 0x0)

theorem pinned1c69 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1c69 wide).off (op1c69 wide).raw := by
  change Slice image 0x1c69 [0x80, 0x3D, 0x20, 0x2A, 0x16, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1c70 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1c70 [0x0F, 0x84, 0x03, 0x04, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001c70)
      (jcc_rel32_effect_step 0x100001c70 4 0x403) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001c70)
      (jcc_rel32_effect_exact 0x100001c70 4 0x403) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned1c70 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1c70 wide).off (op1c70 wide).raw := by
  change Slice image 0x1c70 [0x0F, 0x84, 0x03, 0x04, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1c76 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1c76 [0x4C, 0x8D, 0x35, 0x13, 0x2A, 0x16, 0x00]
    (lea_r64_effect_step 0x100001c76 0x4c (by decide) 6 (.rip 0x162a13) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001c76 0x4c (by decide) 6 (.rip 0x162a13) (by decide) (by decide) (by decide))

theorem pinned1c76 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1c76 wide).off (op1c76 wide).raw := by
  change Slice image 0x1c76 [0x4C, 0x8D, 0x35, 0x13, 0x2A, 0x16, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1c7d (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1c7d [0x4C, 0x89, 0xF7]
    (mov_r64_r64_effect_step 0x100001c7d 0x4c 0xf7 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001c7d 0x4c 0xf7 (by decide) (by decide))

theorem pinned1c7d (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1c7d wide).off (op1c7d wide).raw := by
  change Slice image 0x1c7d [0x4C, 0x89, 0xF7]
  exact sectionAt (by decide +kernel)

noncomputable def op1c80 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1c80 [0xBE, 0x3A, 0x00, 0x00, 0x00]
    (mov_r32_imm32_effect_step 0x100001c80 0xbe (by decide) 0x3a)
    (mov_r32_imm32_effect_exact 0x100001c80 0xbe (by decide) 0x3a)

theorem pinned1c80 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1c80 wide).off (op1c80 wide).raw := by
  change Slice image 0x1c80 [0xBE, 0x3A, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1c85 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1c85 [0xE8, 0xB3, 0xE4, 0xFF, 0xFF]
    (call_rel32_effect_step_data 0x100001c85 0xffffe4b3 (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x100001c85 0xffffe4b3 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned1c85 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1c85 wide).off (op1c85 wide).raw := by
  change Slice image 0x1c85 [0xE8, 0xB3, 0xE4, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op1c8a (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1c8a [0x48, 0x85, 0xC0]
    (test_r64_r64_effect_step 0x100001c8a 0x48 0xc0 (by decide) (by decide))
    (test_r64_r64_effect_exact 0x100001c8a 0x48 0xc0 (by decide) (by decide))

theorem pinned1c8a (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1c8a wide).off (op1c8a wide).raw := by
  change Slice image 0x1c8a [0x48, 0x85, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op1c8d [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1c8d [0x0F, 0x84, 0xCE, 0x04, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001c8d)
      (jcc_rel32_effect_step 0x100001c8d 4 0x4ce) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001c8d)
      (jcc_rel32_effect_exact 0x100001c8d 4 0x4ce) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned1c8d [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1c8d wide).off (op1c8d wide).raw := by
  change Slice image 0x1c8d [0x0F, 0x84, 0xCE, 0x04, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1c93 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1c93 [0x49, 0x89, 0xC4]
    (mov_r64_r64_effect_step 0x100001c93 0x49 0xc4 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001c93 0x49 0xc4 (by decide) (by decide))

theorem pinned1c93 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1c93 wide).off (op1c93 wide).raw := by
  change Slice image 0x1c93 [0x49, 0x89, 0xC4]
  exact sectionAt (by decide +kernel)

noncomputable def op1c96 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1c96 [0x44, 0x89, 0x6D, 0xBC]
    (mov_m32_r32_effect_step_data 0x100001c96 0x44 (by decide) 5 (.base 5 (.d8 0xbc)) (by decide) (by decide) (by decide))
    (mov_m32_r32_effect_exact_data 0x100001c96 0x44 (by decide) 5 (.base 5 (.d8 0xbc)) (by decide) (by decide) (by decide))

theorem pinned1c96 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1c96 wide).off (op1c96 wide).raw := by
  change Slice image 0x1c96 [0x44, 0x89, 0x6D, 0xBC]
  exact sectionAt (by decide +kernel)

noncomputable def op1c9a (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1c9a [0x49, 0x89, 0xC5]
    (mov_r64_r64_effect_step 0x100001c9a 0x49 0xc5 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001c9a 0x49 0xc5 (by decide) (by decide))

theorem pinned1c9a (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1c9a wide).off (op1c9a wide).raw := by
  change Slice image 0x1c9a [0x49, 0x89, 0xC5]
  exact sectionAt (by decide +kernel)

noncomputable def op1c9d (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1c9d [0x4D, 0x29, 0xF5]
    (sub_r64_r64_effect_step 0x100001c9d 0x4d 0xf5 (by decide) (by decide))
    (sub_r64_r64_effect_exact 0x100001c9d 0x4d 0xf5 (by decide) (by decide))

theorem pinned1c9d (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1c9d wide).off (op1c9d wide).raw := by
  change Slice image 0x1c9d [0x4D, 0x29, 0xF5]
  exact sectionAt (by decide +kernel)

noncomputable def op1ca0 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1ca0 [0x0F, 0x84, 0xBB, 0x04, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001ca0)
      (jcc_rel32_effect_step 0x100001ca0 4 0x4bb) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001ca0)
      (jcc_rel32_effect_exact 0x100001ca0 4 0x4bb) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned1ca0 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1ca0 wide).off (op1ca0 wide).raw := by
  change Slice image 0x1ca0 [0x0F, 0x84, 0xBB, 0x04, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1ca6 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1ca6 [0x4C, 0x89, 0xF2]
    (mov_r64_r64_effect_step 0x100001ca6 0x4c 0xf2 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001ca6 0x4c 0xf2 (by decide) (by decide))

theorem pinned1ca6 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1ca6 wide).off (op1ca6 wide).raw := by
  change Slice image 0x1ca6 [0x4C, 0x89, 0xF2]
  exact sectionAt (by decide +kernel)

noncomputable def op1ca9 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1ca9 [0x49, 0x89, 0xDE]
    (mov_r64_r64_effect_step 0x100001ca9 0x49 0xde (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001ca9 0x49 0xde (by decide) (by decide))

theorem pinned1ca9 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1ca9 wide).off (op1ca9 wide).raw := by
  change Slice image 0x1ca9 [0x49, 0x89, 0xDE]
  exact sectionAt (by decide +kernel)

noncomputable def op1cac (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1cac [0x4C, 0x89, 0xFB]
    (mov_r64_r64_effect_step 0x100001cac 0x4c 0xfb (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001cac 0x4c 0xfb (by decide) (by decide))

theorem pinned1cac (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1cac wide).off (op1cac wide).raw := by
  change Slice image 0x1cac [0x4C, 0x89, 0xFB]
  exact sectionAt (by decide +kernel)

noncomputable def op1caf [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1caf [0x76, 0x53]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001caf)
      (jcc_rel8_effect_step 0x100001caf 6 0x53) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001caf)
      (jcc_rel8_effect_exact 0x100001caf 6 0x53) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned1caf [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1caf wide).off (op1caf wide).raw := by
  change Slice image 0x1caf [0x76, 0x53]
  exact sectionAt (by decide +kernel)

noncomputable def op1cb1 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1cb1 [0x45, 0x31, 0xFF]
    (xor_r32_r32_rex_effect_step 0x100001cb1 0x45 0xff (by decide) (by decide))
    (xor_r32_r32_rex_effect_exact 0x100001cb1 0x45 0xff (by decide) (by decide))

theorem pinned1cb1 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1cb1 wide).off (op1cb1 wide).raw := by
  change Slice image 0x1cb1 [0x45, 0x31, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op1cb4 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1cb4 [0x41, 0x0F, 0xBE, 0x34, 0x17]
    (movsx_r32_m8_rex_effect_step_data 0x100001cb4 0x41 (by decide) 6 (.sib 15 (some 2) 0 .none) (by decide) (by decide) (by decide))
    (movsx_r32_m8_rex_effect_exact_data 0x100001cb4 0x41 (by decide) 6 (.sib 15 (some 2) 0 .none) (by decide) (by decide) (by decide))

theorem pinned1cb4 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1cb4 wide).off (op1cb4 wide).raw := by
  change Slice image 0x1cb4 [0x41, 0x0F, 0xBE, 0x34, 0x17]
  exact sectionAt (by decide +kernel)

noncomputable def op1cb9 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1cb9 [0x8D, 0x4E, 0xBF]
    (lea_r32_effect_step 0x100001cb9 1 (.base 6 (.d8 0xbf)) (by decide) (by decide) (by decide))
    (lea_r32_effect_exact 0x100001cb9 1 (.base 6 (.d8 0xbf)) (by decide) (by decide) (by decide))

theorem pinned1cb9 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1cb9 wide).off (op1cb9 wide).raw := by
  change Slice image 0x1cb9 [0x8D, 0x4E, 0xBF]
  exact sectionAt (by decide +kernel)

noncomputable def op1cbc (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1cbc [0x8D, 0x46, 0x20]
    (lea_r32_effect_step 0x100001cbc 0 (.base 6 (.d8 0x20)) (by decide) (by decide) (by decide))
    (lea_r32_effect_exact 0x100001cbc 0 (.base 6 (.d8 0x20)) (by decide) (by decide) (by decide))

theorem pinned1cbc (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1cbc wide).off (op1cbc wide).raw := by
  change Slice image 0x1cbc [0x8D, 0x46, 0x20]
  exact sectionAt (by decide +kernel)

noncomputable def op1cbf (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1cbf [0x83, 0xF9, 0x1A]
    (cmp_r32_imm8_effect_step 0x100001cbf 0xf9 0x1a (by decide) (by decide))
    (cmp_r32_imm8_effect_exact 0x100001cbf 0xf9 0x1a (by decide) (by decide))

theorem pinned1cbf (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1cbf wide).off (op1cbf wide).raw := by
  change Slice image 0x1cbf [0x83, 0xF9, 0x1A]
  exact sectionAt (by decide +kernel)

noncomputable def op1cc2 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1cc2 [0x0F, 0x43, 0xC6]
    (StepEffect.atFlags fun c => (cmov_r32_r32_effect_step 0x100001cc2 3 0xc6 (by decide) c))
    (StepExact.atFlags fun c => (cmov_r32_r32_effect_exact 0x100001cc2 3 0xc6 (by decide) c))

theorem pinned1cc2 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1cc2 wide).off (op1cc2 wide).raw := by
  change Slice image 0x1cc2 [0x0F, 0x43, 0xC6]
  exact sectionAt (by decide +kernel)

noncomputable def op1cc5 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1cc5 [0x83, 0xF8, 0x61]
    (cmp_r32_imm8_effect_step 0x100001cc5 0xf8 0x61 (by decide) (by decide))
    (cmp_r32_imm8_effect_exact 0x100001cc5 0xf8 0x61 (by decide) (by decide))

theorem pinned1cc5 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1cc5 wide).off (op1cc5 wide).raw := by
  change Slice image 0x1cc5 [0x83, 0xF8, 0x61]
  exact sectionAt (by decide +kernel)

noncomputable def op1cc8 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1cc8 [0x7C, 0x0F]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001cc8)
      (jcc_rel8_effect_step 0x100001cc8 12 0xf) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001cc8)
      (jcc_rel8_effect_exact 0x100001cc8 12 0xf) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned1cc8 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1cc8 wide).off (op1cc8 wide).raw := by
  change Slice image 0x1cc8 [0x7C, 0x0F]
  exact sectionAt (by decide +kernel)

noncomputable def op1cca (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1cca [0x8D, 0x4E, 0xD0]
    (lea_r32_effect_step 0x100001cca 1 (.base 6 (.d8 0xd0)) (by decide) (by decide) (by decide))
    (lea_r32_effect_exact 0x100001cca 1 (.base 6 (.d8 0xd0)) (by decide) (by decide) (by decide))

theorem pinned1cca (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1cca wide).off (op1cca wide).raw := by
  change Slice image 0x1cca [0x8D, 0x4E, 0xD0]
  exact sectionAt (by decide +kernel)

noncomputable def op1ccd (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1ccd [0x80, 0xF9, 0x0A]
    (cmp_r8_imm8_effect_step 0x100001ccd 0xf9 0xa (by decide) (by decide) (by decide))
    (cmp_r8_imm8_effect_exact 0x100001ccd 0xf9 0xa (by decide) (by decide) (by decide))

theorem pinned1ccd (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1ccd wide).off (op1ccd wide).raw := by
  change Slice image 0x1ccd [0x80, 0xF9, 0x0A]
  exact sectionAt (by decide +kernel)

noncomputable def op1cd0 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1cd0 [0x72, 0x2A]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001cd0)
      (jcc_rel8_effect_step 0x100001cd0 2 0x2a) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001cd0)
      (jcc_rel8_effect_exact 0x100001cd0 2 0x2a) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned1cd0 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1cd0 wide).off (op1cd0 wide).raw := by
  change Slice image 0x1cd0 [0x72, 0x2A]
  exact sectionAt (by decide +kernel)

noncomputable def op1cd2 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1cd2 [0x83, 0xF8, 0x7B]
    (cmp_r32_imm8_effect_step 0x100001cd2 0xf8 0x7b (by decide) (by decide))
    (cmp_r32_imm8_effect_exact 0x100001cd2 0xf8 0x7b (by decide) (by decide))

theorem pinned1cd2 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1cd2 wide).off (op1cd2 wide).raw := by
  change Slice image 0x1cd2 [0x83, 0xF8, 0x7B]
  exact sectionAt (by decide +kernel)

noncomputable def op1cd5 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1cd5 [0x73, 0x09]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001cd5)
      (jcc_rel8_effect_step 0x100001cd5 3 0x9) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001cd5)
      (jcc_rel8_effect_exact 0x100001cd5 3 0x9) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned1cd5 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1cd5 wide).off (op1cd5 wide).raw := by
  change Slice image 0x1cd5 [0x73, 0x09]
  exact sectionAt (by decide +kernel)

noncomputable def op1cd7 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1cd7 [0xEB, 0x23]
    (jmp_rel8_effect_step_data 0x100001cd7 0x23 (Nat.lt_of_lt_of_le (by decide) wide))
    (jmp_rel8_effect_exact_data 0x100001cd7 0x23 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned1cd7 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1cd7 wide).off (op1cd7 wide).raw := by
  change Slice image 0x1cd7 [0xEB, 0x23]
  exact sectionAt (by decide +kernel)

noncomputable def op1cd9 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1cd9 [0x8D, 0x46, 0xD0]
    (lea_r32_effect_step 0x100001cd9 0 (.base 6 (.d8 0xd0)) (by decide) (by decide) (by decide))
    (lea_r32_effect_exact 0x100001cd9 0 (.base 6 (.d8 0xd0)) (by decide) (by decide) (by decide))

theorem pinned1cd9 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1cd9 wide).off (op1cd9 wide).raw := by
  change Slice image 0x1cd9 [0x8D, 0x46, 0xD0]
  exact sectionAt (by decide +kernel)

noncomputable def op1cdc (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1cdc [0x3C, 0x0A]
    (cmp_al_imm8_effect_step 0x100001cdc 0xa)
    (cmp_al_imm8_effect_exact 0x100001cdc 0xa)

theorem pinned1cdc (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1cdc wide).off (op1cdc wide).raw := by
  change Slice image 0x1cdc [0x3C, 0x0A]
  exact sectionAt (by decide +kernel)

noncomputable def op1cde [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1cde [0x72, 0x1C]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001cde)
      (jcc_rel8_effect_step 0x100001cde 2 0x1c) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001cde)
      (jcc_rel8_effect_exact 0x100001cde 2 0x1c) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned1cde [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1cde wide).off (op1cde wide).raw := by
  change Slice image 0x1cde [0x72, 0x1C]
  exact sectionAt (by decide +kernel)

noncomputable def op1ce0 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1ce0 [0x48, 0x8D, 0x3D, 0xC7, 0x58, 0x02, 0x00]
    (lea_r64_effect_step 0x100001ce0 0x48 (by decide) 7 (.rip 0x258c7) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001ce0 0x48 (by decide) 7 (.rip 0x258c7) (by decide) (by decide) (by decide))

theorem pinned1ce0 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1ce0 wide).off (op1ce0 wide).raw := by
  change Slice image 0x1ce0 [0x48, 0x8D, 0x3D, 0xC7, 0x58, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1ce7 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1ce7 [0xE8, 0x51, 0xE4, 0xFF, 0xFF]
    (call_rel32_effect_step_data 0x100001ce7 0xffffe451 (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x100001ce7 0xffffe451 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned1ce7 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1ce7 wide).off (op1ce7 wide).raw := by
  change Slice image 0x1ce7 [0xE8, 0x51, 0xE4, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op1cec (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1cec [0x48, 0x8D, 0x15, 0x9D, 0x29, 0x16, 0x00]
    (lea_r64_effect_step 0x100001cec 0x48 (by decide) 2 (.rip 0x16299d) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001cec 0x48 (by decide) 2 (.rip 0x16299d) (by decide) (by decide) (by decide))

theorem pinned1cec (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1cec wide).off (op1cec wide).raw := by
  change Slice image 0x1cec [0x48, 0x8D, 0x15, 0x9D, 0x29, 0x16, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1cf3 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1cf3 [0x48, 0x85, 0xC0]
    (test_r64_r64_effect_step 0x100001cf3 0x48 0xc0 (by decide) (by decide))
    (test_r64_r64_effect_exact 0x100001cf3 0x48 0xc0 (by decide) (by decide))

theorem pinned1cf3 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1cf3 wide).off (op1cf3 wide).raw := by
  change Slice image 0x1cf3 [0x48, 0x85, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op1cf6 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1cf6 [0x0F, 0x84, 0x65, 0x04, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001cf6)
      (jcc_rel32_effect_step 0x100001cf6 4 0x465) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001cf6)
      (jcc_rel32_effect_exact 0x100001cf6 4 0x465) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned1cf6 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1cf6 wide).off (op1cf6 wide).raw := by
  change Slice image 0x1cf6 [0x0F, 0x84, 0x65, 0x04, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1cfc (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1cfc [0x49, 0xFF, 0xC7]
    (inc_r64_effect_step 0x100001cfc 0x49 0xc7 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x100001cfc 0x49 0xc7 (by decide) (by decide) (by decide))

theorem pinned1cfc (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1cfc wide).off (op1cfc wide).raw := by
  change Slice image 0x1cfc [0x49, 0xFF, 0xC7]
  exact sectionAt (by decide +kernel)

noncomputable def op1cff (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1cff [0x4D, 0x39, 0xFD]
    (cmp_r64_r64_effect_step 0x100001cff 0x4d 0xfd (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x100001cff 0x4d 0xfd (by decide) (by decide))

theorem pinned1cff (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1cff wide).off (op1cff wide).raw := by
  change Slice image 0x1cff [0x4D, 0x39, 0xFD]
  exact sectionAt (by decide +kernel)

noncomputable def op1d02 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1d02 [0x75, 0xB0]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001d02)
      (jcc_rel8_effect_step 0x100001d02 5 0xb0) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001d02)
      (jcc_rel8_effect_exact 0x100001d02 5 0xb0) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned1d02 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1d02 wide).off (op1d02 wide).raw := by
  change Slice image 0x1d02 [0x75, 0xB0]
  exact sectionAt (by decide +kernel)

noncomputable def op1d04 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1d04 [0x41, 0xC6, 0x04, 0x24, 0x00]
    (mov_m8_imm8_rex_effect_step_data 0x100001d04 0x41 (by decide) (.sib 12 none 0 .none) (by decide) (by decide) (by decide) 0x0)
    (mov_m8_imm8_rex_effect_exact_data 0x100001d04 0x41 (by decide) (.sib 12 none 0 .none) (by decide) (by decide) (by decide) 0x0)

theorem pinned1d04 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1d04 wide).off (op1d04 wide).raw := by
  change Slice image 0x1d04 [0x41, 0xC6, 0x04, 0x24, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1d09 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1d09 [0x4D, 0x89, 0xE5]
    (mov_r64_r64_effect_step 0x100001d09 0x4d 0xe5 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001d09 0x4d 0xe5 (by decide) (by decide))

theorem pinned1d09 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1d09 wide).off (op1d09 wide).raw := by
  change Slice image 0x1d09 [0x4D, 0x89, 0xE5]
  exact sectionAt (by decide +kernel)

noncomputable def op1d0c (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1d0c [0x49, 0xFF, 0xC4]
    (inc_r64_effect_step 0x100001d0c 0x49 0xc4 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x100001d0c 0x49 0xc4 (by decide) (by decide) (by decide))

theorem pinned1d0c (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1d0c wide).off (op1d0c wide).raw := by
  change Slice image 0x1d0c [0x49, 0xFF, 0xC4]
  exact sectionAt (by decide +kernel)

noncomputable def op1d0f [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1d0f [0x41, 0x0F, 0xB6, 0x45, 0x01]
    (movzx_r32_m8_rex_effect_step_data 0x100001d0f 0x41 (by decide) 0 (.base 13 (.d8 0x1)) (by decide) (by decide) (by decide))
    (movzx_r32_m8_rex_effect_exact_data 0x100001d0f 0x41 (by decide) 0 (.base 13 (.d8 0x1)) (by decide) (by decide) (by decide))

theorem pinned1d0f [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1d0f wide).off (op1d0f wide).raw := by
  change Slice image 0x1d0f [0x41, 0x0F, 0xB6, 0x45, 0x01]
  exact sectionAt (by decide +kernel)

noncomputable def op1d14 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1d14 [0x83, 0xF8, 0x09]
    (cmp_r32_imm8_effect_step 0x100001d14 0xf8 0x9 (by decide) (by decide))
    (cmp_r32_imm8_effect_exact 0x100001d14 0xf8 0x9 (by decide) (by decide))

theorem pinned1d14 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1d14 wide).off (op1d14 wide).raw := by
  change Slice image 0x1d14 [0x83, 0xF8, 0x09]
  exact sectionAt (by decide +kernel)

noncomputable def op1d17 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1d17 [0x74, 0xF0]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001d17)
      (jcc_rel8_effect_step 0x100001d17 4 0xf0) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001d17)
      (jcc_rel8_effect_exact 0x100001d17 4 0xf0) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned1d17 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1d17 wide).off (op1d17 wide).raw := by
  change Slice image 0x1d17 [0x74, 0xF0]
  exact sectionAt (by decide +kernel)

noncomputable def op1d19 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1d19 [0x83, 0xF8, 0x20]
    (cmp_r32_imm8_effect_step 0x100001d19 0xf8 0x20 (by decide) (by decide))
    (cmp_r32_imm8_effect_exact 0x100001d19 0xf8 0x20 (by decide) (by decide))

theorem pinned1d19 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1d19 wide).off (op1d19 wide).raw := by
  change Slice image 0x1d19 [0x83, 0xF8, 0x20]
  exact sectionAt (by decide +kernel)

noncomputable def op1d1c [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1d1c [0x74, 0xEB]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001d1c)
      (jcc_rel8_effect_step 0x100001d1c 4 0xeb) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001d1c)
      (jcc_rel8_effect_exact 0x100001d1c 4 0xeb) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned1d1c [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1d1c wide).off (op1d1c wide).raw := by
  change Slice image 0x1d1c [0x74, 0xEB]
  exact sectionAt (by decide +kernel)

noncomputable def op1d1e (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1d1e [0x4C, 0x89, 0xE7]
    (mov_r64_r64_effect_step 0x100001d1e 0x4c 0xe7 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001d1e 0x4c 0xe7 (by decide) (by decide))

theorem pinned1d1e (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1d1e wide).off (op1d1e wide).raw := by
  change Slice image 0x1d1e [0x4C, 0x89, 0xE7]
  exact sectionAt (by decide +kernel)

noncomputable def op1d21 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1d21 [0xE8, 0xA2, 0xE3, 0xFF, 0xFF]
    (call_rel32_effect_step_data 0x100001d21 0xffffe3a2 (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x100001d21 0xffffe3a2 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned1d21 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1d21 wide).off (op1d21 wide).raw := by
  change Slice image 0x1d21 [0xE8, 0xA2, 0xE3, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op1d26 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1d26 [0x48, 0x85, 0xC0]
    (test_r64_r64_effect_step 0x100001d26 0x48 0xc0 (by decide) (by decide))
    (test_r64_r64_effect_exact 0x100001d26 0x48 0xc0 (by decide) (by decide))

theorem pinned1d26 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1d26 wide).off (op1d26 wide).raw := by
  change Slice image 0x1d26 [0x48, 0x85, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op1d29 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1d29 [0x49, 0x89, 0xDF]
    (mov_r64_r64_effect_step 0x100001d29 0x49 0xdf (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001d29 0x49 0xdf (by decide) (by decide))

theorem pinned1d29 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1d29 wide).off (op1d29 wide).raw := by
  change Slice image 0x1d29 [0x49, 0x89, 0xDF]
  exact sectionAt (by decide +kernel)

noncomputable def op1d2c [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1d2c [0x7E, 0x23]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001d2c)
      (jcc_rel8_effect_step 0x100001d2c 14 0x23) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001d2c)
      (jcc_rel8_effect_exact 0x100001d2c 14 0x23) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned1d2c [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1d2c wide).off (op1d2c wide).raw := by
  change Slice image 0x1d2c [0x7E, 0x23]
  exact sectionAt (by decide +kernel)

noncomputable def op1d2e (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1d2e [0x48, 0x83, 0xC0, 0x02]
    (add_r64_imm8_effect_step 0x100001d2e 0x48 0xc0 0x2 (by decide) (by decide) (by decide))
    (add_r64_imm8_effect_exact 0x100001d2e 0x48 0xc0 0x2 (by decide) (by decide) (by decide))

theorem pinned1d2e (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1d2e wide).off (op1d2e wide).raw := by
  change Slice image 0x1d2e [0x48, 0x83, 0xC0, 0x02]
  exact sectionAt (by decide +kernel)

noncomputable def op1d32 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1d32 [0x41, 0x0F, 0xB6, 0x4C, 0x05, 0xFE]
    (movzx_r32_m8_rex_effect_step_data 0x100001d32 0x41 (by decide) 1 (.sib 13 (some 0) 0 (.d8 0xfe)) (by decide) (by decide) (by decide))
    (movzx_r32_m8_rex_effect_exact_data 0x100001d32 0x41 (by decide) 1 (.sib 13 (some 0) 0 (.d8 0xfe)) (by decide) (by decide) (by decide))

theorem pinned1d32 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1d32 wide).off (op1d32 wide).raw := by
  change Slice image 0x1d32 [0x41, 0x0F, 0xB6, 0x4C, 0x05, 0xFE]
  exact sectionAt (by decide +kernel)

noncomputable def op1d38 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1d38 [0x83, 0xF9, 0x20]
    (cmp_r32_imm8_effect_step 0x100001d38 0xf9 0x20 (by decide) (by decide))
    (cmp_r32_imm8_effect_exact 0x100001d38 0xf9 0x20 (by decide) (by decide))

theorem pinned1d38 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1d38 wide).off (op1d38 wide).raw := by
  change Slice image 0x1d38 [0x83, 0xF9, 0x20]
  exact sectionAt (by decide +kernel)

noncomputable def op1d3b [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1d3b [0x74, 0x05]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001d3b)
      (jcc_rel8_effect_step 0x100001d3b 4 0x5) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001d3b)
      (jcc_rel8_effect_exact 0x100001d3b 4 0x5) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned1d3b [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1d3b wide).off (op1d3b wide).raw := by
  change Slice image 0x1d3b [0x74, 0x05]
  exact sectionAt (by decide +kernel)

noncomputable def op1d3d (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1d3d [0x83, 0xF9, 0x09]
    (cmp_r32_imm8_effect_step 0x100001d3d 0xf9 0x9 (by decide) (by decide))
    (cmp_r32_imm8_effect_exact 0x100001d3d 0xf9 0x9 (by decide) (by decide))

theorem pinned1d3d (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1d3d wide).off (op1d3d wide).raw := by
  change Slice image 0x1d3d [0x83, 0xF9, 0x09]
  exact sectionAt (by decide +kernel)

noncomputable def op1d40 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1d40 [0x75, 0x0F]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001d40)
      (jcc_rel8_effect_step 0x100001d40 5 0xf) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001d40)
      (jcc_rel8_effect_exact 0x100001d40 5 0xf) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned1d40 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1d40 wide).off (op1d40 wide).raw := by
  change Slice image 0x1d40 [0x75, 0x0F]
  exact sectionAt (by decide +kernel)

noncomputable def op1d42 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1d42 [0x41, 0xC6, 0x44, 0x05, 0xFE, 0x00]
    (mov_m8_imm8_rex_effect_step_data 0x100001d42 0x41 (by decide) (.sib 13 (some 0) 0 (.d8 0xfe)) (by decide) (by decide) (by decide) 0x0)
    (mov_m8_imm8_rex_effect_exact_data 0x100001d42 0x41 (by decide) (.sib 13 (some 0) 0 (.d8 0xfe)) (by decide) (by decide) (by decide) 0x0)

theorem pinned1d42 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1d42 wide).off (op1d42 wide).raw := by
  change Slice image 0x1d42 [0x41, 0xC6, 0x44, 0x05, 0xFE, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1d48 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1d48 [0x48, 0xFF, 0xC8]
    (dec_r64_effect_step 0x100001d48 0x48 0xc8 (by decide) (by decide) (by decide))
    (dec_r64_effect_exact 0x100001d48 0x48 0xc8 (by decide) (by decide) (by decide))

theorem pinned1d48 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1d48 wide).off (op1d48 wide).raw := by
  change Slice image 0x1d48 [0x48, 0xFF, 0xC8]
  exact sectionAt (by decide +kernel)

noncomputable def op1d4b (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1d4b [0x48, 0x83, 0xF8, 0x02]
    (cmp_r64_imm8_effect_step 0x100001d4b 0x48 0xf8 0x2 (by decide) (by decide) (by decide))
    (cmp_r64_imm8_effect_exact 0x100001d4b 0x48 0xf8 0x2 (by decide) (by decide) (by decide))

theorem pinned1d4b (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1d4b wide).off (op1d4b wide).raw := by
  change Slice image 0x1d4b [0x48, 0x83, 0xF8, 0x02]
  exact sectionAt (by decide +kernel)

noncomputable def op1d4f [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1d4f [0x77, 0xE1]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001d4f)
      (jcc_rel8_effect_step 0x100001d4f 7 0xe1) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001d4f)
      (jcc_rel8_effect_exact 0x100001d4f 7 0xe1) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned1d4f [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1d4f wide).off (op1d4f wide).raw := by
  change Slice image 0x1d4f [0x77, 0xE1]
  exact sectionAt (by decide +kernel)

noncomputable def op1d51 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1d51 [0x8A, 0x05, 0x39, 0x29, 0x16, 0x00]
    (mov_r8_m8_effect_step_data 0x100001d51 0 (by decide) (.rip 0x162939) (by decide) (by decide) (by decide))
    (mov_r8_m8_effect_exact_data 0x100001d51 0 (by decide) (.rip 0x162939) (by decide) (by decide) (by decide))

theorem pinned1d51 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1d51 wide).off (op1d51 wide).raw := by
  change Slice image 0x1d51 [0x8A, 0x05, 0x39, 0x29, 0x16, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1d57 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1d57 [0x48, 0x8D, 0x0D, 0x0D, 0x5A, 0x02, 0x00]
    (lea_r64_effect_step 0x100001d57 0x48 (by decide) 1 (.rip 0x25a0d) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001d57 0x48 (by decide) 1 (.rip 0x25a0d) (by decide) (by decide) (by decide))

theorem pinned1d57 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1d57 wide).off (op1d57 wide).raw := by
  change Slice image 0x1d57 [0x48, 0x8D, 0x0D, 0x0D, 0x5A, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1d5e (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1d5e [0x84, 0xC0]
    (test_r8_r8_effect_step 0x100001d5e 0xc0 (by decide) (by decide) (by decide))
    (test_r8_r8_effect_exact 0x100001d5e 0xc0 (by decide) (by decide) (by decide))

theorem pinned1d5e (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1d5e wide).off (op1d5e wide).raw := by
  change Slice image 0x1d5e [0x84, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op1d60 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1d60 [0x4C, 0x89, 0xF3]
    (mov_r64_r64_effect_step 0x100001d60 0x4c 0xf3 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001d60 0x4c 0xf3 (by decide) (by decide))

theorem pinned1d60 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1d60 wide).off (op1d60 wide).raw := by
  change Slice image 0x1d60 [0x4C, 0x89, 0xF3]
  exact sectionAt (by decide +kernel)

noncomputable def op1d63 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1d63 [0x74, 0x38]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001d63)
      (jcc_rel8_effect_step 0x100001d63 4 0x38) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001d63)
      (jcc_rel8_effect_exact 0x100001d63 4 0x38) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned1d63 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1d63 wide).off (op1d63 wide).raw := by
  change Slice image 0x1d63 [0x74, 0x38]
  exact sectionAt (by decide +kernel)

noncomputable def op1d65 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1d65 [0x48, 0x8D, 0x15, 0x25, 0x29, 0x16, 0x00]
    (lea_r64_effect_step 0x100001d65 0x48 (by decide) 2 (.rip 0x162925) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001d65 0x48 (by decide) 2 (.rip 0x162925) (by decide) (by decide) (by decide))

theorem pinned1d65 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1d65 wide).off (op1d65 wide).raw := by
  change Slice image 0x1d65 [0x48, 0x8D, 0x15, 0x25, 0x29, 0x16, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1d6c (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1d6c [0x89, 0xC6]
    (mov_r32_r32_effect_step 0x100001d6c 0xc6 (by decide))
    (mov_r32_r32_effect_exact 0x100001d6c 0xc6 (by decide))

theorem pinned1d6c (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1d6c wide).off (op1d6c wide).raw := by
  change Slice image 0x1d6c [0x89, 0xC6]
  exact sectionAt (by decide +kernel)

noncomputable def op1d6e (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1d6e [0x48, 0x8D, 0x0D, 0xF6, 0x59, 0x02, 0x00]
    (lea_r64_effect_step 0x100001d6e 0x48 (by decide) 1 (.rip 0x259f6) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001d6e 0x48 (by decide) 1 (.rip 0x259f6) (by decide) (by decide) (by decide))

theorem pinned1d6e (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1d6e wide).off (op1d6e wide).raw := by
  change Slice image 0x1d6e [0x48, 0x8D, 0x0D, 0xF6, 0x59, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1d75 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1d75 [0x40, 0x0F, 0xBE, 0xF6]
    (movsx_r32_r8_rex_effect_step 0x100001d75 0x40 (by decide) 0xf6 (by decide))
    (movsx_r32_r8_rex_effect_exact 0x100001d75 0x40 (by decide) 0xf6 (by decide))

theorem pinned1d75 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1d75 wide).off (op1d75 wide).raw := by
  change Slice image 0x1d75 [0x40, 0x0F, 0xBE, 0xF6]
  exact sectionAt (by decide +kernel)

noncomputable def op1d79 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1d79 [0x8D, 0x7E, 0xBF]
    (lea_r32_effect_step 0x100001d79 7 (.base 6 (.d8 0xbf)) (by decide) (by decide) (by decide))
    (lea_r32_effect_exact 0x100001d79 7 (.base 6 (.d8 0xbf)) (by decide) (by decide) (by decide))

theorem pinned1d79 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1d79 wide).off (op1d79 wide).raw := by
  change Slice image 0x1d79 [0x8D, 0x7E, 0xBF]
  exact sectionAt (by decide +kernel)

noncomputable def op1d7c (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1d7c [0x44, 0x8D, 0x46, 0x20]
    (lea_r32_rex_effect_step 0x100001d7c 0x44 (by decide) 0 (.base 6 (.d8 0x20)) (by decide) (by decide) (by decide))
    (lea_r32_rex_effect_exact 0x100001d7c 0x44 (by decide) 0 (.base 6 (.d8 0x20)) (by decide) (by decide) (by decide))

theorem pinned1d7c (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1d7c wide).off (op1d7c wide).raw := by
  change Slice image 0x1d7c [0x44, 0x8D, 0x46, 0x20]
  exact sectionAt (by decide +kernel)

noncomputable def op1d80 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1d80 [0x83, 0xFF, 0x1A]
    (cmp_r32_imm8_effect_step 0x100001d80 0xff 0x1a (by decide) (by decide))
    (cmp_r32_imm8_effect_exact 0x100001d80 0xff 0x1a (by decide) (by decide))

theorem pinned1d80 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1d80 wide).off (op1d80 wide).raw := by
  change Slice image 0x1d80 [0x83, 0xFF, 0x1A]
  exact sectionAt (by decide +kernel)

noncomputable def op1d83 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1d83 [0x44, 0x0F, 0x43, 0xC6]
    (StepEffect.atFlags fun c => (cmov_r32_r32_rex_effect_step 0x100001d83 3 0x44 (by decide) 0xc6 (by decide) c))
    (StepExact.atFlags fun c => (cmov_r32_r32_rex_effect_exact 0x100001d83 3 0x44 (by decide) 0xc6 (by decide) c))

theorem pinned1d83 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1d83 wide).off (op1d83 wide).raw := by
  change Slice image 0x1d83 [0x44, 0x0F, 0x43, 0xC6]
  exact sectionAt (by decide +kernel)

noncomputable def op1d87 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1d87 [0x0F, 0xBE, 0x31]
    (movsx_r32_m8_effect_step_data 0x100001d87 6 (.base 1 .none) (by decide) (by decide) (by decide))
    (movsx_r32_m8_effect_exact_data 0x100001d87 6 (.base 1 .none) (by decide) (by decide) (by decide))

theorem pinned1d87 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1d87 wide).off (op1d87 wide).raw := by
  change Slice image 0x1d87 [0x0F, 0xBE, 0x31]
  exact sectionAt (by decide +kernel)

noncomputable def op1d8a (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1d8a [0x41, 0x39, 0xF0]
    (cmp_r32_r32_rex_effect_step 0x100001d8a 0x41 0xf0 (by decide) (by decide))
    (cmp_r32_r32_rex_effect_exact 0x100001d8a 0x41 0xf0 (by decide) (by decide))

theorem pinned1d8a (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1d8a wide).off (op1d8a wide).raw := by
  change Slice image 0x1d8a [0x41, 0x39, 0xF0]
  exact sectionAt (by decide +kernel)

noncomputable def op1d8d [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1d8d [0x75, 0x17]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001d8d)
      (jcc_rel8_effect_step 0x100001d8d 5 0x17) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001d8d)
      (jcc_rel8_effect_exact 0x100001d8d 5 0x17) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned1d8d [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1d8d wide).off (op1d8d wide).raw := by
  change Slice image 0x1d8d [0x75, 0x17]
  exact sectionAt (by decide +kernel)

noncomputable def op1d8f (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1d8f [0x48, 0xFF, 0xC1]
    (inc_r64_effect_step 0x100001d8f 0x48 0xc1 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x100001d8f 0x48 0xc1 (by decide) (by decide) (by decide))

theorem pinned1d8f (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1d8f wide).off (op1d8f wide).raw := by
  change Slice image 0x1d8f [0x48, 0xFF, 0xC1]
  exact sectionAt (by decide +kernel)

noncomputable def op1d92 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1d92 [0x40, 0x8A, 0x32]
    (mov_r8_m8_rex_effect_step_data 0x100001d92 0x40 (by decide) 6 (.base 2 .none) (by decide) (by decide) (by decide))
    (mov_r8_m8_rex_effect_exact_data 0x100001d92 0x40 (by decide) 6 (.base 2 .none) (by decide) (by decide) (by decide))

theorem pinned1d92 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1d92 wide).off (op1d92 wide).raw := by
  change Slice image 0x1d92 [0x40, 0x8A, 0x32]
  exact sectionAt (by decide +kernel)

noncomputable def op1d95 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1d95 [0x48, 0xFF, 0xC2]
    (inc_r64_effect_step 0x100001d95 0x48 0xc2 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x100001d95 0x48 0xc2 (by decide) (by decide) (by decide))

theorem pinned1d95 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1d95 wide).off (op1d95 wide).raw := by
  change Slice image 0x1d95 [0x48, 0xFF, 0xC2]
  exact sectionAt (by decide +kernel)

noncomputable def op1d98 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1d98 [0x40, 0x84, 0xF6]
    (test_r8_r8_rex_effect_step 0x100001d98 0x40 0xf6 (by decide) (by decide))
    (test_r8_r8_rex_effect_exact 0x100001d98 0x40 0xf6 (by decide) (by decide))

theorem pinned1d98 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1d98 wide).off (op1d98 wide).raw := by
  change Slice image 0x1d98 [0x40, 0x84, 0xF6]
  exact sectionAt (by decide +kernel)

noncomputable def op1d9b [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1d9b [0x75, 0xD8]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001d9b)
      (jcc_rel8_effect_step 0x100001d9b 5 0xd8) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001d9b)
      (jcc_rel8_effect_exact 0x100001d9b 5 0xd8) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned1d9b [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1d9b wide).off (op1d9b wide).raw := by
  change Slice image 0x1d9b [0x75, 0xD8]
  exact sectionAt (by decide +kernel)

noncomputable def op1d9d [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1d9d [0x80, 0x39, 0x00]
    (cmp_m8_imm8_effect_step_data 0x100001d9d (.base 1 .none) (by decide) (by decide) (by decide) 0x0)
    (cmp_m8_imm8_effect_exact_data 0x100001d9d (.base 1 .none) (by decide) (by decide) (by decide) 0x0)

theorem pinned1d9d [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1d9d wide).off (op1d9d wide).raw := by
  change Slice image 0x1d9d [0x80, 0x39, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1da0 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1da0 [0x0F, 0x84, 0x2D, 0x01, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001da0)
      (jcc_rel32_effect_step 0x100001da0 4 0x12d) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001da0)
      (jcc_rel32_effect_exact 0x100001da0 4 0x12d) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned1da0 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1da0 wide).off (op1da0 wide).raw := by
  change Slice image 0x1da0 [0x0F, 0x84, 0x2D, 0x01, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1da6 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1da6 [0x48, 0x8D, 0x0D, 0xD6, 0x56, 0x02, 0x00]
    (lea_r64_effect_step 0x100001da6 0x48 (by decide) 1 (.rip 0x256d6) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001da6 0x48 (by decide) 1 (.rip 0x256d6) (by decide) (by decide) (by decide))

theorem pinned1da6 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1da6 wide).off (op1da6 wide).raw := by
  change Slice image 0x1da6 [0x48, 0x8D, 0x0D, 0xD6, 0x56, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1dad (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1dad [0x84, 0xC0]
    (test_r8_r8_effect_step 0x100001dad 0xc0 (by decide) (by decide) (by decide))
    (test_r8_r8_effect_exact 0x100001dad 0xc0 (by decide) (by decide) (by decide))

theorem pinned1dad (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1dad wide).off (op1dad wide).raw := by
  change Slice image 0x1dad [0x84, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op1daf [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1daf [0x74, 0x38]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001daf)
      (jcc_rel8_effect_step 0x100001daf 4 0x38) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001daf)
      (jcc_rel8_effect_exact 0x100001daf 4 0x38) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned1daf [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1daf wide).off (op1daf wide).raw := by
  change Slice image 0x1daf [0x74, 0x38]
  exact sectionAt (by decide +kernel)

noncomputable def op1db1 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1db1 [0x48, 0x8D, 0x15, 0xD9, 0x28, 0x16, 0x00]
    (lea_r64_effect_step 0x100001db1 0x48 (by decide) 2 (.rip 0x1628d9) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001db1 0x48 (by decide) 2 (.rip 0x1628d9) (by decide) (by decide) (by decide))

theorem pinned1db1 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1db1 wide).off (op1db1 wide).raw := by
  change Slice image 0x1db1 [0x48, 0x8D, 0x15, 0xD9, 0x28, 0x16, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1db8 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1db8 [0x89, 0xC6]
    (mov_r32_r32_effect_step 0x100001db8 0xc6 (by decide))
    (mov_r32_r32_effect_exact 0x100001db8 0xc6 (by decide))

theorem pinned1db8 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1db8 wide).off (op1db8 wide).raw := by
  change Slice image 0x1db8 [0x89, 0xC6]
  exact sectionAt (by decide +kernel)

noncomputable def op1dba (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1dba [0x48, 0x8D, 0x0D, 0xC2, 0x56, 0x02, 0x00]
    (lea_r64_effect_step 0x100001dba 0x48 (by decide) 1 (.rip 0x256c2) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001dba 0x48 (by decide) 1 (.rip 0x256c2) (by decide) (by decide) (by decide))

theorem pinned1dba (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1dba wide).off (op1dba wide).raw := by
  change Slice image 0x1dba [0x48, 0x8D, 0x0D, 0xC2, 0x56, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1dc1 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1dc1 [0x40, 0x0F, 0xBE, 0xF6]
    (movsx_r32_r8_rex_effect_step 0x100001dc1 0x40 (by decide) 0xf6 (by decide))
    (movsx_r32_r8_rex_effect_exact 0x100001dc1 0x40 (by decide) 0xf6 (by decide))

theorem pinned1dc1 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1dc1 wide).off (op1dc1 wide).raw := by
  change Slice image 0x1dc1 [0x40, 0x0F, 0xBE, 0xF6]
  exact sectionAt (by decide +kernel)

noncomputable def op1dc5 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1dc5 [0x8D, 0x7E, 0xBF]
    (lea_r32_effect_step 0x100001dc5 7 (.base 6 (.d8 0xbf)) (by decide) (by decide) (by decide))
    (lea_r32_effect_exact 0x100001dc5 7 (.base 6 (.d8 0xbf)) (by decide) (by decide) (by decide))

theorem pinned1dc5 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1dc5 wide).off (op1dc5 wide).raw := by
  change Slice image 0x1dc5 [0x8D, 0x7E, 0xBF]
  exact sectionAt (by decide +kernel)

noncomputable def op1dc8 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1dc8 [0x44, 0x8D, 0x46, 0x20]
    (lea_r32_rex_effect_step 0x100001dc8 0x44 (by decide) 0 (.base 6 (.d8 0x20)) (by decide) (by decide) (by decide))
    (lea_r32_rex_effect_exact 0x100001dc8 0x44 (by decide) 0 (.base 6 (.d8 0x20)) (by decide) (by decide) (by decide))

theorem pinned1dc8 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1dc8 wide).off (op1dc8 wide).raw := by
  change Slice image 0x1dc8 [0x44, 0x8D, 0x46, 0x20]
  exact sectionAt (by decide +kernel)

noncomputable def op1dcc (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1dcc [0x83, 0xFF, 0x1A]
    (cmp_r32_imm8_effect_step 0x100001dcc 0xff 0x1a (by decide) (by decide))
    (cmp_r32_imm8_effect_exact 0x100001dcc 0xff 0x1a (by decide) (by decide))

theorem pinned1dcc (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1dcc wide).off (op1dcc wide).raw := by
  change Slice image 0x1dcc [0x83, 0xFF, 0x1A]
  exact sectionAt (by decide +kernel)

noncomputable def op1dcf (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1dcf [0x44, 0x0F, 0x43, 0xC6]
    (StepEffect.atFlags fun c => (cmov_r32_r32_rex_effect_step 0x100001dcf 3 0x44 (by decide) 0xc6 (by decide) c))
    (StepExact.atFlags fun c => (cmov_r32_r32_rex_effect_exact 0x100001dcf 3 0x44 (by decide) 0xc6 (by decide) c))

theorem pinned1dcf (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1dcf wide).off (op1dcf wide).raw := by
  change Slice image 0x1dcf [0x44, 0x0F, 0x43, 0xC6]
  exact sectionAt (by decide +kernel)

noncomputable def op1dd3 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1dd3 [0x0F, 0xBE, 0x31]
    (movsx_r32_m8_effect_step_data 0x100001dd3 6 (.base 1 .none) (by decide) (by decide) (by decide))
    (movsx_r32_m8_effect_exact_data 0x100001dd3 6 (.base 1 .none) (by decide) (by decide) (by decide))

theorem pinned1dd3 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1dd3 wide).off (op1dd3 wide).raw := by
  change Slice image 0x1dd3 [0x0F, 0xBE, 0x31]
  exact sectionAt (by decide +kernel)

noncomputable def op1dd6 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1dd6 [0x41, 0x39, 0xF0]
    (cmp_r32_r32_rex_effect_step 0x100001dd6 0x41 0xf0 (by decide) (by decide))
    (cmp_r32_r32_rex_effect_exact 0x100001dd6 0x41 0xf0 (by decide) (by decide))

theorem pinned1dd6 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1dd6 wide).off (op1dd6 wide).raw := by
  change Slice image 0x1dd6 [0x41, 0x39, 0xF0]
  exact sectionAt (by decide +kernel)

noncomputable def op1dd9 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1dd9 [0x75, 0x17]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001dd9)
      (jcc_rel8_effect_step 0x100001dd9 5 0x17) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001dd9)
      (jcc_rel8_effect_exact 0x100001dd9 5 0x17) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned1dd9 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1dd9 wide).off (op1dd9 wide).raw := by
  change Slice image 0x1dd9 [0x75, 0x17]
  exact sectionAt (by decide +kernel)

noncomputable def op1ddb (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1ddb [0x48, 0xFF, 0xC1]
    (inc_r64_effect_step 0x100001ddb 0x48 0xc1 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x100001ddb 0x48 0xc1 (by decide) (by decide) (by decide))

theorem pinned1ddb (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1ddb wide).off (op1ddb wide).raw := by
  change Slice image 0x1ddb [0x48, 0xFF, 0xC1]
  exact sectionAt (by decide +kernel)

noncomputable def op1dde [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1dde [0x40, 0x8A, 0x32]
    (mov_r8_m8_rex_effect_step_data 0x100001dde 0x40 (by decide) 6 (.base 2 .none) (by decide) (by decide) (by decide))
    (mov_r8_m8_rex_effect_exact_data 0x100001dde 0x40 (by decide) 6 (.base 2 .none) (by decide) (by decide) (by decide))

theorem pinned1dde [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1dde wide).off (op1dde wide).raw := by
  change Slice image 0x1dde [0x40, 0x8A, 0x32]
  exact sectionAt (by decide +kernel)

noncomputable def op1de1 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1de1 [0x48, 0xFF, 0xC2]
    (inc_r64_effect_step 0x100001de1 0x48 0xc2 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x100001de1 0x48 0xc2 (by decide) (by decide) (by decide))

theorem pinned1de1 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1de1 wide).off (op1de1 wide).raw := by
  change Slice image 0x1de1 [0x48, 0xFF, 0xC2]
  exact sectionAt (by decide +kernel)

noncomputable def op1de4 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1de4 [0x40, 0x84, 0xF6]
    (test_r8_r8_rex_effect_step 0x100001de4 0x40 0xf6 (by decide) (by decide))
    (test_r8_r8_rex_effect_exact 0x100001de4 0x40 0xf6 (by decide) (by decide))

theorem pinned1de4 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1de4 wide).off (op1de4 wide).raw := by
  change Slice image 0x1de4 [0x40, 0x84, 0xF6]
  exact sectionAt (by decide +kernel)

noncomputable def op1de7 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1de7 [0x75, 0xD8]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001de7)
      (jcc_rel8_effect_step 0x100001de7 5 0xd8) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001de7)
      (jcc_rel8_effect_exact 0x100001de7 5 0xd8) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned1de7 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1de7 wide).off (op1de7 wide).raw := by
  change Slice image 0x1de7 [0x75, 0xD8]
  exact sectionAt (by decide +kernel)

noncomputable def op1de9 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1de9 [0x80, 0x39, 0x00]
    (cmp_m8_imm8_effect_step_data 0x100001de9 (.base 1 .none) (by decide) (by decide) (by decide) 0x0)
    (cmp_m8_imm8_effect_exact_data 0x100001de9 (.base 1 .none) (by decide) (by decide) (by decide) 0x0)

theorem pinned1de9 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1de9 wide).off (op1de9 wide).raw := by
  change Slice image 0x1de9 [0x80, 0x39, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1dec [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1dec [0x0F, 0x84, 0x7D, 0x01, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001dec)
      (jcc_rel32_effect_step 0x100001dec 4 0x17d) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001dec)
      (jcc_rel32_effect_exact 0x100001dec 4 0x17d) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned1dec [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1dec wide).off (op1dec wide).raw := by
  change Slice image 0x1dec [0x0F, 0x84, 0x7D, 0x01, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1df2 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1df2 [0x48, 0x8D, 0x0D, 0x59, 0x57, 0x02, 0x00]
    (lea_r64_effect_step 0x100001df2 0x48 (by decide) 1 (.rip 0x25759) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001df2 0x48 (by decide) 1 (.rip 0x25759) (by decide) (by decide) (by decide))

theorem pinned1df2 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1df2 wide).off (op1df2 wide).raw := by
  change Slice image 0x1df2 [0x48, 0x8D, 0x0D, 0x59, 0x57, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1df9 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1df9 [0x84, 0xC0]
    (test_r8_r8_effect_step 0x100001df9 0xc0 (by decide) (by decide) (by decide))
    (test_r8_r8_effect_exact 0x100001df9 0xc0 (by decide) (by decide) (by decide))

theorem pinned1df9 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1df9 wide).off (op1df9 wide).raw := by
  change Slice image 0x1df9 [0x84, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op1dfb [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1dfb [0x74, 0x38]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001dfb)
      (jcc_rel8_effect_step 0x100001dfb 4 0x38) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001dfb)
      (jcc_rel8_effect_exact 0x100001dfb 4 0x38) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned1dfb [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1dfb wide).off (op1dfb wide).raw := by
  change Slice image 0x1dfb [0x74, 0x38]
  exact sectionAt (by decide +kernel)

noncomputable def op1dfd (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1dfd [0x48, 0x8D, 0x15, 0x8D, 0x28, 0x16, 0x00]
    (lea_r64_effect_step 0x100001dfd 0x48 (by decide) 2 (.rip 0x16288d) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001dfd 0x48 (by decide) 2 (.rip 0x16288d) (by decide) (by decide) (by decide))

theorem pinned1dfd (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1dfd wide).off (op1dfd wide).raw := by
  change Slice image 0x1dfd [0x48, 0x8D, 0x15, 0x8D, 0x28, 0x16, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1e04 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1e04 [0x89, 0xC6]
    (mov_r32_r32_effect_step 0x100001e04 0xc6 (by decide))
    (mov_r32_r32_effect_exact 0x100001e04 0xc6 (by decide))

theorem pinned1e04 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1e04 wide).off (op1e04 wide).raw := by
  change Slice image 0x1e04 [0x89, 0xC6]
  exact sectionAt (by decide +kernel)

noncomputable def op1e06 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1e06 [0x48, 0x8D, 0x0D, 0x45, 0x57, 0x02, 0x00]
    (lea_r64_effect_step 0x100001e06 0x48 (by decide) 1 (.rip 0x25745) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001e06 0x48 (by decide) 1 (.rip 0x25745) (by decide) (by decide) (by decide))

theorem pinned1e06 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1e06 wide).off (op1e06 wide).raw := by
  change Slice image 0x1e06 [0x48, 0x8D, 0x0D, 0x45, 0x57, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1e0d (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1e0d [0x40, 0x0F, 0xBE, 0xF6]
    (movsx_r32_r8_rex_effect_step 0x100001e0d 0x40 (by decide) 0xf6 (by decide))
    (movsx_r32_r8_rex_effect_exact 0x100001e0d 0x40 (by decide) 0xf6 (by decide))

theorem pinned1e0d (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1e0d wide).off (op1e0d wide).raw := by
  change Slice image 0x1e0d [0x40, 0x0F, 0xBE, 0xF6]
  exact sectionAt (by decide +kernel)

noncomputable def op1e11 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1e11 [0x8D, 0x7E, 0xBF]
    (lea_r32_effect_step 0x100001e11 7 (.base 6 (.d8 0xbf)) (by decide) (by decide) (by decide))
    (lea_r32_effect_exact 0x100001e11 7 (.base 6 (.d8 0xbf)) (by decide) (by decide) (by decide))

theorem pinned1e11 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1e11 wide).off (op1e11 wide).raw := by
  change Slice image 0x1e11 [0x8D, 0x7E, 0xBF]
  exact sectionAt (by decide +kernel)

noncomputable def op1e14 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1e14 [0x44, 0x8D, 0x46, 0x20]
    (lea_r32_rex_effect_step 0x100001e14 0x44 (by decide) 0 (.base 6 (.d8 0x20)) (by decide) (by decide) (by decide))
    (lea_r32_rex_effect_exact 0x100001e14 0x44 (by decide) 0 (.base 6 (.d8 0x20)) (by decide) (by decide) (by decide))

theorem pinned1e14 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1e14 wide).off (op1e14 wide).raw := by
  change Slice image 0x1e14 [0x44, 0x8D, 0x46, 0x20]
  exact sectionAt (by decide +kernel)

noncomputable def op1e18 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1e18 [0x83, 0xFF, 0x1A]
    (cmp_r32_imm8_effect_step 0x100001e18 0xff 0x1a (by decide) (by decide))
    (cmp_r32_imm8_effect_exact 0x100001e18 0xff 0x1a (by decide) (by decide))

theorem pinned1e18 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1e18 wide).off (op1e18 wide).raw := by
  change Slice image 0x1e18 [0x83, 0xFF, 0x1A]
  exact sectionAt (by decide +kernel)

noncomputable def op1e1b (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1e1b [0x44, 0x0F, 0x43, 0xC6]
    (StepEffect.atFlags fun c => (cmov_r32_r32_rex_effect_step 0x100001e1b 3 0x44 (by decide) 0xc6 (by decide) c))
    (StepExact.atFlags fun c => (cmov_r32_r32_rex_effect_exact 0x100001e1b 3 0x44 (by decide) 0xc6 (by decide) c))

theorem pinned1e1b (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1e1b wide).off (op1e1b wide).raw := by
  change Slice image 0x1e1b [0x44, 0x0F, 0x43, 0xC6]
  exact sectionAt (by decide +kernel)

noncomputable def op1e1f [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1e1f [0x0F, 0xBE, 0x31]
    (movsx_r32_m8_effect_step_data 0x100001e1f 6 (.base 1 .none) (by decide) (by decide) (by decide))
    (movsx_r32_m8_effect_exact_data 0x100001e1f 6 (.base 1 .none) (by decide) (by decide) (by decide))

theorem pinned1e1f [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1e1f wide).off (op1e1f wide).raw := by
  change Slice image 0x1e1f [0x0F, 0xBE, 0x31]
  exact sectionAt (by decide +kernel)

noncomputable def op1e22 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1e22 [0x41, 0x39, 0xF0]
    (cmp_r32_r32_rex_effect_step 0x100001e22 0x41 0xf0 (by decide) (by decide))
    (cmp_r32_r32_rex_effect_exact 0x100001e22 0x41 0xf0 (by decide) (by decide))

theorem pinned1e22 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1e22 wide).off (op1e22 wide).raw := by
  change Slice image 0x1e22 [0x41, 0x39, 0xF0]
  exact sectionAt (by decide +kernel)

noncomputable def op1e25 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1e25 [0x75, 0x17]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001e25)
      (jcc_rel8_effect_step 0x100001e25 5 0x17) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001e25)
      (jcc_rel8_effect_exact 0x100001e25 5 0x17) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned1e25 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1e25 wide).off (op1e25 wide).raw := by
  change Slice image 0x1e25 [0x75, 0x17]
  exact sectionAt (by decide +kernel)

noncomputable def op1e27 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1e27 [0x48, 0xFF, 0xC1]
    (inc_r64_effect_step 0x100001e27 0x48 0xc1 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x100001e27 0x48 0xc1 (by decide) (by decide) (by decide))

theorem pinned1e27 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1e27 wide).off (op1e27 wide).raw := by
  change Slice image 0x1e27 [0x48, 0xFF, 0xC1]
  exact sectionAt (by decide +kernel)

noncomputable def op1e2a [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1e2a [0x40, 0x8A, 0x32]
    (mov_r8_m8_rex_effect_step_data 0x100001e2a 0x40 (by decide) 6 (.base 2 .none) (by decide) (by decide) (by decide))
    (mov_r8_m8_rex_effect_exact_data 0x100001e2a 0x40 (by decide) 6 (.base 2 .none) (by decide) (by decide) (by decide))

theorem pinned1e2a [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1e2a wide).off (op1e2a wide).raw := by
  change Slice image 0x1e2a [0x40, 0x8A, 0x32]
  exact sectionAt (by decide +kernel)

noncomputable def op1e2d (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1e2d [0x48, 0xFF, 0xC2]
    (inc_r64_effect_step 0x100001e2d 0x48 0xc2 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x100001e2d 0x48 0xc2 (by decide) (by decide) (by decide))

theorem pinned1e2d (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1e2d wide).off (op1e2d wide).raw := by
  change Slice image 0x1e2d [0x48, 0xFF, 0xC2]
  exact sectionAt (by decide +kernel)

noncomputable def op1e30 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1e30 [0x40, 0x84, 0xF6]
    (test_r8_r8_rex_effect_step 0x100001e30 0x40 0xf6 (by decide) (by decide))
    (test_r8_r8_rex_effect_exact 0x100001e30 0x40 0xf6 (by decide) (by decide))

theorem pinned1e30 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1e30 wide).off (op1e30 wide).raw := by
  change Slice image 0x1e30 [0x40, 0x84, 0xF6]
  exact sectionAt (by decide +kernel)

noncomputable def op1e33 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1e33 [0x75, 0xD8]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001e33)
      (jcc_rel8_effect_step 0x100001e33 5 0xd8) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001e33)
      (jcc_rel8_effect_exact 0x100001e33 5 0xd8) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned1e33 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1e33 wide).off (op1e33 wide).raw := by
  change Slice image 0x1e33 [0x75, 0xD8]
  exact sectionAt (by decide +kernel)

noncomputable def op1e35 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1e35 [0x80, 0x39, 0x00]
    (cmp_m8_imm8_effect_step_data 0x100001e35 (.base 1 .none) (by decide) (by decide) (by decide) 0x0)
    (cmp_m8_imm8_effect_exact_data 0x100001e35 (.base 1 .none) (by decide) (by decide) (by decide) 0x0)

theorem pinned1e35 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1e35 wide).off (op1e35 wide).raw := by
  change Slice image 0x1e35 [0x80, 0x39, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1e38 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1e38 [0x0F, 0x84, 0x7E, 0x01, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001e38)
      (jcc_rel32_effect_step 0x100001e38 4 0x17e) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001e38)
      (jcc_rel32_effect_exact 0x100001e38 4 0x17e) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned1e38 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1e38 wide).off (op1e38 wide).raw := by
  change Slice image 0x1e38 [0x0F, 0x84, 0x7E, 0x01, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1e3e (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1e3e [0x48, 0x8D, 0x0D, 0xAE, 0x53, 0x02, 0x00]
    (lea_r64_effect_step 0x100001e3e 0x48 (by decide) 1 (.rip 0x253ae) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001e3e 0x48 (by decide) 1 (.rip 0x253ae) (by decide) (by decide) (by decide))

theorem pinned1e3e (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1e3e wide).off (op1e3e wide).raw := by
  change Slice image 0x1e3e [0x48, 0x8D, 0x0D, 0xAE, 0x53, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1e45 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1e45 [0x84, 0xC0]
    (test_r8_r8_effect_step 0x100001e45 0xc0 (by decide) (by decide) (by decide))
    (test_r8_r8_effect_exact 0x100001e45 0xc0 (by decide) (by decide) (by decide))

theorem pinned1e45 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1e45 wide).off (op1e45 wide).raw := by
  change Slice image 0x1e45 [0x84, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op1e47 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1e47 [0x74, 0x30]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001e47)
      (jcc_rel8_effect_step 0x100001e47 4 0x30) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001e47)
      (jcc_rel8_effect_exact 0x100001e47 4 0x30) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned1e47 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1e47 wide).off (op1e47 wide).raw := by
  change Slice image 0x1e47 [0x74, 0x30]
  exact sectionAt (by decide +kernel)

noncomputable def op1e49 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1e49 [0x48, 0x8D, 0x15, 0x41, 0x28, 0x16, 0x00]
    (lea_r64_effect_step 0x100001e49 0x48 (by decide) 2 (.rip 0x162841) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001e49 0x48 (by decide) 2 (.rip 0x162841) (by decide) (by decide) (by decide))

theorem pinned1e49 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1e49 wide).off (op1e49 wide).raw := by
  change Slice image 0x1e49 [0x48, 0x8D, 0x15, 0x41, 0x28, 0x16, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1e50 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1e50 [0x48, 0x8D, 0x0D, 0x9C, 0x53, 0x02, 0x00]
    (lea_r64_effect_step 0x100001e50 0x48 (by decide) 1 (.rip 0x2539c) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001e50 0x48 (by decide) 1 (.rip 0x2539c) (by decide) (by decide) (by decide))

theorem pinned1e50 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1e50 wide).off (op1e50 wide).raw := by
  change Slice image 0x1e50 [0x48, 0x8D, 0x0D, 0x9C, 0x53, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1e57 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1e57 [0x0F, 0xBE, 0xC0]
    (movsx_r32_r8_effect_step 0x100001e57 0xc0 (by decide) (by decide))
    (movsx_r32_r8_effect_exact 0x100001e57 0xc0 (by decide) (by decide))

theorem pinned1e57 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1e57 wide).off (op1e57 wide).raw := by
  change Slice image 0x1e57 [0x0F, 0xBE, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op1e5a (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1e5a [0x8D, 0x70, 0xBF]
    (lea_r32_effect_step 0x100001e5a 6 (.base 0 (.d8 0xbf)) (by decide) (by decide) (by decide))
    (lea_r32_effect_exact 0x100001e5a 6 (.base 0 (.d8 0xbf)) (by decide) (by decide) (by decide))

theorem pinned1e5a (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1e5a wide).off (op1e5a wide).raw := by
  change Slice image 0x1e5a [0x8D, 0x70, 0xBF]
  exact sectionAt (by decide +kernel)

noncomputable def op1e5d (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1e5d [0x8D, 0x78, 0x20]
    (lea_r32_effect_step 0x100001e5d 7 (.base 0 (.d8 0x20)) (by decide) (by decide) (by decide))
    (lea_r32_effect_exact 0x100001e5d 7 (.base 0 (.d8 0x20)) (by decide) (by decide) (by decide))

theorem pinned1e5d (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1e5d wide).off (op1e5d wide).raw := by
  change Slice image 0x1e5d [0x8D, 0x78, 0x20]
  exact sectionAt (by decide +kernel)

noncomputable def op1e60 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1e60 [0x83, 0xFE, 0x1A]
    (cmp_r32_imm8_effect_step 0x100001e60 0xfe 0x1a (by decide) (by decide))
    (cmp_r32_imm8_effect_exact 0x100001e60 0xfe 0x1a (by decide) (by decide))

theorem pinned1e60 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1e60 wide).off (op1e60 wide).raw := by
  change Slice image 0x1e60 [0x83, 0xFE, 0x1A]
  exact sectionAt (by decide +kernel)

noncomputable def op1e63 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1e63 [0x0F, 0x43, 0xF8]
    (StepEffect.atFlags fun c => (cmov_r32_r32_effect_step 0x100001e63 3 0xf8 (by decide) c))
    (StepExact.atFlags fun c => (cmov_r32_r32_effect_exact 0x100001e63 3 0xf8 (by decide) c))

theorem pinned1e63 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1e63 wide).off (op1e63 wide).raw := by
  change Slice image 0x1e63 [0x0F, 0x43, 0xF8]
  exact sectionAt (by decide +kernel)

noncomputable def op1e66 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1e66 [0x0F, 0xBE, 0x01]
    (movsx_r32_m8_effect_step_data 0x100001e66 0 (.base 1 .none) (by decide) (by decide) (by decide))
    (movsx_r32_m8_effect_exact_data 0x100001e66 0 (.base 1 .none) (by decide) (by decide) (by decide))

theorem pinned1e66 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1e66 wide).off (op1e66 wide).raw := by
  change Slice image 0x1e66 [0x0F, 0xBE, 0x01]
  exact sectionAt (by decide +kernel)

noncomputable def op1e69 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1e69 [0x39, 0xC7]
    (cmp_r32_r32_effect_step 0x100001e69 0xc7 (by decide))
    (cmp_r32_r32_effect_exact 0x100001e69 0xc7 (by decide))

theorem pinned1e69 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1e69 wide).off (op1e69 wide).raw := by
  change Slice image 0x1e69 [0x39, 0xC7]
  exact sectionAt (by decide +kernel)

noncomputable def op1e6b [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1e6b [0x75, 0x15]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001e6b)
      (jcc_rel8_effect_step 0x100001e6b 5 0x15) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001e6b)
      (jcc_rel8_effect_exact 0x100001e6b 5 0x15) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned1e6b [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1e6b wide).off (op1e6b wide).raw := by
  change Slice image 0x1e6b [0x75, 0x15]
  exact sectionAt (by decide +kernel)

noncomputable def op1e6d (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1e6d [0x48, 0xFF, 0xC1]
    (inc_r64_effect_step 0x100001e6d 0x48 0xc1 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x100001e6d 0x48 0xc1 (by decide) (by decide) (by decide))

theorem pinned1e6d (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1e6d wide).off (op1e6d wide).raw := by
  change Slice image 0x1e6d [0x48, 0xFF, 0xC1]
  exact sectionAt (by decide +kernel)

noncomputable def op1e70 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1e70 [0x8A, 0x02]
    (mov_r8_m8_effect_step_data 0x100001e70 0 (by decide) (.base 2 .none) (by decide) (by decide) (by decide))
    (mov_r8_m8_effect_exact_data 0x100001e70 0 (by decide) (.base 2 .none) (by decide) (by decide) (by decide))

theorem pinned1e70 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1e70 wide).off (op1e70 wide).raw := by
  change Slice image 0x1e70 [0x8A, 0x02]
  exact sectionAt (by decide +kernel)

noncomputable def op1e72 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1e72 [0x48, 0xFF, 0xC2]
    (inc_r64_effect_step 0x100001e72 0x48 0xc2 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x100001e72 0x48 0xc2 (by decide) (by decide) (by decide))

theorem pinned1e72 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1e72 wide).off (op1e72 wide).raw := by
  change Slice image 0x1e72 [0x48, 0xFF, 0xC2]
  exact sectionAt (by decide +kernel)

noncomputable def op1e75 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1e75 [0x84, 0xC0]
    (test_r8_r8_effect_step 0x100001e75 0xc0 (by decide) (by decide) (by decide))
    (test_r8_r8_effect_exact 0x100001e75 0xc0 (by decide) (by decide) (by decide))

theorem pinned1e75 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1e75 wide).off (op1e75 wide).raw := by
  change Slice image 0x1e75 [0x84, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op1e77 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1e77 [0x75, 0xDE]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001e77)
      (jcc_rel8_effect_step 0x100001e77 5 0xde) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001e77)
      (jcc_rel8_effect_exact 0x100001e77 5 0xde) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned1e77 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1e77 wide).off (op1e77 wide).raw := by
  change Slice image 0x1e77 [0x75, 0xDE]
  exact sectionAt (by decide +kernel)

noncomputable def op1e79 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1e79 [0x80, 0x39, 0x00]
    (cmp_m8_imm8_effect_step_data 0x100001e79 (.base 1 .none) (by decide) (by decide) (by decide) 0x0)
    (cmp_m8_imm8_effect_exact_data 0x100001e79 (.base 1 .none) (by decide) (by decide) (by decide) 0x0)

theorem pinned1e79 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1e79 wide).off (op1e79 wide).raw := by
  change Slice image 0x1e79 [0x80, 0x39, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1e7c [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1e7c [0x0F, 0x84, 0xB6, 0x01, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001e7c)
      (jcc_rel32_effect_step 0x100001e7c 4 0x1b6) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001e7c)
      (jcc_rel32_effect_exact 0x100001e7c 4 0x1b6) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned1e7c [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1e7c wide).off (op1e7c wide).raw := by
  change Slice image 0x1e7c [0x0F, 0x84, 0xB6, 0x01, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1e82 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1e82 [0x4C, 0x8D, 0x35, 0x07, 0x28, 0x16, 0x00]
    (lea_r64_effect_step 0x100001e82 0x4c (by decide) 6 (.rip 0x162807) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001e82 0x4c (by decide) 6 (.rip 0x162807) (by decide) (by decide) (by decide))

theorem pinned1e82 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1e82 wide).off (op1e82 wide).raw := by
  change Slice image 0x1e82 [0x4C, 0x8D, 0x35, 0x07, 0x28, 0x16, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1e89 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1e89 [0x4C, 0x89, 0xF7]
    (mov_r64_r64_effect_step 0x100001e89 0x4c 0xf7 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001e89 0x4c 0xf7 (by decide) (by decide))

theorem pinned1e89 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1e89 wide).off (op1e89 wide).raw := by
  change Slice image 0x1e89 [0x4C, 0x89, 0xF7]
  exact sectionAt (by decide +kernel)

noncomputable def op1e8c (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1e8c [0x48, 0x8D, 0x35, 0x71, 0x53, 0x02, 0x00]
    (lea_r64_effect_step 0x100001e8c 0x48 (by decide) 6 (.rip 0x25371) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001e8c 0x48 (by decide) 6 (.rip 0x25371) (by decide) (by decide) (by decide))

theorem pinned1e8c (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1e8c wide).off (op1e8c wide).raw := by
  change Slice image 0x1e8c [0x48, 0x8D, 0x35, 0x71, 0x53, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1e93 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1e93 [0xE8, 0xC9, 0x03, 0x00, 0x00]
    (call_rel32_effect_step_data 0x100001e93 0x3c9 (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x100001e93 0x3c9 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned1e93 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1e93 wide).off (op1e93 wide).raw := by
  change Slice image 0x1e93 [0xE8, 0xC9, 0x03, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1e98 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1e98 [0x85, 0xC0]
    (test_r32_r32_effect_step 0x100001e98 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x100001e98 0xc0 (by decide))

theorem pinned1e98 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1e98 wide).off (op1e98 wide).raw := by
  change Slice image 0x1e98 [0x85, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op1e9a [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1e9a [0x0F, 0x85, 0xC1, 0x02, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001e9a)
      (jcc_rel32_effect_step 0x100001e9a 5 0x2c1) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001e9a)
      (jcc_rel32_effect_exact 0x100001e9a 5 0x2c1) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned1e9a [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1e9a wide).off (op1e9a wide).raw := by
  change Slice image 0x1e9a [0x0F, 0x85, 0xC1, 0x02, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1ea0 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1ea0 [0x4C, 0x89, 0xF7]
    (mov_r64_r64_effect_step 0x100001ea0 0x4c 0xf7 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001ea0 0x4c 0xf7 (by decide) (by decide))

theorem pinned1ea0 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1ea0 wide).off (op1ea0 wide).raw := by
  change Slice image 0x1ea0 [0x4C, 0x89, 0xF7]
  exact sectionAt (by decide +kernel)

noncomputable def op1ea3 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1ea3 [0x48, 0x8D, 0x35, 0x66, 0x58, 0x02, 0x00]
    (lea_r64_effect_step 0x100001ea3 0x48 (by decide) 6 (.rip 0x25866) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001ea3 0x48 (by decide) 6 (.rip 0x25866) (by decide) (by decide) (by decide))

theorem pinned1ea3 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1ea3 wide).off (op1ea3 wide).raw := by
  change Slice image 0x1ea3 [0x48, 0x8D, 0x35, 0x66, 0x58, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1eaa [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1eaa [0xE8, 0xB2, 0x03, 0x00, 0x00]
    (call_rel32_effect_step_data 0x100001eaa 0x3b2 (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x100001eaa 0x3b2 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned1eaa [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1eaa wide).off (op1eaa wide).raw := by
  change Slice image 0x1eaa [0xE8, 0xB2, 0x03, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1eaf (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1eaf [0x85, 0xC0]
    (test_r32_r32_effect_step 0x100001eaf 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x100001eaf 0xc0 (by decide))

theorem pinned1eaf (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1eaf wide).off (op1eaf wide).raw := by
  change Slice image 0x1eaf [0x85, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op1eb1 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1eb1 [0x0F, 0x85, 0xAA, 0x02, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001eb1)
      (jcc_rel32_effect_step 0x100001eb1 5 0x2aa) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001eb1)
      (jcc_rel32_effect_exact 0x100001eb1 5 0x2aa) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned1eb1 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1eb1 wide).off (op1eb1 wide).raw := by
  change Slice image 0x1eb1 [0x0F, 0x85, 0xAA, 0x02, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1eb7 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1eb7 [0x4C, 0x89, 0xF7]
    (mov_r64_r64_effect_step 0x100001eb7 0x4c 0xf7 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001eb7 0x4c 0xf7 (by decide) (by decide))

theorem pinned1eb7 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1eb7 wide).off (op1eb7 wide).raw := by
  change Slice image 0x1eb7 [0x4C, 0x89, 0xF7]
  exact sectionAt (by decide +kernel)

noncomputable def op1eba (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1eba [0x48, 0x8D, 0x35, 0xC8, 0x54, 0x02, 0x00]
    (lea_r64_effect_step 0x100001eba 0x48 (by decide) 6 (.rip 0x254c8) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001eba 0x48 (by decide) 6 (.rip 0x254c8) (by decide) (by decide) (by decide))

theorem pinned1eba (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1eba wide).off (op1eba wide).raw := by
  change Slice image 0x1eba [0x48, 0x8D, 0x35, 0xC8, 0x54, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1ec1 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1ec1 [0xE8, 0x9B, 0x03, 0x00, 0x00]
    (call_rel32_effect_step_data 0x100001ec1 0x39b (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x100001ec1 0x39b (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned1ec1 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1ec1 wide).off (op1ec1 wide).raw := by
  change Slice image 0x1ec1 [0xE8, 0x9B, 0x03, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1ec6 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1ec6 [0x85, 0xC0]
    (test_r32_r32_effect_step 0x100001ec6 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x100001ec6 0xc0 (by decide))

theorem pinned1ec6 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1ec6 wide).off (op1ec6 wide).raw := by
  change Slice image 0x1ec6 [0x85, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op1ec8 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1ec8 [0x0F, 0x84, 0x92, 0x01, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001ec8)
      (jcc_rel32_effect_step 0x100001ec8 4 0x192) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001ec8)
      (jcc_rel32_effect_exact 0x100001ec8 4 0x192) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned1ec8 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1ec8 wide).off (op1ec8 wide).raw := by
  change Slice image 0x1ec8 [0x0F, 0x84, 0x92, 0x01, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1ece [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1ece [0xE9, 0x8E, 0x02, 0x00, 0x00]
    (jmp_rel32_effect_step_data 0x100001ece 0x28e (Nat.lt_of_lt_of_le (by decide) wide))
    (jmp_rel32_effect_exact_data 0x100001ece 0x28e (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned1ece [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1ece wide).off (op1ece wide).raw := by
  change Slice image 0x1ece [0xE9, 0x8E, 0x02, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1ed3 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1ed3 [0x83, 0x7D, 0xD0, 0x00]
    (cmp_m32_imm8_effect_step_data 0x100001ed3 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide) 0x0)
    (cmp_m32_imm8_effect_exact_data 0x100001ed3 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide) 0x0)

theorem pinned1ed3 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1ed3 wide).off (op1ed3 wide).raw := by
  change Slice image 0x1ed3 [0x83, 0x7D, 0xD0, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1ed7 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1ed7 [0x0F, 0x85, 0x84, 0x02, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001ed7)
      (jcc_rel32_effect_step 0x100001ed7 5 0x284) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001ed7)
      (jcc_rel32_effect_exact 0x100001ed7 5 0x284) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned1ed7 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1ed7 wide).off (op1ed7 wide).raw := by
  change Slice image 0x1ed7 [0x0F, 0x85, 0x84, 0x02, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1edd [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1edd [0x41, 0x8A, 0x04, 0x24]
    (mov_r8_m8_rex_effect_step_data 0x100001edd 0x41 (by decide) 0 (.sib 12 none 0 .none) (by decide) (by decide) (by decide))
    (mov_r8_m8_rex_effect_exact_data 0x100001edd 0x41 (by decide) 0 (.sib 12 none 0 .none) (by decide) (by decide) (by decide))

theorem pinned1edd [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1edd wide).off (op1edd wide).raw := by
  change Slice image 0x1edd [0x41, 0x8A, 0x04, 0x24]
  exact sectionAt (by decide +kernel)

noncomputable def op1ee1 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1ee1 [0x4C, 0x89, 0xF9]
    (mov_r64_r64_effect_step 0x100001ee1 0x4c 0xf9 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001ee1 0x4c 0xf9 (by decide) (by decide))

theorem pinned1ee1 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1ee1 wide).off (op1ee1 wide).raw := by
  change Slice image 0x1ee1 [0x4C, 0x89, 0xF9]
  exact sectionAt (by decide +kernel)

noncomputable def op1ee4 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1ee4 [0x84, 0xC0]
    (test_r8_r8_effect_step 0x100001ee4 0xc0 (by decide) (by decide) (by decide))
    (test_r8_r8_effect_exact 0x100001ee4 0xc0 (by decide) (by decide) (by decide))

theorem pinned1ee4 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1ee4 wide).off (op1ee4 wide).raw := by
  change Slice image 0x1ee4 [0x84, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op1ee6 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1ee6 [0x74, 0x2B]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001ee6)
      (jcc_rel8_effect_step 0x100001ee6 4 0x2b) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001ee6)
      (jcc_rel8_effect_exact 0x100001ee6 4 0x2b) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned1ee6 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1ee6 wide).off (op1ee6 wide).raw := by
  change Slice image 0x1ee6 [0x74, 0x2B]
  exact sectionAt (by decide +kernel)

noncomputable def op1ee8 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1ee8 [0x31, 0xC9]
    (xor_r32_r32_effect_step 0x100001ee8 0xc9 (by decide))
    (xor_r32_r32_effect_exact 0x100001ee8 0xc9 (by decide))

theorem pinned1ee8 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1ee8 wide).off (op1ee8 wide).raw := by
  change Slice image 0x1ee8 [0x31, 0xC9]
  exact sectionAt (by decide +kernel)

noncomputable def op1eea (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1eea [0x89, 0xC2]
    (mov_r32_r32_effect_step 0x100001eea 0xc2 (by decide))
    (mov_r32_r32_effect_exact 0x100001eea 0xc2 (by decide))

theorem pinned1eea (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1eea wide).off (op1eea wide).raw := by
  change Slice image 0x1eea [0x89, 0xC2]
  exact sectionAt (by decide +kernel)

noncomputable def op1eec (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1eec [0x0F, 0xBE, 0xD2]
    (movsx_r32_r8_effect_step 0x100001eec 0xd2 (by decide) (by decide))
    (movsx_r32_r8_effect_exact 0x100001eec 0xd2 (by decide) (by decide))

theorem pinned1eec (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1eec wide).off (op1eec wide).raw := by
  change Slice image 0x1eec [0x0F, 0xBE, 0xD2]
  exact sectionAt (by decide +kernel)

noncomputable def op1eef (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1eef [0x8D, 0x72, 0xBF]
    (lea_r32_effect_step 0x100001eef 6 (.base 2 (.d8 0xbf)) (by decide) (by decide) (by decide))
    (lea_r32_effect_exact 0x100001eef 6 (.base 2 (.d8 0xbf)) (by decide) (by decide) (by decide))

theorem pinned1eef (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1eef wide).off (op1eef wide).raw := by
  change Slice image 0x1eef [0x8D, 0x72, 0xBF]
  exact sectionAt (by decide +kernel)

noncomputable def op1ef2 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1ef2 [0x8D, 0x7A, 0x20]
    (lea_r32_effect_step 0x100001ef2 7 (.base 2 (.d8 0x20)) (by decide) (by decide) (by decide))
    (lea_r32_effect_exact 0x100001ef2 7 (.base 2 (.d8 0x20)) (by decide) (by decide) (by decide))

theorem pinned1ef2 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1ef2 wide).off (op1ef2 wide).raw := by
  change Slice image 0x1ef2 [0x8D, 0x7A, 0x20]
  exact sectionAt (by decide +kernel)

noncomputable def op1ef5 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1ef5 [0x83, 0xFE, 0x1A]
    (cmp_r32_imm8_effect_step 0x100001ef5 0xfe 0x1a (by decide) (by decide))
    (cmp_r32_imm8_effect_exact 0x100001ef5 0xfe 0x1a (by decide) (by decide))

theorem pinned1ef5 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1ef5 wide).off (op1ef5 wide).raw := by
  change Slice image 0x1ef5 [0x83, 0xFE, 0x1A]
  exact sectionAt (by decide +kernel)

noncomputable def op1ef8 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1ef8 [0x0F, 0x43, 0xFA]
    (StepEffect.atFlags fun c => (cmov_r32_r32_effect_step 0x100001ef8 3 0xfa (by decide) c))
    (StepExact.atFlags fun c => (cmov_r32_r32_effect_exact 0x100001ef8 3 0xfa (by decide) c))

theorem pinned1ef8 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1ef8 wide).off (op1ef8 wide).raw := by
  change Slice image 0x1ef8 [0x0F, 0x43, 0xFA]
  exact sectionAt (by decide +kernel)

noncomputable def op1efb [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1efb [0x42, 0x0F, 0xBE, 0x14, 0x39]
    (movsx_r32_m8_rex_effect_step_data 0x100001efb 0x42 (by decide) 2 (.sib 1 (some 15) 0 .none) (by decide) (by decide) (by decide))
    (movsx_r32_m8_rex_effect_exact_data 0x100001efb 0x42 (by decide) 2 (.sib 1 (some 15) 0 .none) (by decide) (by decide) (by decide))

theorem pinned1efb [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1efb wide).off (op1efb wide).raw := by
  change Slice image 0x1efb [0x42, 0x0F, 0xBE, 0x14, 0x39]
  exact sectionAt (by decide +kernel)

noncomputable def op1f00 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1f00 [0x39, 0xD7]
    (cmp_r32_r32_effect_step 0x100001f00 0xd7 (by decide))
    (cmp_r32_r32_effect_exact 0x100001f00 0xd7 (by decide))

theorem pinned1f00 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1f00 wide).off (op1f00 wide).raw := by
  change Slice image 0x1f00 [0x39, 0xD7]
  exact sectionAt (by decide +kernel)

noncomputable def op1f02 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1f02 [0x75, 0x18]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001f02)
      (jcc_rel8_effect_step 0x100001f02 5 0x18) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001f02)
      (jcc_rel8_effect_exact 0x100001f02 5 0x18) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned1f02 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1f02 wide).off (op1f02 wide).raw := by
  change Slice image 0x1f02 [0x75, 0x18]
  exact sectionAt (by decide +kernel)

noncomputable def op1f04 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1f04 [0x41, 0x8A, 0x54, 0x0D, 0x02]
    (mov_r8_m8_rex_effect_step_data 0x100001f04 0x41 (by decide) 2 (.sib 13 (some 1) 0 (.d8 0x2)) (by decide) (by decide) (by decide))
    (mov_r8_m8_rex_effect_exact_data 0x100001f04 0x41 (by decide) 2 (.sib 13 (some 1) 0 (.d8 0x2)) (by decide) (by decide) (by decide))

theorem pinned1f04 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1f04 wide).off (op1f04 wide).raw := by
  change Slice image 0x1f04 [0x41, 0x8A, 0x54, 0x0D, 0x02]
  exact sectionAt (by decide +kernel)

noncomputable def op1f09 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1f09 [0x48, 0xFF, 0xC1]
    (inc_r64_effect_step 0x100001f09 0x48 0xc1 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x100001f09 0x48 0xc1 (by decide) (by decide) (by decide))

theorem pinned1f09 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1f09 wide).off (op1f09 wide).raw := by
  change Slice image 0x1f09 [0x48, 0xFF, 0xC1]
  exact sectionAt (by decide +kernel)

noncomputable def op1f0c (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1f0c [0x84, 0xD2]
    (test_r8_r8_effect_step 0x100001f0c 0xd2 (by decide) (by decide) (by decide))
    (test_r8_r8_effect_exact 0x100001f0c 0xd2 (by decide) (by decide) (by decide))

theorem pinned1f0c (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1f0c wide).off (op1f0c wide).raw := by
  change Slice image 0x1f0c [0x84, 0xD2]
  exact sectionAt (by decide +kernel)

noncomputable def op1f0e [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1f0e [0x75, 0xDC]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001f0e)
      (jcc_rel8_effect_step 0x100001f0e 5 0xdc) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001f0e)
      (jcc_rel8_effect_exact 0x100001f0e 5 0xdc) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned1f0e [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1f0e wide).off (op1f0e wide).raw := by
  change Slice image 0x1f0e [0x75, 0xDC]
  exact sectionAt (by decide +kernel)

noncomputable def op1f10 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1f10 [0x4C, 0x01, 0xF9]
    (add_r64_r64_effect_step 0x100001f10 0x4c 0xf9 (by decide) (by decide))
    (add_r64_r64_effect_exact 0x100001f10 0x4c 0xf9 (by decide) (by decide))

theorem pinned1f10 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1f10 wide).off (op1f10 wide).raw := by
  change Slice image 0x1f10 [0x4C, 0x01, 0xF9]
  exact sectionAt (by decide +kernel)

noncomputable def op1f13 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1f13 [0x80, 0x39, 0x00]
    (cmp_m8_imm8_effect_step_data 0x100001f13 (.base 1 .none) (by decide) (by decide) (by decide) 0x0)
    (cmp_m8_imm8_effect_exact_data 0x100001f13 (.base 1 .none) (by decide) (by decide) (by decide) 0x0)

theorem pinned1f13 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1f13 wide).off (op1f13 wide).raw := by
  change Slice image 0x1f13 [0x80, 0x39, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1f16 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1f16 [0x0F, 0x84, 0x13, 0x01, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001f16)
      (jcc_rel32_effect_step 0x100001f16 4 0x113) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001f16)
      (jcc_rel32_effect_exact 0x100001f16 4 0x113) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned1f16 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1f16 wide).off (op1f16 wide).raw := by
  change Slice image 0x1f16 [0x0F, 0x84, 0x13, 0x01, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1f1c (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1f1c [0x48, 0x89, 0xD9]
    (mov_r64_r64_effect_step 0x100001f1c 0x48 0xd9 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001f1c 0x48 0xd9 (by decide) (by decide))

theorem pinned1f1c (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1f1c wide).off (op1f1c wide).raw := by
  change Slice image 0x1f1c [0x48, 0x89, 0xD9]
  exact sectionAt (by decide +kernel)

noncomputable def op1f1f (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1f1f [0x84, 0xC0]
    (test_r8_r8_effect_step 0x100001f1f 0xc0 (by decide) (by decide) (by decide))
    (test_r8_r8_effect_exact 0x100001f1f 0xc0 (by decide) (by decide) (by decide))

theorem pinned1f1f (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1f1f wide).off (op1f1f wide).raw := by
  change Slice image 0x1f1f [0x84, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op1f21 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1f21 [0x74, 0x28]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001f21)
      (jcc_rel8_effect_step 0x100001f21 4 0x28) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001f21)
      (jcc_rel8_effect_exact 0x100001f21 4 0x28) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned1f21 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1f21 wide).off (op1f21 wide).raw := by
  change Slice image 0x1f21 [0x74, 0x28]
  exact sectionAt (by decide +kernel)

noncomputable def op1f23 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1f23 [0x31, 0xC9]
    (xor_r32_r32_effect_step 0x100001f23 0xc9 (by decide))
    (xor_r32_r32_effect_exact 0x100001f23 0xc9 (by decide))

theorem pinned1f23 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1f23 wide).off (op1f23 wide).raw := by
  change Slice image 0x1f23 [0x31, 0xC9]
  exact sectionAt (by decide +kernel)

noncomputable def op1f25 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1f25 [0x0F, 0xBE, 0xC0]
    (movsx_r32_r8_effect_step 0x100001f25 0xc0 (by decide) (by decide))
    (movsx_r32_r8_effect_exact 0x100001f25 0xc0 (by decide) (by decide))

theorem pinned1f25 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1f25 wide).off (op1f25 wide).raw := by
  change Slice image 0x1f25 [0x0F, 0xBE, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op1f28 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1f28 [0x8D, 0x50, 0xBF]
    (lea_r32_effect_step 0x100001f28 2 (.base 0 (.d8 0xbf)) (by decide) (by decide) (by decide))
    (lea_r32_effect_exact 0x100001f28 2 (.base 0 (.d8 0xbf)) (by decide) (by decide) (by decide))

theorem pinned1f28 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1f28 wide).off (op1f28 wide).raw := by
  change Slice image 0x1f28 [0x8D, 0x50, 0xBF]
  exact sectionAt (by decide +kernel)

noncomputable def op1f2b (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1f2b [0x8D, 0x70, 0x20]
    (lea_r32_effect_step 0x100001f2b 6 (.base 0 (.d8 0x20)) (by decide) (by decide) (by decide))
    (lea_r32_effect_exact 0x100001f2b 6 (.base 0 (.d8 0x20)) (by decide) (by decide) (by decide))

theorem pinned1f2b (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1f2b wide).off (op1f2b wide).raw := by
  change Slice image 0x1f2b [0x8D, 0x70, 0x20]
  exact sectionAt (by decide +kernel)

noncomputable def op1f2e (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1f2e [0x83, 0xFA, 0x1A]
    (cmp_r32_imm8_effect_step 0x100001f2e 0xfa 0x1a (by decide) (by decide))
    (cmp_r32_imm8_effect_exact 0x100001f2e 0xfa 0x1a (by decide) (by decide))

theorem pinned1f2e (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1f2e wide).off (op1f2e wide).raw := by
  change Slice image 0x1f2e [0x83, 0xFA, 0x1A]
  exact sectionAt (by decide +kernel)

noncomputable def op1f31 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1f31 [0x0F, 0x43, 0xF0]
    (StepEffect.atFlags fun c => (cmov_r32_r32_effect_step 0x100001f31 3 0xf0 (by decide) c))
    (StepExact.atFlags fun c => (cmov_r32_r32_effect_exact 0x100001f31 3 0xf0 (by decide) c))

theorem pinned1f31 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1f31 wide).off (op1f31 wide).raw := by
  change Slice image 0x1f31 [0x0F, 0x43, 0xF0]
  exact sectionAt (by decide +kernel)

noncomputable def op1f34 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1f34 [0x0F, 0xBE, 0x04, 0x19]
    (movsx_r32_m8_effect_step_data 0x100001f34 0 (.sib 1 (some 3) 0 .none) (by decide) (by decide) (by decide))
    (movsx_r32_m8_effect_exact_data 0x100001f34 0 (.sib 1 (some 3) 0 .none) (by decide) (by decide) (by decide))

theorem pinned1f34 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1f34 wide).off (op1f34 wide).raw := by
  change Slice image 0x1f34 [0x0F, 0xBE, 0x04, 0x19]
  exact sectionAt (by decide +kernel)

noncomputable def op1f38 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1f38 [0x39, 0xC6]
    (cmp_r32_r32_effect_step 0x100001f38 0xc6 (by decide))
    (cmp_r32_r32_effect_exact 0x100001f38 0xc6 (by decide))

theorem pinned1f38 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1f38 wide).off (op1f38 wide).raw := by
  change Slice image 0x1f38 [0x39, 0xC6]
  exact sectionAt (by decide +kernel)

noncomputable def op1f3a [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1f3a [0x75, 0x18]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001f3a)
      (jcc_rel8_effect_step 0x100001f3a 5 0x18) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001f3a)
      (jcc_rel8_effect_exact 0x100001f3a 5 0x18) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned1f3a [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1f3a wide).off (op1f3a wide).raw := by
  change Slice image 0x1f3a [0x75, 0x18]
  exact sectionAt (by decide +kernel)

noncomputable def op1f3c [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1f3c [0x41, 0x8A, 0x44, 0x0D, 0x02]
    (mov_r8_m8_rex_effect_step_data 0x100001f3c 0x41 (by decide) 0 (.sib 13 (some 1) 0 (.d8 0x2)) (by decide) (by decide) (by decide))
    (mov_r8_m8_rex_effect_exact_data 0x100001f3c 0x41 (by decide) 0 (.sib 13 (some 1) 0 (.d8 0x2)) (by decide) (by decide) (by decide))

theorem pinned1f3c [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1f3c wide).off (op1f3c wide).raw := by
  change Slice image 0x1f3c [0x41, 0x8A, 0x44, 0x0D, 0x02]
  exact sectionAt (by decide +kernel)

noncomputable def op1f41 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1f41 [0x48, 0xFF, 0xC1]
    (inc_r64_effect_step 0x100001f41 0x48 0xc1 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x100001f41 0x48 0xc1 (by decide) (by decide) (by decide))

theorem pinned1f41 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1f41 wide).off (op1f41 wide).raw := by
  change Slice image 0x1f41 [0x48, 0xFF, 0xC1]
  exact sectionAt (by decide +kernel)

noncomputable def op1f44 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1f44 [0x84, 0xC0]
    (test_r8_r8_effect_step 0x100001f44 0xc0 (by decide) (by decide) (by decide))
    (test_r8_r8_effect_exact 0x100001f44 0xc0 (by decide) (by decide) (by decide))

theorem pinned1f44 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1f44 wide).off (op1f44 wide).raw := by
  change Slice image 0x1f44 [0x84, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op1f46 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1f46 [0x75, 0xDD]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001f46)
      (jcc_rel8_effect_step 0x100001f46 5 0xdd) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001f46)
      (jcc_rel8_effect_exact 0x100001f46 5 0xdd) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned1f46 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1f46 wide).off (op1f46 wide).raw := by
  change Slice image 0x1f46 [0x75, 0xDD]
  exact sectionAt (by decide +kernel)

noncomputable def op1f48 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1f48 [0x48, 0x01, 0xD9]
    (add_r64_r64_effect_step 0x100001f48 0x48 0xd9 (by decide) (by decide))
    (add_r64_r64_effect_exact 0x100001f48 0x48 0xd9 (by decide) (by decide))

theorem pinned1f48 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1f48 wide).off (op1f48 wide).raw := by
  change Slice image 0x1f48 [0x48, 0x01, 0xD9]
  exact sectionAt (by decide +kernel)

noncomputable def op1f4b [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1f4b [0x80, 0x39, 0x00]
    (cmp_m8_imm8_effect_step_data 0x100001f4b (.base 1 .none) (by decide) (by decide) (by decide) 0x0)
    (cmp_m8_imm8_effect_exact_data 0x100001f4b (.base 1 .none) (by decide) (by decide) (by decide) 0x0)

theorem pinned1f4b [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1f4b wide).off (op1f4b wide).raw := by
  change Slice image 0x1f4b [0x80, 0x39, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1f4e [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1f4e [0x0F, 0x84, 0xDB, 0x00, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001f4e)
      (jcc_rel32_effect_step 0x100001f4e 4 0xdb) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001f4e)
      (jcc_rel32_effect_exact 0x100001f4e 4 0xdb) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned1f4e [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1f4e wide).off (op1f4e wide).raw := by
  change Slice image 0x1f4e [0x0F, 0x84, 0xDB, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1f54 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1f54 [0x4C, 0x89, 0xE7]
    (mov_r64_r64_effect_step 0x100001f54 0x4c 0xe7 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001f54 0x4c 0xe7 (by decide) (by decide))

theorem pinned1f54 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1f54 wide).off (op1f54 wide).raw := by
  change Slice image 0x1f54 [0x4C, 0x89, 0xE7]
  exact sectionAt (by decide +kernel)

noncomputable def op1f57 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1f57 [0x48, 0x8D, 0x35, 0xDD, 0x54, 0x02, 0x00]
    (lea_r64_effect_step 0x100001f57 0x48 (by decide) 6 (.rip 0x254dd) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001f57 0x48 (by decide) 6 (.rip 0x254dd) (by decide) (by decide) (by decide))

theorem pinned1f57 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1f57 wide).off (op1f57 wide).raw := by
  change Slice image 0x1f57 [0x48, 0x8D, 0x35, 0xDD, 0x54, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1f5e [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1f5e [0xE8, 0xFE, 0x02, 0x00, 0x00]
    (call_rel32_effect_step_data 0x100001f5e 0x2fe (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x100001f5e 0x2fe (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned1f5e [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1f5e wide).off (op1f5e wide).raw := by
  change Slice image 0x1f5e [0xE8, 0xFE, 0x02, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1f63 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1f63 [0xC7, 0x45, 0xD0, 0x01, 0x00, 0x00, 0x00]
    (mov_m32_imm32_effect_step_data 0x100001f63 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide) 0x1)
    (mov_m32_imm32_effect_exact_data 0x100001f63 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide) 0x1)

theorem pinned1f63 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1f63 wide).off (op1f63 wide).raw := by
  change Slice image 0x1f63 [0xC7, 0x45, 0xD0, 0x01, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1f6a [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1f6a [0xE9, 0xE9, 0x00, 0x00, 0x00]
    (jmp_rel32_effect_step_data 0x100001f6a 0xe9 (Nat.lt_of_lt_of_le (by decide) wide))
    (jmp_rel32_effect_exact_data 0x100001f6a 0xe9 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned1f6a [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1f6a wide).off (op1f6a wide).raw := by
  change Slice image 0x1f6a [0xE9, 0xE9, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1f6f [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1f6f [0x8B, 0x45, 0xCC]
    (mov_r32_m32_low_effect_step_data 0x100001f6f 0 (.base 5 (.d8 0xcc)) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x100001f6f 0 (.base 5 (.d8 0xcc)) (by decide) (by decide) (by decide))

theorem pinned1f6f [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1f6f wide).off (op1f6f wide).raw := by
  change Slice image 0x1f6f [0x8B, 0x45, 0xCC]
  exact sectionAt (by decide +kernel)

noncomputable def op1f72 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1f72 [0x0B, 0x45, 0xD4]
    (or_r32_m32_effect_step_data 0x100001f72 0 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide))
    (or_r32_m32_effect_exact_data 0x100001f72 0 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide))

theorem pinned1f72 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1f72 wide).off (op1f72 wide).raw := by
  change Slice image 0x1f72 [0x0B, 0x45, 0xD4]
  exact sectionAt (by decide +kernel)

noncomputable def op1f75 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1f75 [0x0F, 0x85, 0xE6, 0x01, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001f75)
      (jcc_rel32_effect_step 0x100001f75 5 0x1e6) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001f75)
      (jcc_rel32_effect_exact 0x100001f75 5 0x1e6) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned1f75 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1f75 wide).off (op1f75 wide).raw := by
  change Slice image 0x1f75 [0x0F, 0x85, 0xE6, 0x01, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1f7b (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1f7b [0x4C, 0x89, 0xE7]
    (mov_r64_r64_effect_step 0x100001f7b 0x4c 0xe7 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001f7b 0x4c 0xe7 (by decide) (by decide))

theorem pinned1f7b (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1f7b wide).off (op1f7b wide).raw := by
  change Slice image 0x1f7b [0x4C, 0x89, 0xE7]
  exact sectionAt (by decide +kernel)

noncomputable def op1f7e (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1f7e [0xBE, 0x0A, 0x00, 0x00, 0x00]
    (mov_r32_imm32_effect_step 0x100001f7e 0xbe (by decide) 0xa)
    (mov_r32_imm32_effect_exact 0x100001f7e 0xbe (by decide) 0xa)

theorem pinned1f7e (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1f7e wide).off (op1f7e wide).raw := by
  change Slice image 0x1f7e [0xBE, 0x0A, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1f83 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1f83 [0x48, 0x8D, 0x55, 0xB4]
    (lea_r64_effect_step 0x100001f83 0x48 (by decide) 2 (.base 5 (.d8 0xb4)) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001f83 0x48 (by decide) 2 (.base 5 (.d8 0xb4)) (by decide) (by decide) (by decide))

theorem pinned1f83 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1f83 wide).off (op1f83 wide).raw := by
  change Slice image 0x1f83 [0x48, 0x8D, 0x55, 0xB4]
  exact sectionAt (by decide +kernel)

noncomputable def op1f87 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1f87 [0xE8, 0x12, 0x03, 0x00, 0x00]
    (call_rel32_effect_step_data 0x100001f87 0x312 (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x100001f87 0x312 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned1f87 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1f87 wide).off (op1f87 wide).raw := by
  change Slice image 0x1f87 [0xE8, 0x12, 0x03, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1f8c [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1f8c [0xC7, 0x45, 0xD4, 0x00, 0x00, 0x00, 0x00]
    (mov_m32_imm32_effect_step_data 0x100001f8c (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide) 0x0)
    (mov_m32_imm32_effect_exact_data 0x100001f8c (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide) 0x0)

theorem pinned1f8c [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1f8c wide).off (op1f8c wide).raw := by
  change Slice image 0x1f8c [0xC7, 0x45, 0xD4, 0x00, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1f93 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1f93 [0x85, 0xC0]
    (test_r32_r32_effect_step 0x100001f93 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x100001f93 0xc0 (by decide))

theorem pinned1f93 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1f93 wide).off (op1f93 wide).raw := by
  change Slice image 0x1f93 [0x85, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op1f95 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1f95 [0x0F, 0x84, 0xC6, 0x01, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001f95)
      (jcc_rel32_effect_step 0x100001f95 4 0x1c6) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001f95)
      (jcc_rel32_effect_exact 0x100001f95 4 0x1c6) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned1f95 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1f95 wide).off (op1f95 wide).raw := by
  change Slice image 0x1f95 [0x0F, 0x84, 0xC6, 0x01, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1f9b [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1f9b [0x8B, 0x45, 0xB4]
    (mov_r32_m32_low_effect_step_data 0x100001f9b 0 (.base 5 (.d8 0xb4)) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x100001f9b 0 (.base 5 (.d8 0xb4)) (by decide) (by decide) (by decide))

theorem pinned1f9b [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1f9b wide).off (op1f9b wide).raw := by
  change Slice image 0x1f9b [0x8B, 0x45, 0xB4]
  exact sectionAt (by decide +kernel)

noncomputable def op1f9e [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1f9e [0xC7, 0x45, 0xCC, 0x01, 0x00, 0x00, 0x00]
    (mov_m32_imm32_effect_step_data 0x100001f9e (.base 5 (.d8 0xcc)) (by decide) (by decide) (by decide) 0x1)
    (mov_m32_imm32_effect_exact_data 0x100001f9e (.base 5 (.d8 0xcc)) (by decide) (by decide) (by decide) 0x1)

theorem pinned1f9e [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1f9e wide).off (op1f9e wide).raw := by
  change Slice image 0x1f9e [0xC7, 0x45, 0xCC, 0x01, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1fa5 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1fa5 [0x41, 0xBD, 0x00, 0x00, 0x00, 0x00]
    (mov_r32_imm32_rex_effect_step 0x100001fa5 0x41 0xbd (by decide) (by decide) 0x0)
    (mov_r32_imm32_rex_effect_exact 0x100001fa5 0x41 0xbd (by decide) (by decide) 0x0)

theorem pinned1fa5 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1fa5 wide).off (op1fa5 wide).raw := by
  change Slice image 0x1fa5 [0x41, 0xBD, 0x00, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1fab [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1fab [0x48, 0x89, 0x45, 0xC0]
    (mov_m64_r64_effect_step_data 0x100001fab 0x48 (by decide) 0 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x100001fab 0x48 (by decide) 0 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide))

theorem pinned1fab [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1fab wide).off (op1fab wide).raw := by
  change Slice image 0x1fab [0x48, 0x89, 0x45, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op1faf (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1faf [0x85, 0xC0]
    (test_r32_r32_effect_step 0x100001faf 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x100001faf 0xc0 (by decide))

theorem pinned1faf (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1faf wide).off (op1faf wide).raw := by
  change Slice image 0x1faf [0x85, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op1fb1 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1fb1 [0x0F, 0x85, 0xA9, 0x00, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001fb1)
      (jcc_rel32_effect_step 0x100001fb1 5 0xa9) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001fb1)
      (jcc_rel32_effect_exact 0x100001fb1 5 0xa9) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned1fb1 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1fb1 wide).off (op1fb1 wide).raw := by
  change Slice image 0x1fb1 [0x0F, 0x85, 0xA9, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1fb7 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1fb7 [0xE9, 0xA8, 0x01, 0x00, 0x00]
    (jmp_rel32_effect_step_data 0x100001fb7 0x1a8 (Nat.lt_of_lt_of_le (by decide) wide))
    (jmp_rel32_effect_exact_data 0x100001fb7 0x1a8 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned1fb7 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1fb7 wide).off (op1fb7 wide).raw := by
  change Slice image 0x1fb7 [0xE9, 0xA8, 0x01, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1fbc [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1fbc [0x8B, 0x45, 0xCC]
    (mov_r32_m32_low_effect_step_data 0x100001fbc 0 (.base 5 (.d8 0xcc)) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x100001fbc 0 (.base 5 (.d8 0xcc)) (by decide) (by decide) (by decide))

theorem pinned1fbc [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1fbc wide).off (op1fbc wide).raw := by
  change Slice image 0x1fbc [0x8B, 0x45, 0xCC]
  exact sectionAt (by decide +kernel)

noncomputable def op1fbf [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1fbf [0x0B, 0x45, 0xD4]
    (or_r32_m32_effect_step_data 0x100001fbf 0 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide))
    (or_r32_m32_effect_exact_data 0x100001fbf 0 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide))

theorem pinned1fbf [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1fbf wide).off (op1fbf wide).raw := by
  change Slice image 0x1fbf [0x0B, 0x45, 0xD4]
  exact sectionAt (by decide +kernel)

noncomputable def op1fc2 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1fc2 [0x0F, 0x85, 0x99, 0x01, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001fc2)
      (jcc_rel32_effect_step 0x100001fc2 5 0x199) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001fc2)
      (jcc_rel32_effect_exact 0x100001fc2 5 0x199) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned1fc2 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1fc2 wide).off (op1fc2 wide).raw := by
  change Slice image 0x1fc2 [0x0F, 0x85, 0x99, 0x01, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1fc8 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1fc8 [0x41, 0x8A, 0x0C, 0x24]
    (mov_r8_m8_rex_effect_step_data 0x100001fc8 0x41 (by decide) 1 (.sib 12 none 0 .none) (by decide) (by decide) (by decide))
    (mov_r8_m8_rex_effect_exact_data 0x100001fc8 0x41 (by decide) 1 (.sib 12 none 0 .none) (by decide) (by decide) (by decide))

theorem pinned1fc8 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1fc8 wide).off (op1fc8 wide).raw := by
  change Slice image 0x1fc8 [0x41, 0x8A, 0x0C, 0x24]
  exact sectionAt (by decide +kernel)

noncomputable def op1fcc (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1fcc [0x48, 0x8D, 0x05, 0x52, 0x52, 0x02, 0x00]
    (lea_r64_effect_step 0x100001fcc 0x48 (by decide) 0 (.rip 0x25252) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001fcc 0x48 (by decide) 0 (.rip 0x25252) (by decide) (by decide) (by decide))

theorem pinned1fcc (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1fcc wide).off (op1fcc wide).raw := by
  change Slice image 0x1fcc [0x48, 0x8D, 0x05, 0x52, 0x52, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1fd3 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1fd3 [0x84, 0xC9]
    (test_r8_r8_effect_step 0x100001fd3 0xc9 (by decide) (by decide) (by decide))
    (test_r8_r8_effect_exact 0x100001fd3 0xc9 (by decide) (by decide) (by decide))

theorem pinned1fd3 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1fd3 wide).off (op1fd3 wide).raw := by
  change Slice image 0x1fd3 [0x84, 0xC9]
  exact sectionAt (by decide +kernel)

noncomputable def op1fd5 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1fd5 [0x74, 0x3A]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001fd5)
      (jcc_rel8_effect_step 0x100001fd5 4 0x3a) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001fd5)
      (jcc_rel8_effect_exact 0x100001fd5 4 0x3a) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned1fd5 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1fd5 wide).off (op1fd5 wide).raw := by
  change Slice image 0x1fd5 [0x74, 0x3A]
  exact sectionAt (by decide +kernel)

noncomputable def op1fd7 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1fd7 [0x31, 0xC0]
    (xor_r32_r32_effect_step 0x100001fd7 0xc0 (by decide))
    (xor_r32_r32_effect_exact 0x100001fd7 0xc0 (by decide))

theorem pinned1fd7 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1fd7 wide).off (op1fd7 wide).raw := by
  change Slice image 0x1fd7 [0x31, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op1fd9 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1fd9 [0x0F, 0xBE, 0xC9]
    (movsx_r32_r8_effect_step 0x100001fd9 0xc9 (by decide) (by decide))
    (movsx_r32_r8_effect_exact 0x100001fd9 0xc9 (by decide) (by decide))

theorem pinned1fd9 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1fd9 wide).off (op1fd9 wide).raw := by
  change Slice image 0x1fd9 [0x0F, 0xBE, 0xC9]
  exact sectionAt (by decide +kernel)

noncomputable def op1fdc (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1fdc [0x8D, 0x51, 0xBF]
    (lea_r32_effect_step 0x100001fdc 2 (.base 1 (.d8 0xbf)) (by decide) (by decide) (by decide))
    (lea_r32_effect_exact 0x100001fdc 2 (.base 1 (.d8 0xbf)) (by decide) (by decide) (by decide))

theorem pinned1fdc (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1fdc wide).off (op1fdc wide).raw := by
  change Slice image 0x1fdc [0x8D, 0x51, 0xBF]
  exact sectionAt (by decide +kernel)

noncomputable def op1fdf (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1fdf [0x8D, 0x71, 0x20]
    (lea_r32_effect_step 0x100001fdf 6 (.base 1 (.d8 0x20)) (by decide) (by decide) (by decide))
    (lea_r32_effect_exact 0x100001fdf 6 (.base 1 (.d8 0x20)) (by decide) (by decide) (by decide))

theorem pinned1fdf (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1fdf wide).off (op1fdf wide).raw := by
  change Slice image 0x1fdf [0x8D, 0x71, 0x20]
  exact sectionAt (by decide +kernel)

noncomputable def op1fe2 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1fe2 [0x83, 0xFA, 0x1A]
    (cmp_r32_imm8_effect_step 0x100001fe2 0xfa 0x1a (by decide) (by decide))
    (cmp_r32_imm8_effect_exact 0x100001fe2 0xfa 0x1a (by decide) (by decide))

theorem pinned1fe2 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1fe2 wide).off (op1fe2 wide).raw := by
  change Slice image 0x1fe2 [0x83, 0xFA, 0x1A]
  exact sectionAt (by decide +kernel)

noncomputable def op1fe5 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1fe5 [0x0F, 0x43, 0xF1]
    (StepEffect.atFlags fun c => (cmov_r32_r32_effect_step 0x100001fe5 3 0xf1 (by decide) c))
    (StepExact.atFlags fun c => (cmov_r32_r32_effect_exact 0x100001fe5 3 0xf1 (by decide) c))

theorem pinned1fe5 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1fe5 wide).off (op1fe5 wide).raw := by
  change Slice image 0x1fe5 [0x0F, 0x43, 0xF1]
  exact sectionAt (by decide +kernel)

noncomputable def op1fe8 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1fe8 [0x48, 0x8D, 0x0D, 0x36, 0x52, 0x02, 0x00]
    (lea_r64_effect_step 0x100001fe8 0x48 (by decide) 1 (.rip 0x25236) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001fe8 0x48 (by decide) 1 (.rip 0x25236) (by decide) (by decide) (by decide))

theorem pinned1fe8 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1fe8 wide).off (op1fe8 wide).raw := by
  change Slice image 0x1fe8 [0x48, 0x8D, 0x0D, 0x36, 0x52, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1fef [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1fef [0x0F, 0xBE, 0x0C, 0x08]
    (movsx_r32_m8_effect_step_data 0x100001fef 1 (.sib 0 (some 1) 0 .none) (by decide) (by decide) (by decide))
    (movsx_r32_m8_effect_exact_data 0x100001fef 1 (.sib 0 (some 1) 0 .none) (by decide) (by decide) (by decide))

theorem pinned1fef [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1fef wide).off (op1fef wide).raw := by
  change Slice image 0x1fef [0x0F, 0xBE, 0x0C, 0x08]
  exact sectionAt (by decide +kernel)

noncomputable def op1ff3 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1ff3 [0x39, 0xCE]
    (cmp_r32_r32_effect_step 0x100001ff3 0xce (by decide))
    (cmp_r32_r32_effect_exact 0x100001ff3 0xce (by decide))

theorem pinned1ff3 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1ff3 wide).off (op1ff3 wide).raw := by
  change Slice image 0x1ff3 [0x39, 0xCE]
  exact sectionAt (by decide +kernel)

noncomputable def op1ff5 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1ff5 [0x0F, 0x85, 0x66, 0x01, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001ff5)
      (jcc_rel32_effect_step 0x100001ff5 5 0x166) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001ff5)
      (jcc_rel32_effect_exact 0x100001ff5 5 0x166) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned1ff5 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1ff5 wide).off (op1ff5 wide).raw := by
  change Slice image 0x1ff5 [0x0F, 0x85, 0x66, 0x01, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1ffb [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1ffb [0x41, 0x8A, 0x4C, 0x05, 0x02]
    (mov_r8_m8_rex_effect_step_data 0x100001ffb 0x41 (by decide) 1 (.sib 13 (some 0) 0 (.d8 0x2)) (by decide) (by decide) (by decide))
    (mov_r8_m8_rex_effect_exact_data 0x100001ffb 0x41 (by decide) 1 (.sib 13 (some 0) 0 (.d8 0x2)) (by decide) (by decide) (by decide))

theorem pinned1ffb [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1ffb wide).off (op1ffb wide).raw := by
  change Slice image 0x1ffb [0x41, 0x8A, 0x4C, 0x05, 0x02]
  exact sectionAt (by decide +kernel)

noncomputable def op2000 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2000 [0x48, 0xFF, 0xC0]
    (inc_r64_effect_step 0x100002000 0x48 0xc0 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x100002000 0x48 0xc0 (by decide) (by decide) (by decide))

theorem pinned2000 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2000 wide).off (op2000 wide).raw := by
  change Slice image 0x2000 [0x48, 0xFF, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op2003 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2003 [0x84, 0xC9]
    (test_r8_r8_effect_step 0x100002003 0xc9 (by decide) (by decide) (by decide))
    (test_r8_r8_effect_exact 0x100002003 0xc9 (by decide) (by decide) (by decide))

theorem pinned2003 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2003 wide).off (op2003 wide).raw := by
  change Slice image 0x2003 [0x84, 0xC9]
  exact sectionAt (by decide +kernel)

noncomputable def op2005 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2005 [0x75, 0xD2]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100002005)
      (jcc_rel8_effect_step 0x100002005 5 0xd2) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100002005)
      (jcc_rel8_effect_exact 0x100002005 5 0xd2) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned2005 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2005 wide).off (op2005 wide).raw := by
  change Slice image 0x2005 [0x75, 0xD2]
  exact sectionAt (by decide +kernel)

noncomputable def op2007 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2007 [0x48, 0x8D, 0x0D, 0x17, 0x52, 0x02, 0x00]
    (lea_r64_effect_step 0x100002007 0x48 (by decide) 1 (.rip 0x25217) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100002007 0x48 (by decide) 1 (.rip 0x25217) (by decide) (by decide) (by decide))

theorem pinned2007 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2007 wide).off (op2007 wide).raw := by
  change Slice image 0x2007 [0x48, 0x8D, 0x0D, 0x17, 0x52, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op200e (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x200e [0x48, 0x01, 0xC8]
    (add_r64_r64_effect_step 0x10000200e 0x48 0xc8 (by decide) (by decide))
    (add_r64_r64_effect_exact 0x10000200e 0x48 0xc8 (by decide) (by decide))

theorem pinned200e (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op200e wide).off (op200e wide).raw := by
  change Slice image 0x200e [0x48, 0x01, 0xC8]
  exact sectionAt (by decide +kernel)

noncomputable def op2011 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2011 [0xC7, 0x45, 0xD4, 0x01, 0x00, 0x00, 0x00]
    (mov_m32_imm32_effect_step_data 0x100002011 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide) 0x1)
    (mov_m32_imm32_effect_exact_data 0x100002011 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide) 0x1)

theorem pinned2011 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2011 wide).off (op2011 wide).raw := by
  change Slice image 0x2011 [0xC7, 0x45, 0xD4, 0x01, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2018 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2018 [0xC7, 0x45, 0xCC, 0x00, 0x00, 0x00, 0x00]
    (mov_m32_imm32_effect_step_data 0x100002018 (.base 5 (.d8 0xcc)) (by decide) (by decide) (by decide) 0x0)
    (mov_m32_imm32_effect_exact_data 0x100002018 (.base 5 (.d8 0xcc)) (by decide) (by decide) (by decide) 0x0)

theorem pinned2018 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2018 wide).off (op2018 wide).raw := by
  change Slice image 0x2018 [0xC7, 0x45, 0xCC, 0x00, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op201f [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x201f [0x80, 0x38, 0x00]
    (cmp_m8_imm8_effect_step_data 0x10000201f (.base 0 .none) (by decide) (by decide) (by decide) 0x0)
    (cmp_m8_imm8_effect_exact_data 0x10000201f (.base 0 .none) (by decide) (by decide) (by decide) 0x0)

theorem pinned201f [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op201f wide).off (op201f wide).raw := by
  change Slice image 0x201f [0x80, 0x38, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2022 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2022 [0x41, 0xBD, 0x00, 0x00, 0x00, 0x00]
    (mov_r32_imm32_rex_effect_step 0x100002022 0x41 0xbd (by decide) (by decide) 0x0)
    (mov_r32_imm32_rex_effect_exact 0x100002022 0x41 0xbd (by decide) (by decide) 0x0)

theorem pinned2022 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2022 wide).off (op2022 wide).raw := by
  change Slice image 0x2022 [0x41, 0xBD, 0x00, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2028 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2028 [0x74, 0x36]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100002028)
      (jcc_rel8_effect_step 0x100002028 4 0x36) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100002028)
      (jcc_rel8_effect_exact 0x100002028 4 0x36) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned2028 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2028 wide).off (op2028 wide).raw := by
  change Slice image 0x2028 [0x74, 0x36]
  exact sectionAt (by decide +kernel)

noncomputable def op202a [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x202a [0xE9, 0x35, 0x01, 0x00, 0x00]
    (jmp_rel32_effect_step_data 0x10000202a 0x135 (Nat.lt_of_lt_of_le (by decide) wide))
    (jmp_rel32_effect_exact_data 0x10000202a 0x135 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned202a [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op202a wide).off (op202a wide).raw := by
  change Slice image 0x202a [0xE9, 0x35, 0x01, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op202f [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x202f [0xC7, 0x45, 0xD0, 0x01, 0x00, 0x00, 0x00]
    (mov_m32_imm32_effect_step_data 0x10000202f (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide) 0x1)
    (mov_m32_imm32_effect_exact_data 0x10000202f (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide) 0x1)

theorem pinned202f [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op202f wide).off (op202f wide).raw := by
  change Slice image 0x202f [0xC7, 0x45, 0xD0, 0x01, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2036 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2036 [0xEB, 0x28]
    (jmp_rel8_effect_step_data 0x100002036 0x28 (Nat.lt_of_lt_of_le (by decide) wide))
    (jmp_rel8_effect_exact_data 0x100002036 0x28 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned2036 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2036 wide).off (op2036 wide).raw := by
  change Slice image 0x2036 [0xEB, 0x28]
  exact sectionAt (by decide +kernel)

noncomputable def op2038 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2038 [0x83, 0x7D, 0xB8, 0x00]
    (cmp_m32_imm8_effect_step_data 0x100002038 (.base 5 (.d8 0xb8)) (by decide) (by decide) (by decide) 0x0)
    (cmp_m32_imm8_effect_exact_data 0x100002038 (.base 5 (.d8 0xb8)) (by decide) (by decide) (by decide) 0x0)

theorem pinned2038 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2038 wide).off (op2038 wide).raw := by
  change Slice image 0x2038 [0x83, 0x7D, 0xB8, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op203c [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x203c [0x0F, 0x85, 0x1F, 0x01, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000203c)
      (jcc_rel32_effect_step 0x10000203c 5 0x11f) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000203c)
      (jcc_rel32_effect_exact 0x10000203c 5 0x11f) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned203c [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op203c wide).off (op203c wide).raw := by
  change Slice image 0x203c [0x0F, 0x85, 0x1F, 0x01, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2042 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2042 [0x4C, 0x89, 0xE7]
    (mov_r64_r64_effect_step 0x100002042 0x4c 0xe7 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100002042 0x4c 0xe7 (by decide) (by decide))

theorem pinned2042 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2042 wide).off (op2042 wide).raw := by
  change Slice image 0x2042 [0x4C, 0x89, 0xE7]
  exact sectionAt (by decide +kernel)

noncomputable def op2045 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2045 [0x48, 0x8D, 0x35, 0xBD, 0x55, 0x02, 0x00]
    (lea_r64_effect_step 0x100002045 0x48 (by decide) 6 (.rip 0x255bd) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100002045 0x48 (by decide) 6 (.rip 0x255bd) (by decide) (by decide) (by decide))

theorem pinned2045 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2045 wide).off (op2045 wide).raw := by
  change Slice image 0x2045 [0x48, 0x8D, 0x35, 0xBD, 0x55, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op204c [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x204c [0xE8, 0x10, 0x02, 0x00, 0x00]
    (call_rel32_effect_step_data 0x10000204c 0x210 (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x10000204c 0x210 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned204c [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op204c wide).off (op204c wide).raw := by
  change Slice image 0x204c [0xE8, 0x10, 0x02, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2051 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2051 [0xC7, 0x45, 0xB8, 0x01, 0x00, 0x00, 0x00]
    (mov_m32_imm32_effect_step_data 0x100002051 (.base 5 (.d8 0xb8)) (by decide) (by decide) (by decide) 0x1)
    (mov_m32_imm32_effect_exact_data 0x100002051 (.base 5 (.d8 0xb8)) (by decide) (by decide) (by decide) 0x1)

theorem pinned2051 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2051 wide).off (op2051 wide).raw := by
  change Slice image 0x2051 [0xC7, 0x45, 0xB8, 0x01, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2058 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2058 [0x85, 0xC0]
    (test_r32_r32_effect_step 0x100002058 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x100002058 0xc0 (by decide))

theorem pinned2058 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2058 wide).off (op2058 wide).raw := by
  change Slice image 0x2058 [0x85, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op205a [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x205a [0x0F, 0x84, 0x01, 0x01, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000205a)
      (jcc_rel32_effect_step 0x10000205a 4 0x101) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000205a)
      (jcc_rel32_effect_exact 0x10000205a 4 0x101) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned205a [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op205a wide).off (op205a wide).raw := by
  change Slice image 0x205a [0x0F, 0x84, 0x01, 0x01, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2060 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2060 [0x44, 0x8B, 0x6D, 0xBC]
    (mov_r32_m32_effect_step_data 0x100002060 0x44 (by decide) 5 (.base 5 (.d8 0xbc)) (by decide) (by decide) (by decide))
    (mov_r32_m32_effect_exact_data 0x100002060 0x44 (by decide) 5 (.base 5 (.d8 0xbc)) (by decide) (by decide) (by decide))

theorem pinned2060 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2060 wide).off (op2060 wide).raw := by
  change Slice image 0x2060 [0x44, 0x8B, 0x6D, 0xBC]
  exact sectionAt (by decide +kernel)

noncomputable def op2064 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2064 [0x41, 0xFF, 0xC5]
    (inc_r32_rex_effect_step 0x100002064 0x41 0xc5 (by decide) (by decide) (by decide))
    (inc_r32_rex_effect_exact 0x100002064 0x41 0xc5 (by decide) (by decide) (by decide))

theorem pinned2064 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2064 wide).off (op2064 wide).raw := by
  change Slice image 0x2064 [0x41, 0xFF, 0xC5]
  exact sectionAt (by decide +kernel)

noncomputable def op2067 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2067 [0x41, 0x81, 0xFD, 0x80, 0x00, 0x00, 0x00]
    (cmp_r32_imm32_rex_effect_step 0x100002067 0x41 0xfd 0x80 (by decide) (by decide) (by decide))
    (cmp_r32_imm32_rex_effect_exact 0x100002067 0x41 0xfd 0x80 (by decide) (by decide) (by decide))

theorem pinned2067 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2067 wide).off (op2067 wide).raw := by
  change Slice image 0x2067 [0x41, 0x81, 0xFD, 0x80, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op206e [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x206e [0x0F, 0x85, 0xE8, 0xFB, 0xFF, 0xFF]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000206e)
      (jcc_rel32_effect_step 0x10000206e 5 0xfffffbe8) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000206e)
      (jcc_rel32_effect_exact 0x10000206e 5 0xfffffbe8) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned206e [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op206e wide).off (op206e wide).raw := by
  change Slice image 0x206e [0x0F, 0x85, 0xE8, 0xFB, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op2074 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2074 [0xE9, 0xE8, 0x00, 0x00, 0x00]
    (jmp_rel32_effect_step_data 0x100002074 0xe8 (Nat.lt_of_lt_of_le (by decide) wide))
    (jmp_rel32_effect_exact_data 0x100002074 0xe8 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned2074 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2074 wide).off (op2074 wide).raw := by
  change Slice image 0x2074 [0xE9, 0xE8, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2079 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2079 [0x83, 0x7D, 0xD0, 0x00]
    (cmp_m32_imm8_effect_step_data 0x100002079 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide) 0x0)
    (cmp_m32_imm8_effect_exact_data 0x100002079 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide) 0x0)

theorem pinned2079 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2079 wide).off (op2079 wide).raw := by
  change Slice image 0x2079 [0x83, 0x7D, 0xD0, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op207d [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x207d [0x0F, 0x84, 0xDE, 0x00, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000207d)
      (jcc_rel32_effect_step 0x10000207d 4 0xde) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000207d)
      (jcc_rel32_effect_exact 0x10000207d 4 0xde) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned207d [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op207d wide).off (op207d wide).raw := by
  change Slice image 0x207d [0x0F, 0x84, 0xDE, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2083 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2083 [0x8B, 0x45, 0xCC]
    (mov_r32_m32_low_effect_step_data 0x100002083 0 (.base 5 (.d8 0xcc)) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x100002083 0 (.base 5 (.d8 0xcc)) (by decide) (by decide) (by decide))

theorem pinned2083 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2083 wide).off (op2083 wide).raw := by
  change Slice image 0x2083 [0x8B, 0x45, 0xCC]
  exact sectionAt (by decide +kernel)

noncomputable def op2086 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2086 [0x0B, 0x45, 0xD4]
    (or_r32_m32_effect_step_data 0x100002086 0 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide))
    (or_r32_m32_effect_exact_data 0x100002086 0 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide))

theorem pinned2086 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2086 wide).off (op2086 wide).raw := by
  change Slice image 0x2086 [0x0B, 0x45, 0xD4]
  exact sectionAt (by decide +kernel)

noncomputable def op2089 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2089 [0x41, 0xBD, 0x00, 0x00, 0x00, 0x00]
    (mov_r32_imm32_rex_effect_step 0x100002089 0x41 0xbd (by decide) (by decide) 0x0)
    (mov_r32_imm32_rex_effect_exact 0x100002089 0x41 0xbd (by decide) (by decide) 0x0)

theorem pinned2089 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2089 wide).off (op2089 wide).raw := by
  change Slice image 0x2089 [0x41, 0xBD, 0x00, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op208f [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x208f [0x0F, 0x84, 0xCF, 0x00, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000208f)
      (jcc_rel32_effect_step 0x10000208f 4 0xcf) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000208f)
      (jcc_rel32_effect_exact 0x10000208f 4 0xcf) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned208f [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op208f wide).off (op208f wide).raw := by
  change Slice image 0x208f [0x0F, 0x84, 0xCF, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2095 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2095 [0x83, 0x7D, 0xD4, 0x00]
    (cmp_m32_imm8_effect_step_data 0x100002095 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide) 0x0)
    (cmp_m32_imm8_effect_exact_data 0x100002095 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide) 0x0)

theorem pinned2095 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2095 wide).off (op2095 wide).raw := by
  change Slice image 0x2095 [0x83, 0x7D, 0xD4, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2099 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2099 [0x0F, 0x84, 0xD7, 0x00, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100002099)
      (jcc_rel32_effect_step 0x100002099 4 0xd7) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100002099)
      (jcc_rel32_effect_exact 0x100002099 4 0xd7) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned2099 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2099 wide).off (op2099 wide).raw := by
  change Slice image 0x2099 [0x0F, 0x84, 0xD7, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op209f (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x209f [0x31, 0xC0]
    (xor_r32_r32_effect_step 0x10000209f 0xc0 (by decide))
    (xor_r32_r32_effect_exact 0x10000209f 0xc0 (by decide))

theorem pinned209f (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op209f wide).off (op209f wide).raw := by
  change Slice image 0x209f [0x31, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op20a1 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x20a1 [0x48, 0x89, 0x45, 0xC0]
    (mov_m64_r64_effect_step_data 0x1000020a1 0x48 (by decide) 0 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x1000020a1 0x48 (by decide) 0 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide))

theorem pinned20a1 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op20a1 wide).off (op20a1 wide).raw := by
  change Slice image 0x20a1 [0x48, 0x89, 0x45, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op20a5 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x20a5 [0x45, 0x31, 0xE4]
    (xor_r32_r32_rex_effect_step 0x1000020a5 0x45 0xe4 (by decide) (by decide))
    (xor_r32_r32_rex_effect_exact 0x1000020a5 0x45 0xe4 (by decide) (by decide))

theorem pinned20a5 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op20a5 wide).off (op20a5 wide).raw := by
  change Slice image 0x20a5 [0x45, 0x31, 0xE4]
  exact sectionAt (by decide +kernel)

noncomputable def op20a8 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x20a8 [0x31, 0xDB]
    (xor_r32_r32_effect_step 0x1000020a8 0xdb (by decide))
    (xor_r32_r32_effect_exact 0x1000020a8 0xdb (by decide))

theorem pinned20a8 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op20a8 wide).off (op20a8 wide).raw := by
  change Slice image 0x20a8 [0x31, 0xDB]
  exact sectionAt (by decide +kernel)

noncomputable def op20aa [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x20aa [0xE8, 0x3F, 0x01, 0x00, 0x00]
    (call_rel32_effect_step_data 0x1000020aa 0x13f (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x1000020aa 0x13f (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned20aa [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op20aa wide).off (op20aa wide).raw := by
  change Slice image 0x20aa [0xE8, 0x3F, 0x01, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op20af (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x20af [0x85, 0xC0]
    (test_r32_r32_effect_step 0x1000020af 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x1000020af 0xc0 (by decide))

theorem pinned20af (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op20af wide).off (op20af wide).raw := by
  change Slice image 0x20af [0x85, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op20b1 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x20b1 [0x0F, 0x84, 0x1E, 0x01, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000020b1)
      (jcc_rel32_effect_step 0x1000020b1 4 0x11e) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000020b1)
      (jcc_rel32_effect_exact 0x1000020b1 4 0x11e) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned20b1 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op20b1 wide).off (op20b1 wide).raw := by
  change Slice image 0x20b1 [0x0F, 0x84, 0x1E, 0x01, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op20b7 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x20b7 [0x48, 0x8D, 0x3D, 0xD2, 0x25, 0x16, 0x00]
    (lea_r64_effect_step 0x1000020b7 0x48 (by decide) 7 (.rip 0x1625d2) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000020b7 0x48 (by decide) 7 (.rip 0x1625d2) (by decide) (by decide) (by decide))

theorem pinned20b7 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op20b7 wide).off (op20b7 wide).raw := by
  change Slice image 0x20b7 [0x48, 0x8D, 0x3D, 0xD2, 0x25, 0x16, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op20be (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x20be [0xBE, 0x10, 0x00, 0x00, 0x00]
    (mov_r32_imm32_effect_step 0x1000020be 0xbe (by decide) 0x10)
    (mov_r32_imm32_effect_exact 0x1000020be 0xbe (by decide) 0x10)

theorem pinned20be (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op20be wide).off (op20be wide).raw := by
  change Slice image 0x20be [0xBE, 0x10, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op20c3 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x20c3 [0x48, 0x8D, 0x55, 0xB0]
    (lea_r64_effect_step 0x1000020c3 0x48 (by decide) 2 (.base 5 (.d8 0xb0)) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000020c3 0x48 (by decide) 2 (.base 5 (.d8 0xb0)) (by decide) (by decide) (by decide))

theorem pinned20c3 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op20c3 wide).off (op20c3 wide).raw := by
  change Slice image 0x20c3 [0x48, 0x8D, 0x55, 0xB0]
  exact sectionAt (by decide +kernel)

noncomputable def op20c7 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x20c7 [0xE8, 0xD2, 0x01, 0x00, 0x00]
    (call_rel32_effect_step_data 0x1000020c7 0x1d2 (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x1000020c7 0x1d2 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned20c7 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op20c7 wide).off (op20c7 wide).raw := by
  change Slice image 0x20c7 [0xE8, 0xD2, 0x01, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op20cc (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x20cc [0x85, 0xC0]
    (test_r32_r32_effect_step 0x1000020cc 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x1000020cc 0xc0 (by decide))

theorem pinned20cc (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op20cc wide).off (op20cc wide).raw := by
  change Slice image 0x20cc [0x85, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op20ce [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x20ce [0x0F, 0x84, 0x01, 0x01, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000020ce)
      (jcc_rel32_effect_step 0x1000020ce 4 0x101) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000020ce)
      (jcc_rel32_effect_exact 0x1000020ce 4 0x101) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned20ce [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op20ce wide).off (op20ce wide).raw := by
  change Slice image 0x20ce [0x0F, 0x84, 0x01, 0x01, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op20d4 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x20d4 [0x44, 0x8B, 0x6D, 0xB0]
    (mov_r32_m32_effect_step_data 0x1000020d4 0x44 (by decide) 5 (.base 5 (.d8 0xb0)) (by decide) (by decide) (by decide))
    (mov_r32_m32_effect_exact_data 0x1000020d4 0x44 (by decide) 5 (.base 5 (.d8 0xb0)) (by decide) (by decide) (by decide))

theorem pinned20d4 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op20d4 wide).off (op20d4 wide).raw := by
  change Slice image 0x20d4 [0x44, 0x8B, 0x6D, 0xB0]
  exact sectionAt (by decide +kernel)

noncomputable def op20d8 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x20d8 [0xB8, 0x00, 0x00, 0x40, 0x00]
    (mov_r32_imm32_effect_step 0x1000020d8 0xb8 (by decide) 0x400000)
    (mov_r32_imm32_effect_exact 0x1000020d8 0xb8 (by decide) 0x400000)

theorem pinned20d8 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op20d8 wide).off (op20d8 wide).raw := by
  change Slice image 0x20d8 [0xB8, 0x00, 0x00, 0x40, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op20dd (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x20dd [0x29, 0xD8]
    (sub_r32_r32_effect_step 0x1000020dd 0xd8 (by decide))
    (sub_r32_r32_effect_exact 0x1000020dd 0xd8 (by decide))

theorem pinned20dd (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op20dd wide).off (op20dd wide).raw := by
  change Slice image 0x20dd [0x29, 0xD8]
  exact sectionAt (by decide +kernel)

noncomputable def op20df (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x20df [0x41, 0x39, 0xC5]
    (cmp_r32_r32_rex_effect_step 0x1000020df 0x41 0xc5 (by decide) (by decide))
    (cmp_r32_r32_rex_effect_exact 0x1000020df 0x41 0xc5 (by decide) (by decide))

theorem pinned20df (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op20df wide).off (op20df wide).raw := by
  change Slice image 0x20df [0x41, 0x39, 0xC5]
  exact sectionAt (by decide +kernel)

noncomputable def op20e2 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x20e2 [0x0F, 0x87, 0xED, 0x00, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000020e2)
      (jcc_rel32_effect_step 0x1000020e2 7 0xed) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000020e2)
      (jcc_rel32_effect_exact 0x1000020e2 7 0xed) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned20e2 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op20e2 wide).off (op20e2 wide).raw := by
  change Slice image 0x20e2 [0x0F, 0x87, 0xED, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op20e8 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x20e8 [0x4D, 0x85, 0xED]
    (test_r64_r64_effect_step 0x1000020e8 0x4d 0xed (by decide) (by decide))
    (test_r64_r64_effect_exact 0x1000020e8 0x4d 0xed (by decide) (by decide))

theorem pinned20e8 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op20e8 wide).off (op20e8 wide).raw := by
  change Slice image 0x20e8 [0x4D, 0x85, 0xED]
  exact sectionAt (by decide +kernel)

noncomputable def op20eb [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x20eb [0x0F, 0x84, 0xC8, 0x00, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000020eb)
      (jcc_rel32_effect_step 0x1000020eb 4 0xc8) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000020eb)
      (jcc_rel32_effect_exact 0x1000020eb 4 0xc8) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned20eb [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op20eb wide).off (op20eb wide).raw := by
  change Slice image 0x20eb [0x0F, 0x84, 0xC8, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op20f1 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x20f1 [0xE8, 0x4F, 0x02, 0x00, 0x00]
    (call_rel32_effect_step_data 0x1000020f1 0x24f (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x1000020f1 0x24f (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned20f1 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op20f1 wide).off (op20f1 wide).raw := by
  change Slice image 0x20f1 [0xE8, 0x4F, 0x02, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op20f6 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x20f6 [0x85, 0xC0]
    (test_r32_r32_effect_step 0x1000020f6 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x1000020f6 0xc0 (by decide))

theorem pinned20f6 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op20f6 wide).off (op20f6 wide).raw := by
  change Slice image 0x20f6 [0x85, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op20f8 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x20f8 [0x0F, 0x88, 0xD7, 0x00, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000020f8)
      (jcc_rel32_effect_step 0x1000020f8 8 0xd7) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000020f8)
      (jcc_rel32_effect_exact 0x1000020f8 8 0xd7) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned20f8 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op20f8 wide).off (op20f8 wide).raw := by
  change Slice image 0x20f8 [0x0F, 0x88, 0xD7, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op20fe [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x20fe [0x89, 0x5D, 0xBC]
    (mov_m32_r32_low_effect_step_data 0x1000020fe 3 (.base 5 (.d8 0xbc)) (by decide) (by decide) (by decide))
    (mov_m32_r32_low_effect_exact_data 0x1000020fe 3 (.base 5 (.d8 0xbc)) (by decide) (by decide) (by decide))

theorem pinned20fe [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op20fe wide).off (op20fe wide).raw := by
  change Slice image 0x20fe [0x89, 0x5D, 0xBC]
  exact sectionAt (by decide +kernel)

noncomputable def op2101 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2101 [0x41, 0x89, 0xDE]
    (mov_r32_r32_rex_effect_step 0x100002101 0x41 0xde (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x100002101 0x41 0xde (by decide) (by decide))

theorem pinned2101 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2101 wide).off (op2101 wide).raw := by
  change Slice image 0x2101 [0x41, 0x89, 0xDE]
  exact sectionAt (by decide +kernel)

noncomputable def op2104 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2104 [0x4C, 0x03, 0x75, 0xA8]
    (add_r64_m64_effect_step_data 0x100002104 0x4c (by decide) 6 (.base 5 (.d8 0xa8)) (by decide) (by decide) (by decide))
    (add_r64_m64_effect_exact_data 0x100002104 0x4c (by decide) 6 (.base 5 (.d8 0xa8)) (by decide) (by decide) (by decide))

theorem pinned2104 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2104 wide).off (op2104 wide).raw := by
  change Slice image 0x2104 [0x4C, 0x03, 0x75, 0xA8]
  exact sectionAt (by decide +kernel)

noncomputable def op2108 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2108 [0x4D, 0x8D, 0x7D, 0xFF]
    (lea_r64_effect_step 0x100002108 0x4d (by decide) 7 (.base 13 (.d8 0xff)) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100002108 0x4d (by decide) 7 (.base 13 (.d8 0xff)) (by decide) (by decide) (by decide))

theorem pinned2108 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2108 wide).off (op2108 wide).raw := by
  change Slice image 0x2108 [0x4D, 0x8D, 0x7D, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op210c (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x210c [0x31, 0xDB]
    (xor_r32_r32_effect_step 0x10000210c 0xdb (by decide))
    (xor_r32_r32_effect_exact 0x10000210c 0xdb (by decide))

theorem pinned210c (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op210c wide).off (op210c wide).raw := by
  change Slice image 0x210c [0x31, 0xDB]
  exact sectionAt (by decide +kernel)

noncomputable def op210e [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x210e [0x41, 0x88, 0x04, 0x1E]
    (mov_m8_r8_rex_effect_step_data 0x10000210e 0x41 (by decide) 0 (.sib 14 (some 3) 0 .none) (by decide) (by decide) (by decide))
    (mov_m8_r8_rex_effect_exact_data 0x10000210e 0x41 (by decide) 0 (.sib 14 (some 3) 0 .none) (by decide) (by decide) (by decide))

theorem pinned210e [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op210e wide).off (op210e wide).raw := by
  change Slice image 0x210e [0x41, 0x88, 0x04, 0x1E]
  exact sectionAt (by decide +kernel)

noncomputable def op2112 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2112 [0x49, 0x39, 0xDF]
    (cmp_r64_r64_effect_step 0x100002112 0x49 0xdf (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x100002112 0x49 0xdf (by decide) (by decide))

theorem pinned2112 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2112 wide).off (op2112 wide).raw := by
  change Slice image 0x2112 [0x49, 0x39, 0xDF]
  exact sectionAt (by decide +kernel)

noncomputable def op2115 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2115 [0x74, 0x15]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100002115)
      (jcc_rel8_effect_step 0x100002115 4 0x15) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100002115)
      (jcc_rel8_effect_exact 0x100002115 4 0x15) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned2115 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2115 wide).off (op2115 wide).raw := by
  change Slice image 0x2115 [0x74, 0x15]
  exact sectionAt (by decide +kernel)

noncomputable def op2117 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2117 [0xE8, 0x29, 0x02, 0x00, 0x00]
    (call_rel32_effect_step_data 0x100002117 0x229 (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x100002117 0x229 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned2117 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2117 wide).off (op2117 wide).raw := by
  change Slice image 0x2117 [0xE8, 0x29, 0x02, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op211c (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x211c [0x48, 0xFF, 0xC3]
    (inc_r64_effect_step 0x10000211c 0x48 0xc3 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x10000211c 0x48 0xc3 (by decide) (by decide) (by decide))

theorem pinned211c (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op211c wide).off (op211c wide).raw := by
  change Slice image 0x211c [0x48, 0xFF, 0xC3]
  exact sectionAt (by decide +kernel)

noncomputable def op211f (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x211f [0x85, 0xC0]
    (test_r32_r32_effect_step 0x10000211f 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x10000211f 0xc0 (by decide))

theorem pinned211f (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op211f wide).off (op211f wide).raw := by
  change Slice image 0x211f [0x85, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op2121 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2121 [0x79, 0xEB]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100002121)
      (jcc_rel8_effect_step 0x100002121 9 0xeb) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100002121)
      (jcc_rel8_effect_exact 0x100002121 9 0xeb) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned2121 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2121 wide).off (op2121 wide).raw := by
  change Slice image 0x2121 [0x79, 0xEB]
  exact sectionAt (by decide +kernel)

noncomputable def op2123 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2123 [0x4C, 0x39, 0xEB]
    (cmp_r64_r64_effect_step 0x100002123 0x4c 0xeb (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x100002123 0x4c 0xeb (by decide) (by decide))

theorem pinned2123 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2123 wide).off (op2123 wide).raw := by
  change Slice image 0x2123 [0x4C, 0x39, 0xEB]
  exact sectionAt (by decide +kernel)

noncomputable def op2126 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2126 [0x0F, 0x82, 0xA9, 0x00, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100002126)
      (jcc_rel32_effect_step 0x100002126 2 0xa9) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100002126)
      (jcc_rel32_effect_exact 0x100002126 2 0xa9) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned2126 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2126 wide).off (op2126 wide).raw := by
  change Slice image 0x2126 [0x0F, 0x82, 0xA9, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op212c [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x212c [0xE8, 0x14, 0x02, 0x00, 0x00]
    (call_rel32_effect_step_data 0x10000212c 0x214 (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x10000212c 0x214 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned212c [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op212c wide).off (op212c wide).raw := by
  change Slice image 0x212c [0xE8, 0x14, 0x02, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2131 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2131 [0x83, 0xF8, 0x0D]
    (cmp_r32_imm8_effect_step 0x100002131 0xf8 0xd (by decide) (by decide))
    (cmp_r32_imm8_effect_exact 0x100002131 0xf8 0xd (by decide) (by decide))

theorem pinned2131 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2131 wide).off (op2131 wide).raw := by
  change Slice image 0x2131 [0x83, 0xF8, 0x0D]
  exact sectionAt (by decide +kernel)

noncomputable def op2134 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2134 [0x0F, 0x85, 0x9B, 0x00, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100002134)
      (jcc_rel32_effect_step 0x100002134 5 0x9b) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100002134)
      (jcc_rel32_effect_exact 0x100002134 5 0x9b) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned2134 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2134 wide).off (op2134 wide).raw := by
  change Slice image 0x2134 [0x0F, 0x85, 0x9B, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op213a [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x213a [0xE8, 0x06, 0x02, 0x00, 0x00]
    (call_rel32_effect_step_data 0x10000213a 0x206 (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x10000213a 0x206 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned213a [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op213a wide).off (op213a wide).raw := by
  change Slice image 0x213a [0xE8, 0x06, 0x02, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op213f (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x213f [0x83, 0xF8, 0x0A]
    (cmp_r32_imm8_effect_step 0x10000213f 0xf8 0xa (by decide) (by decide))
    (cmp_r32_imm8_effect_exact 0x10000213f 0xf8 0xa (by decide) (by decide))

theorem pinned213f (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op213f wide).off (op213f wide).raw := by
  change Slice image 0x213f [0x83, 0xF8, 0x0A]
  exact sectionAt (by decide +kernel)

noncomputable def op2142 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2142 [0x0F, 0x85, 0x8D, 0x00, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100002142)
      (jcc_rel32_effect_step 0x100002142 5 0x8d) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100002142)
      (jcc_rel32_effect_exact 0x100002142 5 0x8d) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned2142 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2142 wide).off (op2142 wide).raw := by
  change Slice image 0x2142 [0x0F, 0x85, 0x8D, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2148 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2148 [0x44, 0x03, 0x6D, 0xBC]
    (add_r32_m32_rex_effect_step_data 0x100002148 0x44 (by decide) 5 (.base 5 (.d8 0xbc)) (by decide) (by decide) (by decide))
    (add_r32_m32_rex_effect_exact_data 0x100002148 0x44 (by decide) 5 (.base 5 (.d8 0xbc)) (by decide) (by decide) (by decide))

theorem pinned2148 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2148 wide).off (op2148 wide).raw := by
  change Slice image 0x2148 [0x44, 0x03, 0x6D, 0xBC]
  exact sectionAt (by decide +kernel)

noncomputable def op214c (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x214c [0x41, 0xFF, 0xC4]
    (inc_r32_rex_effect_step 0x10000214c 0x41 0xc4 (by decide) (by decide) (by decide))
    (inc_r32_rex_effect_exact 0x10000214c 0x41 0xc4 (by decide) (by decide) (by decide))

theorem pinned214c (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op214c wide).off (op214c wide).raw := by
  change Slice image 0x214c [0x41, 0xFF, 0xC4]
  exact sectionAt (by decide +kernel)

noncomputable def op214f (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x214f [0x44, 0x89, 0xEB]
    (mov_r32_r32_rex_effect_step 0x10000214f 0x44 0xeb (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x10000214f 0x44 0xeb (by decide) (by decide))

theorem pinned214f (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op214f wide).off (op214f wide).raw := by
  change Slice image 0x214f [0x44, 0x89, 0xEB]
  exact sectionAt (by decide +kernel)

noncomputable def op2152 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2152 [0x41, 0x81, 0xFC, 0x00, 0x20, 0x00, 0x00]
    (cmp_r32_imm32_rex_effect_step 0x100002152 0x41 0xfc 0x2000 (by decide) (by decide) (by decide))
    (cmp_r32_imm32_rex_effect_exact 0x100002152 0x41 0xfc 0x2000 (by decide) (by decide) (by decide))

theorem pinned2152 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2152 wide).off (op2152 wide).raw := by
  change Slice image 0x2152 [0x41, 0x81, 0xFC, 0x00, 0x20, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2159 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2159 [0x0F, 0x85, 0x4B, 0xFF, 0xFF, 0xFF]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100002159)
      (jcc_rel32_effect_step 0x100002159 5 0xffffff4b) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100002159)
      (jcc_rel32_effect_exact 0x100002159 5 0xffffff4b) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned2159 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2159 wide).off (op2159 wide).raw := by
  change Slice image 0x2159 [0x0F, 0x85, 0x4B, 0xFF, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op215f [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x215f [0xEB, 0x54]
    (jmp_rel8_effect_step_data 0x10000215f 0x54 (Nat.lt_of_lt_of_le (by decide) wide))
    (jmp_rel8_effect_exact_data 0x10000215f 0x54 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned215f [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op215f wide).off (op215f wide).raw := by
  change Slice image 0x215f [0xEB, 0x54]
  exact sectionAt (by decide +kernel)

noncomputable def op2161 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2161 [0x45, 0x31, 0xED]
    (xor_r32_r32_rex_effect_step 0x100002161 0x45 0xed (by decide) (by decide))
    (xor_r32_r32_rex_effect_exact 0x100002161 0x45 0xed (by decide) (by decide))

theorem pinned2161 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2161 wide).off (op2161 wide).raw := by
  change Slice image 0x2161 [0x45, 0x31, 0xED]
  exact sectionAt (by decide +kernel)

noncomputable def op2164 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2164 [0x44, 0x89, 0xE8]
    (mov_r32_r32_rex_effect_step 0x100002164 0x44 0xe8 (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x100002164 0x44 0xe8 (by decide) (by decide))

theorem pinned2164 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2164 wide).off (op2164 wide).raw := by
  change Slice image 0x2164 [0x44, 0x89, 0xE8]
  exact sectionAt (by decide +kernel)

noncomputable def op2167 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2167 [0x48, 0x83, 0xC4, 0x38]
    (add_r64_imm8_effect_step 0x100002167 0x48 0xc4 0x38 (by decide) (by decide) (by decide))
    (add_r64_imm8_effect_exact 0x100002167 0x48 0xc4 0x38 (by decide) (by decide) (by decide))

theorem pinned2167 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2167 wide).off (op2167 wide).raw := by
  change Slice image 0x2167 [0x48, 0x83, 0xC4, 0x38]
  exact sectionAt (by decide +kernel)

noncomputable def op216b [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x216b [0x5B]
    (pop_r64_effect_step_data 0x10000216b 0x5b (by decide) (by decide))
    (pop_r64_effect_exact_data 0x10000216b 0x5b (by decide))

theorem pinned216b [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op216b wide).off (op216b wide).raw := by
  change Slice image 0x216b [0x5B]
  exact sectionAt (by decide +kernel)

noncomputable def op216c [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x216c [0x41, 0x5C]
    (pop_r64_rex_effect_step_data 0x10000216c 0x41 0x5c (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x10000216c 0x41 0x5c (by decide) (by decide))

theorem pinned216c [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op216c wide).off (op216c wide).raw := by
  change Slice image 0x216c [0x41, 0x5C]
  exact sectionAt (by decide +kernel)

noncomputable def op216e [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x216e [0x41, 0x5D]
    (pop_r64_rex_effect_step_data 0x10000216e 0x41 0x5d (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x10000216e 0x41 0x5d (by decide) (by decide))

theorem pinned216e [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op216e wide).off (op216e wide).raw := by
  change Slice image 0x216e [0x41, 0x5D]
  exact sectionAt (by decide +kernel)

noncomputable def op2170 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2170 [0x41, 0x5E]
    (pop_r64_rex_effect_step_data 0x100002170 0x41 0x5e (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x100002170 0x41 0x5e (by decide) (by decide))

theorem pinned2170 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2170 wide).off (op2170 wide).raw := by
  change Slice image 0x2170 [0x41, 0x5E]
  exact sectionAt (by decide +kernel)

noncomputable def op2172 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2172 [0x41, 0x5F]
    (pop_r64_rex_effect_step_data 0x100002172 0x41 0x5f (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x100002172 0x41 0x5f (by decide) (by decide))

theorem pinned2172 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2172 wide).off (op2172 wide).raw := by
  change Slice image 0x2172 [0x41, 0x5F]
  exact sectionAt (by decide +kernel)

noncomputable def op2174 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2174 [0x5D]
    (pop_r64_effect_step_data 0x100002174 0x5d (by decide) (by decide))
    (pop_r64_effect_exact_data 0x100002174 0x5d (by decide))

theorem pinned2174 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2174 wide).off (op2174 wide).raw := by
  change Slice image 0x2174 [0x5D]
  exact sectionAt (by decide +kernel)

noncomputable def op2175 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2175 [0xC3]
    (ret_effect_step_data 0x100002175)
    (ret_effect_exact_data 0x100002175)

theorem pinned2175 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2175 wide).off (op2175 wide).raw := by
  change Slice image 0x2175 [0xC3]
  exact sectionAt (by decide +kernel)

noncomputable def op2176 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2176 [0x83, 0x7D, 0xC0, 0x00]
    (cmp_m32_imm8_effect_step_data 0x100002176 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide) 0x0)
    (cmp_m32_imm8_effect_exact_data 0x100002176 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide) 0x0)

theorem pinned2176 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2176 wide).off (op2176 wide).raw := by
  change Slice image 0x2176 [0x83, 0x7D, 0xC0, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op217a [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x217a [0x74, 0x39]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000217a)
      (jcc_rel8_effect_step 0x10000217a 4 0x39) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000217a)
      (jcc_rel8_effect_exact 0x10000217a 4 0x39) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned217a [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op217a wide).off (op217a wide).raw := by
  change Slice image 0x217a [0x74, 0x39]
  exact sectionAt (by decide +kernel)

noncomputable def op217c [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x217c [0xE8, 0xC4, 0x01, 0x00, 0x00]
    (call_rel32_effect_step_data 0x10000217c 0x1c4 (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x10000217c 0x1c4 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned217c [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op217c wide).off (op217c wide).raw := by
  change Slice image 0x217c [0xE8, 0xC4, 0x01, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2181 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2181 [0x45, 0x31, 0xED]
    (xor_r32_r32_rex_effect_step 0x100002181 0x45 0xed (by decide) (by decide))
    (xor_r32_r32_rex_effect_exact 0x100002181 0x45 0xed (by decide) (by decide))

theorem pinned2181 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2181 wide).off (op2181 wide).raw := by
  change Slice image 0x2181 [0x45, 0x31, 0xED]
  exact sectionAt (by decide +kernel)

noncomputable def op2184 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2184 [0x85, 0xC0]
    (test_r32_r32_effect_step 0x100002184 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x100002184 0xc0 (by decide))

theorem pinned2184 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2184 wide).off (op2184 wide).raw := by
  change Slice image 0x2184 [0x85, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op2186 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2186 [0x78, 0xDC]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100002186)
      (jcc_rel8_effect_step 0x100002186 8 0xdc) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100002186)
      (jcc_rel8_effect_exact 0x100002186 8 0xdc) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned2186 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2186 wide).off (op2186 wide).raw := by
  change Slice image 0x2186 [0x78, 0xDC]
  exact sectionAt (by decide +kernel)

noncomputable def op2188 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2188 [0x8B, 0x5D, 0xC0]
    (mov_r32_m32_low_effect_step_data 0x100002188 3 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x100002188 3 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide))

theorem pinned2188 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2188 wide).off (op2188 wide).raw := by
  change Slice image 0x2188 [0x8B, 0x5D, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op218b (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x218b [0xB9, 0x01, 0x00, 0x00, 0x00]
    (mov_r32_imm32_effect_step 0x10000218b 0xb9 (by decide) 0x1)
    (mov_r32_imm32_effect_exact 0x10000218b 0xb9 (by decide) 0x1)

theorem pinned218b (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op218b wide).off (op218b wide).raw := by
  change Slice image 0x218b [0xB9, 0x01, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2190 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2190 [0x49, 0x89, 0xCE]
    (mov_r64_r64_effect_step 0x100002190 0x49 0xce (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100002190 0x49 0xce (by decide) (by decide))

theorem pinned2190 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2190 wide).off (op2190 wide).raw := by
  change Slice image 0x2190 [0x49, 0x89, 0xCE]
  exact sectionAt (by decide +kernel)

noncomputable def op2193 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2193 [0x48, 0x8B, 0x4D, 0xA8]
    (mov_r64_m64_effect_step_data 0x100002193 0x48 (by decide) 1 (.base 5 (.d8 0xa8)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x100002193 0x48 (by decide) 1 (.base 5 (.d8 0xa8)) (by decide) (by decide) (by decide))

theorem pinned2193 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2193 wide).off (op2193 wide).raw := by
  change Slice image 0x2193 [0x48, 0x8B, 0x4D, 0xA8]
  exact sectionAt (by decide +kernel)

noncomputable def op2197 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2197 [0x42, 0x88, 0x44, 0x31, 0xFF]
    (mov_m8_r8_rex_effect_step_data 0x100002197 0x42 (by decide) 0 (.sib 1 (some 14) 0 (.d8 0xff)) (by decide) (by decide) (by decide))
    (mov_m8_r8_rex_effect_exact_data 0x100002197 0x42 (by decide) 0 (.sib 1 (some 14) 0 (.d8 0xff)) (by decide) (by decide) (by decide))

theorem pinned2197 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2197 wide).off (op2197 wide).raw := by
  change Slice image 0x2197 [0x42, 0x88, 0x44, 0x31, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op219c (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x219c [0x4C, 0x39, 0xF3]
    (cmp_r64_r64_effect_step 0x10000219c 0x4c 0xf3 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x10000219c 0x4c 0xf3 (by decide) (by decide))

theorem pinned219c (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op219c wide).off (op219c wide).raw := by
  change Slice image 0x219c [0x4C, 0x39, 0xF3]
  exact sectionAt (by decide +kernel)

noncomputable def op219f [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x219f [0x74, 0x0D]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000219f)
      (jcc_rel8_effect_step 0x10000219f 4 0xd) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000219f)
      (jcc_rel8_effect_exact 0x10000219f 4 0xd) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned219f [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op219f wide).off (op219f wide).raw := by
  change Slice image 0x219f [0x74, 0x0D]
  exact sectionAt (by decide +kernel)

noncomputable def op21a1 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x21a1 [0xE8, 0x9F, 0x01, 0x00, 0x00]
    (call_rel32_effect_step_data 0x1000021a1 0x19f (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x1000021a1 0x19f (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned21a1 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op21a1 wide).off (op21a1 wide).raw := by
  change Slice image 0x21a1 [0xE8, 0x9F, 0x01, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op21a6 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x21a6 [0x49, 0x8D, 0x4E, 0x01]
    (lea_r64_effect_step 0x1000021a6 0x49 (by decide) 1 (.base 14 (.d8 0x1)) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000021a6 0x49 (by decide) 1 (.base 14 (.d8 0x1)) (by decide) (by decide) (by decide))

theorem pinned21a6 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op21a6 wide).off (op21a6 wide).raw := by
  change Slice image 0x21a6 [0x49, 0x8D, 0x4E, 0x01]
  exact sectionAt (by decide +kernel)

noncomputable def op21aa (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x21aa [0x85, 0xC0]
    (test_r32_r32_effect_step 0x1000021aa 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x1000021aa 0xc0 (by decide))

theorem pinned21aa (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op21aa wide).off (op21aa wide).raw := by
  change Slice image 0x21aa [0x85, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op21ac [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x21ac [0x79, 0xE2]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000021ac)
      (jcc_rel8_effect_step 0x1000021ac 9 0xe2) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000021ac)
      (jcc_rel8_effect_exact 0x1000021ac 9 0xe2) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned21ac [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op21ac wide).off (op21ac wide).raw := by
  change Slice image 0x21ac [0x79, 0xE2]
  exact sectionAt (by decide +kernel)

noncomputable def op21ae (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x21ae [0x49, 0x39, 0xDE]
    (cmp_r64_r64_effect_step 0x1000021ae 0x49 0xde (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x1000021ae 0x49 0xde (by decide) (by decide))

theorem pinned21ae (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op21ae wide).off (op21ae wide).raw := by
  change Slice image 0x21ae [0x49, 0x39, 0xDE]
  exact sectionAt (by decide +kernel)

noncomputable def op21b1 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x21b1 [0x72, 0xB1]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000021b1)
      (jcc_rel8_effect_step 0x1000021b1 2 0xb1) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000021b1)
      (jcc_rel8_effect_exact 0x1000021b1 2 0xb1) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned21b1 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op21b1 wide).off (op21b1 wide).raw := by
  change Slice image 0x21b1 [0x72, 0xB1]
  exact sectionAt (by decide +kernel)

noncomputable def op21b3 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x21b3 [0xEB, 0x20]
    (jmp_rel8_effect_step_data 0x1000021b3 0x20 (Nat.lt_of_lt_of_le (by decide) wide))
    (jmp_rel8_effect_exact_data 0x1000021b3 0x20 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned21b3 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op21b3 wide).off (op21b3 wide).raw := by
  change Slice image 0x21b3 [0xEB, 0x20]
  exact sectionAt (by decide +kernel)

noncomputable def op21b5 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x21b5 [0x31, 0xC0]
    (xor_r32_r32_effect_step 0x1000021b5 0xc0 (by decide))
    (xor_r32_r32_effect_exact 0x1000021b5 0xc0 (by decide))

theorem pinned21b5 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op21b5 wide).off (op21b5 wide).raw := by
  change Slice image 0x21b5 [0x31, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op21b7 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x21b7 [0xEB, 0x18]
    (jmp_rel8_effect_step_data 0x1000021b7 0x18 (Nat.lt_of_lt_of_le (by decide) wide))
    (jmp_rel8_effect_exact_data 0x1000021b7 0x18 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned21b7 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op21b7 wide).off (op21b7 wide).raw := by
  change Slice image 0x21b7 [0xEB, 0x18]
  exact sectionAt (by decide +kernel)

noncomputable def op21b9 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x21b9 [0xE8, 0x30, 0x00, 0x00, 0x00]
    (call_rel32_effect_step_data 0x1000021b9 0x30 (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x1000021b9 0x30 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned21b9 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op21b9 wide).off (op21b9 wide).raw := by
  change Slice image 0x21b9 [0xE8, 0x30, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op21be (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x21be [0x31, 0xC9]
    (xor_r32_r32_effect_step 0x1000021be 0xc9 (by decide))
    (xor_r32_r32_effect_exact 0x1000021be 0xc9 (by decide))

theorem pinned21be (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op21be wide).off (op21be wide).raw := by
  change Slice image 0x21be [0x31, 0xC9]
  exact sectionAt (by decide +kernel)

noncomputable def op21c0 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x21c0 [0x80, 0x3D, 0xC9, 0x24, 0x16, 0x00, 0x00]
    (cmp_m8_imm8_effect_step_data 0x1000021c0 (.rip 0x1624c9) (by decide) (by decide) (by decide) 0x0)
    (cmp_m8_imm8_effect_exact_data 0x1000021c0 (.rip 0x1624c9) (by decide) (by decide) (by decide) 0x0)

theorem pinned21c0 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op21c0 wide).off (op21c0 wide).raw := by
  change Slice image 0x21c0 [0x80, 0x3D, 0xC9, 0x24, 0x16, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op21c7 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x21c7 [0x0F, 0x45, 0xD9]
    (StepEffect.atFlags fun c => (cmov_r32_r32_effect_step 0x1000021c7 5 0xd9 (by decide) c))
    (StepExact.atFlags fun c => (cmov_r32_r32_effect_exact 0x1000021c7 5 0xd9 (by decide) c))

theorem pinned21c7 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op21c7 wide).off (op21c7 wide).raw := by
  change Slice image 0x21c7 [0x0F, 0x45, 0xD9]
  exact sectionAt (by decide +kernel)

noncomputable def op21ca (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x21ca [0x85, 0xC0]
    (test_r32_r32_effect_step 0x1000021ca 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x1000021ca 0xc0 (by decide))

theorem pinned21ca (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op21ca wide).off (op21ca wide).raw := by
  change Slice image 0x21ca [0x85, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op21cc (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x21cc [0x0F, 0x44, 0xD8]
    (StepEffect.atFlags fun c => (cmov_r32_r32_effect_step 0x1000021cc 4 0xd8 (by decide) c))
    (StepExact.atFlags fun c => (cmov_r32_r32_effect_exact 0x1000021cc 4 0xd8 (by decide) c))

theorem pinned21cc (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op21cc wide).off (op21cc wide).raw := by
  change Slice image 0x21cc [0x0F, 0x44, 0xD8]
  exact sectionAt (by decide +kernel)

noncomputable def op21cf (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x21cf [0x89, 0xD8]
    (mov_r32_r32_effect_step 0x1000021cf 0xd8 (by decide))
    (mov_r32_r32_effect_exact 0x1000021cf 0xd8 (by decide))

theorem pinned21cf (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op21cf wide).off (op21cf wide).raw := by
  change Slice image 0x21cf [0x89, 0xD8]
  exact sectionAt (by decide +kernel)

noncomputable def op21d1 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x21d1 [0x48, 0x89, 0x45, 0xC0]
    (mov_m64_r64_effect_step_data 0x1000021d1 0x48 (by decide) 0 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x1000021d1 0x48 (by decide) 0 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide))

theorem pinned21d1 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op21d1 wide).off (op21d1 wide).raw := by
  change Slice image 0x21d1 [0x48, 0x89, 0x45, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op21d5 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x21d5 [0x8B, 0x05, 0xA1, 0x24, 0x16, 0x00]
    (mov_r32_m32_low_effect_step_data 0x1000021d5 0 (.rip 0x1624a1) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x1000021d5 0 (.rip 0x1624a1) (by decide) (by decide) (by decide))

theorem pinned21d5 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op21d5 wide).off (op21d5 wide).raw := by
  change Slice image 0x21d5 [0x8B, 0x05, 0xA1, 0x24, 0x16, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op21db (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x21db [0x45, 0x31, 0xED]
    (xor_r32_r32_rex_effect_step 0x1000021db 0x45 0xed (by decide) (by decide))
    (xor_r32_r32_rex_effect_exact 0x1000021db 0x45 0xed (by decide) (by decide))

theorem pinned21db (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op21db wide).off (op21db wide).raw := by
  change Slice image 0x21db [0x45, 0x31, 0xED]
  exact sectionAt (by decide +kernel)

noncomputable def op21de [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x21de [0x3B, 0x05, 0x9C, 0x24, 0x16, 0x00]
    (cmp_r32_m32_effect_step_data 0x1000021de 0 (.rip 0x16249c) (by decide) (by decide) (by decide))
    (cmp_r32_m32_effect_exact_data 0x1000021de 0 (.rip 0x16249c) (by decide) (by decide) (by decide))

theorem pinned21de [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op21de wide).off (op21de wide).raw := by
  change Slice image 0x21de [0x3B, 0x05, 0x9C, 0x24, 0x16, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op21e4 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x21e4 [0x44, 0x0F, 0x44, 0x6D, 0xC0]
    (StepEffect.atFlags fun c => (cmov_r32_m32_rex_effect_step_data 0x1000021e4 4 0x44 (by decide) 5 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide) c))
    (StepExact.atFlags fun c => (cmov_r32_m32_rex_effect_exact_data 0x1000021e4 4 0x44 (by decide) 5 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide) c))

theorem pinned21e4 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op21e4 wide).off (op21e4 wide).raw := by
  change Slice image 0x21e4 [0x44, 0x0F, 0x44, 0x6D, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op21e9 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x21e9 [0xE9, 0x76, 0xFF, 0xFF, 0xFF]
    (jmp_rel32_effect_step_data 0x1000021e9 0xffffff76 (Nat.lt_of_lt_of_le (by decide) wide))
    (jmp_rel32_effect_exact_data 0x1000021e9 0xffffff76 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned21e9 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op21e9 wide).off (op21e9 wide).raw := by
  change Slice image 0x21e9 [0xE9, 0x76, 0xFF, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op21ee [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x21ee [0x55]
    (push_r64_effect_step_data 0x1000021ee 0x55 (by decide))
    (push_r64_effect_exact_data 0x1000021ee 0x55 (by decide))

theorem pinned21ee [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op21ee wide).off (op21ee wide).raw := by
  change Slice image 0x21ee [0x55]
  exact sectionAt (by decide +kernel)

noncomputable def op21ef (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x21ef [0x48, 0x89, 0xE5]
    (mov_r64_r64_effect_step 0x1000021ef 0x48 0xe5 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000021ef 0x48 0xe5 (by decide) (by decide))

theorem pinned21ef (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op21ef wide).off (op21ef wide).raw := by
  change Slice image 0x21ef [0x48, 0x89, 0xE5]
  exact sectionAt (by decide +kernel)

noncomputable def op21f2 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x21f2 [0x41, 0x57]
    (push_r64_rex_effect_step_data 0x1000021f2 0x41 0x57 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x1000021f2 0x41 0x57 (by decide) (by decide))

theorem pinned21f2 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op21f2 wide).off (op21f2 wide).raw := by
  change Slice image 0x21f2 [0x41, 0x57]
  exact sectionAt (by decide +kernel)

noncomputable def op21f4 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x21f4 [0x41, 0x56]
    (push_r64_rex_effect_step_data 0x1000021f4 0x41 0x56 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x1000021f4 0x41 0x56 (by decide) (by decide))

theorem pinned21f4 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op21f4 wide).off (op21f4 wide).raw := by
  change Slice image 0x21f4 [0x41, 0x56]
  exact sectionAt (by decide +kernel)

noncomputable def op21f6 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x21f6 [0x53]
    (push_r64_effect_step_data 0x1000021f6 0x53 (by decide))
    (push_r64_effect_exact_data 0x1000021f6 0x53 (by decide))

theorem pinned21f6 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op21f6 wide).off (op21f6 wide).raw := by
  change Slice image 0x21f6 [0x53]
  exact sectionAt (by decide +kernel)

noncomputable def op21f7 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x21f7 [0x50]
    (push_r64_effect_step_data 0x1000021f7 0x50 (by decide))
    (push_r64_effect_exact_data 0x1000021f7 0x50 (by decide))

theorem pinned21f7 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op21f7 wide).off (op21f7 wide).raw := by
  change Slice image 0x21f7 [0x50]
  exact sectionAt (by decide +kernel)

noncomputable def op21f8 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x21f8 [0x31, 0xDB]
    (xor_r32_r32_effect_step 0x1000021f8 0xdb (by decide))
    (xor_r32_r32_effect_exact 0x1000021f8 0xdb (by decide))

theorem pinned21f8 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op21f8 wide).off (op21f8 wide).raw := by
  change Slice image 0x21f8 [0x31, 0xDB]
  exact sectionAt (by decide +kernel)

noncomputable def op21fa (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x21fa [0x4C, 0x8D, 0x35, 0x8F, 0x24, 0x16, 0x00]
    (lea_r64_effect_step 0x1000021fa 0x4c (by decide) 6 (.rip 0x16248f) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000021fa 0x4c (by decide) 6 (.rip 0x16248f) (by decide) (by decide) (by decide))

theorem pinned21fa (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op21fa wide).off (op21fa wide).raw := by
  change Slice image 0x21fa [0x4C, 0x8D, 0x35, 0x8F, 0x24, 0x16, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2201 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2201 [0x45, 0x31, 0xFF]
    (xor_r32_r32_rex_effect_step 0x100002201 0x45 0xff (by decide) (by decide))
    (xor_r32_r32_rex_effect_exact 0x100002201 0x45 0xff (by decide) (by decide))

theorem pinned2201 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2201 wide).off (op2201 wide).raw := by
  change Slice image 0x2201 [0x45, 0x31, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op2204 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2204 [0x8B, 0x05, 0x7A, 0x24, 0x16, 0x00]
    (mov_r32_m32_low_effect_step_data 0x100002204 0 (.rip 0x16247a) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x100002204 0 (.rip 0x16247a) (by decide) (by decide) (by decide))

theorem pinned2204 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2204 wide).off (op2204 wide).raw := by
  change Slice image 0x2204 [0x8B, 0x05, 0x7A, 0x24, 0x16, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op220a (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x220a [0xFF, 0xC0]
    (inc_r32_effect_step 0x10000220a 0xc0 (by decide) (by decide))
    (inc_r32_effect_exact 0x10000220a 0xc0 (by decide) (by decide))

theorem pinned220a (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op220a wide).off (op220a wide).raw := by
  change Slice image 0x220a [0xFF, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op220c [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x220c [0x89, 0x05, 0x72, 0x24, 0x16, 0x00]
    (mov_m32_r32_low_effect_step_data 0x10000220c 0 (.rip 0x162472) (by decide) (by decide) (by decide))
    (mov_m32_r32_low_effect_exact_data 0x10000220c 0 (.rip 0x162472) (by decide) (by decide) (by decide))

theorem pinned220c [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op220c wide).off (op220c wide).raw := by
  change Slice image 0x220c [0x89, 0x05, 0x72, 0x24, 0x16, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2212 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2212 [0x3D, 0x00, 0x00, 0x01, 0x00]
    (cmp_eax_imm32_effect_step 0x100002212 0x10000)
    (cmp_eax_imm32_effect_exact 0x100002212 0x10000)

theorem pinned2212 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2212 wide).off (op2212 wide).raw := by
  change Slice image 0x2212 [0x3D, 0x00, 0x00, 0x01, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2217 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2217 [0x77, 0x3B]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100002217)
      (jcc_rel8_effect_step 0x100002217 7 0x3b) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100002217)
      (jcc_rel8_effect_exact 0x100002217 7 0x3b) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned2217 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2217 wide).off (op2217 wide).raw := by
  change Slice image 0x2217 [0x77, 0x3B]
  exact sectionAt (by decide +kernel)

noncomputable def op2219 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2219 [0xE8, 0x27, 0x01, 0x00, 0x00]
    (call_rel32_effect_step_data 0x100002219 0x127 (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x100002219 0x127 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned2219 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2219 wide).off (op2219 wide).raw := by
  change Slice image 0x2219 [0xE8, 0x27, 0x01, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op221e (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x221e [0x83, 0xF8, 0x09]
    (cmp_r32_imm8_effect_step 0x10000221e 0xf8 0x9 (by decide) (by decide))
    (cmp_r32_imm8_effect_exact 0x10000221e 0xf8 0x9 (by decide) (by decide))

theorem pinned221e (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op221e wide).off (op221e wide).raw := by
  change Slice image 0x221e [0x83, 0xF8, 0x09]
  exact sectionAt (by decide +kernel)

noncomputable def op2221 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2221 [0x74, 0x0D]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100002221)
      (jcc_rel8_effect_step 0x100002221 4 0xd) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100002221)
      (jcc_rel8_effect_exact 0x100002221 4 0xd) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned2221 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2221 wide).off (op2221 wide).raw := by
  change Slice image 0x2221 [0x74, 0x0D]
  exact sectionAt (by decide +kernel)

noncomputable def op2223 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2223 [0x83, 0xF8, 0x0D]
    (cmp_r32_imm8_effect_step 0x100002223 0xf8 0xd (by decide) (by decide))
    (cmp_r32_imm8_effect_exact 0x100002223 0xf8 0xd (by decide) (by decide))

theorem pinned2223 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2223 wide).off (op2223 wide).raw := by
  change Slice image 0x2223 [0x83, 0xF8, 0x0D]
  exact sectionAt (by decide +kernel)

noncomputable def op2226 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2226 [0x74, 0x1A]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100002226)
      (jcc_rel8_effect_step 0x100002226 4 0x1a) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100002226)
      (jcc_rel8_effect_exact 0x100002226 4 0x1a) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned2226 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2226 wide).off (op2226 wide).raw := by
  change Slice image 0x2226 [0x74, 0x1A]
  exact sectionAt (by decide +kernel)

noncomputable def op2228 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2228 [0x8D, 0x48, 0x81]
    (lea_r32_effect_step 0x100002228 1 (.base 0 (.d8 0x81)) (by decide) (by decide) (by decide))
    (lea_r32_effect_exact 0x100002228 1 (.base 0 (.d8 0x81)) (by decide) (by decide) (by decide))

theorem pinned2228 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2228 wide).off (op2228 wide).raw := by
  change Slice image 0x2228 [0x8D, 0x48, 0x81]
  exact sectionAt (by decide +kernel)

noncomputable def op222b (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x222b [0x83, 0xF9, 0xA1]
    (cmp_r32_imm8_effect_step 0x10000222b 0xf9 0xa1 (by decide) (by decide))
    (cmp_r32_imm8_effect_exact 0x10000222b 0xf9 0xa1 (by decide) (by decide))

theorem pinned222b (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op222b wide).off (op222b wide).raw := by
  change Slice image 0x222b [0x83, 0xF9, 0xA1]
  exact sectionAt (by decide +kernel)

noncomputable def op222e [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x222e [0x72, 0x24]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000222e)
      (jcc_rel8_effect_step 0x10000222e 2 0x24) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000222e)
      (jcc_rel8_effect_exact 0x10000222e 2 0x24) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned222e [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op222e wide).off (op222e wide).raw := by
  change Slice image 0x222e [0x72, 0x24]
  exact sectionAt (by decide +kernel)

noncomputable def op2230 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2230 [0x43, 0x88, 0x04, 0x37]
    (mov_m8_r8_rex_effect_step_data 0x100002230 0x43 (by decide) 0 (.sib 15 (some 14) 0 .none) (by decide) (by decide) (by decide))
    (mov_m8_r8_rex_effect_exact_data 0x100002230 0x43 (by decide) 0 (.sib 15 (some 14) 0 .none) (by decide) (by decide) (by decide))

theorem pinned2230 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2230 wide).off (op2230 wide).raw := by
  change Slice image 0x2230 [0x43, 0x88, 0x04, 0x37]
  exact sectionAt (by decide +kernel)

noncomputable def op2234 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2234 [0x49, 0xFF, 0xC7]
    (inc_r64_effect_step 0x100002234 0x49 0xc7 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x100002234 0x49 0xc7 (by decide) (by decide) (by decide))

theorem pinned2234 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2234 wide).off (op2234 wide).raw := by
  change Slice image 0x2234 [0x49, 0xFF, 0xC7]
  exact sectionAt (by decide +kernel)

noncomputable def op2237 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2237 [0x49, 0x81, 0xFF, 0x01, 0x20, 0x00, 0x00]
    (cmp_r64_imm32_effect_step 0x100002237 0x49 0xff 0x2001 (by decide) (by decide) (by decide))
    (cmp_r64_imm32_effect_exact 0x100002237 0x49 0xff 0x2001 (by decide) (by decide) (by decide))

theorem pinned2237 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2237 wide).off (op2237 wide).raw := by
  change Slice image 0x2237 [0x49, 0x81, 0xFF, 0x01, 0x20, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op223e [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x223e [0x75, 0xC4]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000223e)
      (jcc_rel8_effect_step 0x10000223e 5 0xc4) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000223e)
      (jcc_rel8_effect_exact 0x10000223e 5 0xc4) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned223e [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op223e wide).off (op223e wide).raw := by
  change Slice image 0x223e [0x75, 0xC4]
  exact sectionAt (by decide +kernel)

noncomputable def op2240 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2240 [0xEB, 0x12]
    (jmp_rel8_effect_step_data 0x100002240 0x12 (Nat.lt_of_lt_of_le (by decide) wide))
    (jmp_rel8_effect_exact_data 0x100002240 0x12 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned2240 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2240 wide).off (op2240 wide).raw := by
  change Slice image 0x2240 [0xEB, 0x12]
  exact sectionAt (by decide +kernel)

noncomputable def op2242 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2242 [0x43, 0xC6, 0x04, 0x37, 0x00]
    (mov_m8_imm8_rex_effect_step_data 0x100002242 0x43 (by decide) (.sib 15 (some 14) 0 .none) (by decide) (by decide) (by decide) 0x0)
    (mov_m8_imm8_rex_effect_exact_data 0x100002242 0x43 (by decide) (.sib 15 (some 14) 0 .none) (by decide) (by decide) (by decide) 0x0)

theorem pinned2242 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2242 wide).off (op2242 wide).raw := by
  change Slice image 0x2242 [0x43, 0xC6, 0x04, 0x37, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2247 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2247 [0xE8, 0xF9, 0x00, 0x00, 0x00]
    (call_rel32_effect_step_data 0x100002247 0xf9 (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x100002247 0xf9 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned2247 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2247 wide).off (op2247 wide).raw := by
  change Slice image 0x2247 [0xE8, 0xF9, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op224c (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x224c [0x31, 0xDB]
    (xor_r32_r32_effect_step 0x10000224c 0xdb (by decide))
    (xor_r32_r32_effect_exact 0x10000224c 0xdb (by decide))

theorem pinned224c (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op224c wide).off (op224c wide).raw := by
  change Slice image 0x224c [0x31, 0xDB]
  exact sectionAt (by decide +kernel)

noncomputable def op224e (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x224e [0x83, 0xF8, 0x0A]
    (cmp_r32_imm8_effect_step 0x10000224e 0xf8 0xa (by decide) (by decide))
    (cmp_r32_imm8_effect_exact 0x10000224e 0xf8 0xa (by decide) (by decide))

theorem pinned224e (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op224e wide).off (op224e wide).raw := by
  change Slice image 0x224e [0x83, 0xF8, 0x0A]
  exact sectionAt (by decide +kernel)

noncomputable def op2251 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2251 [0x0F, 0x94, 0xC3]
    (StepEffect.atFlags fun c => (setcc_r8_effect_step 0x100002251 4 0xc3 (by decide) (by decide) c))
    (StepExact.atFlags fun c => (setcc_r8_effect_exact 0x100002251 4 0xc3 (by decide) (by decide) c))

theorem pinned2251 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2251 wide).off (op2251 wide).raw := by
  change Slice image 0x2251 [0x0F, 0x94, 0xC3]
  exact sectionAt (by decide +kernel)

noncomputable def op2254 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2254 [0x89, 0xD8]
    (mov_r32_r32_effect_step 0x100002254 0xd8 (by decide))
    (mov_r32_r32_effect_exact 0x100002254 0xd8 (by decide))

theorem pinned2254 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2254 wide).off (op2254 wide).raw := by
  change Slice image 0x2254 [0x89, 0xD8]
  exact sectionAt (by decide +kernel)

noncomputable def op2256 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2256 [0x48, 0x83, 0xC4, 0x08]
    (add_r64_imm8_effect_step 0x100002256 0x48 0xc4 0x8 (by decide) (by decide) (by decide))
    (add_r64_imm8_effect_exact 0x100002256 0x48 0xc4 0x8 (by decide) (by decide) (by decide))

theorem pinned2256 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2256 wide).off (op2256 wide).raw := by
  change Slice image 0x2256 [0x48, 0x83, 0xC4, 0x08]
  exact sectionAt (by decide +kernel)

noncomputable def op225a [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x225a [0x5B]
    (pop_r64_effect_step_data 0x10000225a 0x5b (by decide) (by decide))
    (pop_r64_effect_exact_data 0x10000225a 0x5b (by decide))

theorem pinned225a [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op225a wide).off (op225a wide).raw := by
  change Slice image 0x225a [0x5B]
  exact sectionAt (by decide +kernel)

noncomputable def op225b [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x225b [0x41, 0x5E]
    (pop_r64_rex_effect_step_data 0x10000225b 0x41 0x5e (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x10000225b 0x41 0x5e (by decide) (by decide))

theorem pinned225b [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op225b wide).off (op225b wide).raw := by
  change Slice image 0x225b [0x41, 0x5E]
  exact sectionAt (by decide +kernel)

noncomputable def op225d [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x225d [0x41, 0x5F]
    (pop_r64_rex_effect_step_data 0x10000225d 0x41 0x5f (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x10000225d 0x41 0x5f (by decide) (by decide))

theorem pinned225d [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op225d wide).off (op225d wide).raw := by
  change Slice image 0x225d [0x41, 0x5F]
  exact sectionAt (by decide +kernel)

noncomputable def op225f [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x225f [0x5D]
    (pop_r64_effect_step_data 0x10000225f 0x5d (by decide) (by decide))
    (pop_r64_effect_exact_data 0x10000225f 0x5d (by decide))

theorem pinned225f [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op225f wide).off (op225f wide).raw := by
  change Slice image 0x225f [0x5D]
  exact sectionAt (by decide +kernel)

noncomputable def op2260 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2260 [0xC3]
    (ret_effect_step_data 0x100002260)
    (ret_effect_exact_data 0x100002260)

theorem pinned2260 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2260 wide).off (op2260 wide).raw := by
  change Slice image 0x2260 [0xC3]
  exact sectionAt (by decide +kernel)

noncomputable def op2261 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2261 [0x55]
    (push_r64_effect_step_data 0x100002261 0x55 (by decide))
    (push_r64_effect_exact_data 0x100002261 0x55 (by decide))

theorem pinned2261 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2261 wide).off (op2261 wide).raw := by
  change Slice image 0x2261 [0x55]
  exact sectionAt (by decide +kernel)

noncomputable def op2262 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2262 [0x48, 0x89, 0xE5]
    (mov_r64_r64_effect_step 0x100002262 0x48 0xe5 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100002262 0x48 0xe5 (by decide) (by decide))

theorem pinned2262 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2262 wide).off (op2262 wide).raw := by
  change Slice image 0x2262 [0x48, 0x89, 0xE5]
  exact sectionAt (by decide +kernel)

noncomputable def op2265 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2265 [0x8A, 0x07]
    (mov_r8_m8_effect_step_data 0x100002265 0 (by decide) (.base 7 .none) (by decide) (by decide) (by decide))
    (mov_r8_m8_effect_exact_data 0x100002265 0 (by decide) (.base 7 .none) (by decide) (by decide) (by decide))

theorem pinned2265 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2265 wide).off (op2265 wide).raw := by
  change Slice image 0x2265 [0x8A, 0x07]
  exact sectionAt (by decide +kernel)

noncomputable def op2267 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2267 [0x84, 0xC0]
    (test_r8_r8_effect_step 0x100002267 0xc0 (by decide) (by decide) (by decide))
    (test_r8_r8_effect_exact 0x100002267 0xc0 (by decide) (by decide) (by decide))

theorem pinned2267 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2267 wide).off (op2267 wide).raw := by
  change Slice image 0x2267 [0x84, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op2269 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2269 [0x74, 0x25]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100002269)
      (jcc_rel8_effect_step 0x100002269 4 0x25) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100002269)
      (jcc_rel8_effect_exact 0x100002269 4 0x25) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned2269 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2269 wide).off (op2269 wide).raw := by
  change Slice image 0x2269 [0x74, 0x25]
  exact sectionAt (by decide +kernel)

noncomputable def op226b (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x226b [0x48, 0xFF, 0xC7]
    (inc_r64_effect_step 0x10000226b 0x48 0xc7 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x10000226b 0x48 0xc7 (by decide) (by decide) (by decide))

theorem pinned226b (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op226b wide).off (op226b wide).raw := by
  change Slice image 0x226b [0x48, 0xFF, 0xC7]
  exact sectionAt (by decide +kernel)

noncomputable def op226e (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x226e [0x0F, 0xBE, 0xC0]
    (movsx_r32_r8_effect_step 0x10000226e 0xc0 (by decide) (by decide))
    (movsx_r32_r8_effect_exact 0x10000226e 0xc0 (by decide) (by decide))

theorem pinned226e (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op226e wide).off (op226e wide).raw := by
  change Slice image 0x226e [0x0F, 0xBE, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op2271 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2271 [0x8D, 0x48, 0xBF]
    (lea_r32_effect_step 0x100002271 1 (.base 0 (.d8 0xbf)) (by decide) (by decide) (by decide))
    (lea_r32_effect_exact 0x100002271 1 (.base 0 (.d8 0xbf)) (by decide) (by decide) (by decide))

theorem pinned2271 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2271 wide).off (op2271 wide).raw := by
  change Slice image 0x2271 [0x8D, 0x48, 0xBF]
  exact sectionAt (by decide +kernel)

noncomputable def op2274 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2274 [0x8D, 0x50, 0x20]
    (lea_r32_effect_step 0x100002274 2 (.base 0 (.d8 0x20)) (by decide) (by decide) (by decide))
    (lea_r32_effect_exact 0x100002274 2 (.base 0 (.d8 0x20)) (by decide) (by decide) (by decide))

theorem pinned2274 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2274 wide).off (op2274 wide).raw := by
  change Slice image 0x2274 [0x8D, 0x50, 0x20]
  exact sectionAt (by decide +kernel)

noncomputable def op2277 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2277 [0x83, 0xF9, 0x1A]
    (cmp_r32_imm8_effect_step 0x100002277 0xf9 0x1a (by decide) (by decide))
    (cmp_r32_imm8_effect_exact 0x100002277 0xf9 0x1a (by decide) (by decide))

theorem pinned2277 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2277 wide).off (op2277 wide).raw := by
  change Slice image 0x2277 [0x83, 0xF9, 0x1A]
  exact sectionAt (by decide +kernel)

noncomputable def op227a (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x227a [0x0F, 0x43, 0xD0]
    (StepEffect.atFlags fun c => (cmov_r32_r32_effect_step 0x10000227a 3 0xd0 (by decide) c))
    (StepExact.atFlags fun c => (cmov_r32_r32_effect_exact 0x10000227a 3 0xd0 (by decide) c))

theorem pinned227a (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op227a wide).off (op227a wide).raw := by
  change Slice image 0x227a [0x0F, 0x43, 0xD0]
  exact sectionAt (by decide +kernel)

noncomputable def op227d [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x227d [0x0F, 0xBE, 0x06]
    (movsx_r32_m8_effect_step_data 0x10000227d 0 (.base 6 .none) (by decide) (by decide) (by decide))
    (movsx_r32_m8_effect_exact_data 0x10000227d 0 (.base 6 .none) (by decide) (by decide) (by decide))

theorem pinned227d [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op227d wide).off (op227d wide).raw := by
  change Slice image 0x227d [0x0F, 0xBE, 0x06]
  exact sectionAt (by decide +kernel)

noncomputable def op2280 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2280 [0x39, 0xC2]
    (cmp_r32_r32_effect_step 0x100002280 0xc2 (by decide))
    (cmp_r32_r32_effect_exact 0x100002280 0xc2 (by decide))

theorem pinned2280 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2280 wide).off (op2280 wide).raw := by
  change Slice image 0x2280 [0x39, 0xC2]
  exact sectionAt (by decide +kernel)

noncomputable def op2282 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2282 [0x75, 0x16]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100002282)
      (jcc_rel8_effect_step 0x100002282 5 0x16) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100002282)
      (jcc_rel8_effect_exact 0x100002282 5 0x16) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned2282 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2282 wide).off (op2282 wide).raw := by
  change Slice image 0x2282 [0x75, 0x16]
  exact sectionAt (by decide +kernel)

noncomputable def op2284 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2284 [0x48, 0xFF, 0xC6]
    (inc_r64_effect_step 0x100002284 0x48 0xc6 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x100002284 0x48 0xc6 (by decide) (by decide) (by decide))

theorem pinned2284 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2284 wide).off (op2284 wide).raw := by
  change Slice image 0x2284 [0x48, 0xFF, 0xC6]
  exact sectionAt (by decide +kernel)

noncomputable def op2287 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2287 [0x8A, 0x07]
    (mov_r8_m8_effect_step_data 0x100002287 0 (by decide) (.base 7 .none) (by decide) (by decide) (by decide))
    (mov_r8_m8_effect_exact_data 0x100002287 0 (by decide) (.base 7 .none) (by decide) (by decide) (by decide))

theorem pinned2287 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2287 wide).off (op2287 wide).raw := by
  change Slice image 0x2287 [0x8A, 0x07]
  exact sectionAt (by decide +kernel)

noncomputable def op2289 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2289 [0x48, 0xFF, 0xC7]
    (inc_r64_effect_step 0x100002289 0x48 0xc7 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x100002289 0x48 0xc7 (by decide) (by decide) (by decide))

theorem pinned2289 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2289 wide).off (op2289 wide).raw := by
  change Slice image 0x2289 [0x48, 0xFF, 0xC7]
  exact sectionAt (by decide +kernel)

noncomputable def op228c (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x228c [0x84, 0xC0]
    (test_r8_r8_effect_step 0x10000228c 0xc0 (by decide) (by decide) (by decide))
    (test_r8_r8_effect_exact 0x10000228c 0xc0 (by decide) (by decide) (by decide))

theorem pinned228c (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op228c wide).off (op228c wide).raw := by
  change Slice image 0x228c [0x84, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op228e [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x228e [0x75, 0xDE]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000228e)
      (jcc_rel8_effect_step 0x10000228e 5 0xde) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000228e)
      (jcc_rel8_effect_exact 0x10000228e 5 0xde) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned228e [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op228e wide).off (op228e wide).raw := by
  change Slice image 0x228e [0x75, 0xDE]
  exact sectionAt (by decide +kernel)

noncomputable def op2290 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2290 [0x31, 0xC0]
    (xor_r32_r32_effect_step 0x100002290 0xc0 (by decide))
    (xor_r32_r32_effect_exact 0x100002290 0xc0 (by decide))

theorem pinned2290 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2290 wide).off (op2290 wide).raw := by
  change Slice image 0x2290 [0x31, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op2292 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2292 [0x80, 0x3E, 0x00]
    (cmp_m8_imm8_effect_step_data 0x100002292 (.base 6 .none) (by decide) (by decide) (by decide) 0x0)
    (cmp_m8_imm8_effect_exact_data 0x100002292 (.base 6 .none) (by decide) (by decide) (by decide) 0x0)

theorem pinned2292 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2292 wide).off (op2292 wide).raw := by
  change Slice image 0x2292 [0x80, 0x3E, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2295 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2295 [0x0F, 0x94, 0xC0]
    (StepEffect.atFlags fun c => (setcc_r8_effect_step 0x100002295 4 0xc0 (by decide) (by decide) c))
    (StepExact.atFlags fun c => (setcc_r8_effect_exact 0x100002295 4 0xc0 (by decide) (by decide) c))

theorem pinned2295 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2295 wide).off (op2295 wide).raw := by
  change Slice image 0x2295 [0x0F, 0x94, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op2298 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2298 [0xEB, 0x02]
    (jmp_rel8_effect_step_data 0x100002298 0x2 (Nat.lt_of_lt_of_le (by decide) wide))
    (jmp_rel8_effect_exact_data 0x100002298 0x2 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned2298 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2298 wide).off (op2298 wide).raw := by
  change Slice image 0x2298 [0xEB, 0x02]
  exact sectionAt (by decide +kernel)

noncomputable def op229a (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x229a [0x31, 0xC0]
    (xor_r32_r32_effect_step 0x10000229a 0xc0 (by decide))
    (xor_r32_r32_effect_exact 0x10000229a 0xc0 (by decide))

theorem pinned229a (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op229a wide).off (op229a wide).raw := by
  change Slice image 0x229a [0x31, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op229c [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x229c [0x5D]
    (pop_r64_effect_step_data 0x10000229c 0x5d (by decide) (by decide))
    (pop_r64_effect_exact_data 0x10000229c 0x5d (by decide))

theorem pinned229c [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op229c wide).off (op229c wide).raw := by
  change Slice image 0x229c [0x5D]
  exact sectionAt (by decide +kernel)

noncomputable def op229d [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x229d [0xC3]
    (ret_effect_step_data 0x10000229d)
    (ret_effect_exact_data 0x10000229d)

theorem pinned229d [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op229d wide).off (op229d wide).raw := by
  change Slice image 0x229d [0xC3]
  exact sectionAt (by decide +kernel)

noncomputable def op229e [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x229e [0x55]
    (push_r64_effect_step_data 0x10000229e 0x55 (by decide))
    (push_r64_effect_exact_data 0x10000229e 0x55 (by decide))

theorem pinned229e [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op229e wide).off (op229e wide).raw := by
  change Slice image 0x229e [0x55]
  exact sectionAt (by decide +kernel)

noncomputable def op229f (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x229f [0x48, 0x89, 0xE5]
    (mov_r64_r64_effect_step 0x10000229f 0x48 0xe5 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x10000229f 0x48 0xe5 (by decide) (by decide))

theorem pinned229f (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op229f wide).off (op229f wide).raw := by
  change Slice image 0x229f [0x48, 0x89, 0xE5]
  exact sectionAt (by decide +kernel)

noncomputable def op22a2 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x22a2 [0x41, 0x57]
    (push_r64_rex_effect_step_data 0x1000022a2 0x41 0x57 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x1000022a2 0x41 0x57 (by decide) (by decide))

theorem pinned22a2 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op22a2 wide).off (op22a2 wide).raw := by
  change Slice image 0x22a2 [0x41, 0x57]
  exact sectionAt (by decide +kernel)

noncomputable def op22a4 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x22a4 [0x41, 0x56]
    (push_r64_rex_effect_step_data 0x1000022a4 0x41 0x56 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x1000022a4 0x41 0x56 (by decide) (by decide))

theorem pinned22a4 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op22a4 wide).off (op22a4 wide).raw := by
  change Slice image 0x22a4 [0x41, 0x56]
  exact sectionAt (by decide +kernel)

noncomputable def op22a6 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x22a6 [0x41, 0x54]
    (push_r64_rex_effect_step_data 0x1000022a6 0x41 0x54 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x1000022a6 0x41 0x54 (by decide) (by decide))

theorem pinned22a6 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op22a6 wide).off (op22a6 wide).raw := by
  change Slice image 0x22a6 [0x41, 0x54]
  exact sectionAt (by decide +kernel)

noncomputable def op22a8 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x22a8 [0x53]
    (push_r64_effect_step_data 0x1000022a8 0x53 (by decide))
    (push_r64_effect_exact_data 0x1000022a8 0x53 (by decide))

theorem pinned22a8 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op22a8 wide).off (op22a8 wide).raw := by
  change Slice image 0x22a8 [0x53]
  exact sectionAt (by decide +kernel)

noncomputable def op22a9 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x22a9 [0x45, 0x31, 0xE4]
    (xor_r32_r32_rex_effect_step 0x1000022a9 0x45 0xe4 (by decide) (by decide))
    (xor_r32_r32_rex_effect_exact 0x1000022a9 0x45 0xe4 (by decide) (by decide))

theorem pinned22a9 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op22a9 wide).off (op22a9 wide).raw := by
  change Slice image 0x22a9 [0x45, 0x31, 0xE4]
  exact sectionAt (by decide +kernel)

noncomputable def op22ac [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x22ac [0x80, 0x3F, 0x00]
    (cmp_m8_imm8_effect_step_data 0x1000022ac (.base 7 .none) (by decide) (by decide) (by decide) 0x0)
    (cmp_m8_imm8_effect_exact_data 0x1000022ac (.base 7 .none) (by decide) (by decide) (by decide) 0x0)

theorem pinned22ac [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op22ac wide).off (op22ac wide).raw := by
  change Slice image 0x22ac [0x80, 0x3F, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op22af [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x22af [0x0F, 0x84, 0x84, 0x00, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000022af)
      (jcc_rel32_effect_step 0x1000022af 4 0x84) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000022af)
      (jcc_rel32_effect_exact 0x1000022af 4 0x84) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned22af [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op22af wide).off (op22af wide).raw := by
  change Slice image 0x22af [0x0F, 0x84, 0x84, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op22b5 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x22b5 [0x48, 0x89, 0xD3]
    (mov_r64_r64_effect_step 0x1000022b5 0x48 0xd3 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000022b5 0x48 0xd3 (by decide) (by decide))

theorem pinned22b5 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op22b5 wide).off (op22b5 wide).raw := by
  change Slice image 0x22b5 [0x48, 0x89, 0xD3]
  exact sectionAt (by decide +kernel)

noncomputable def op22b8 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x22b8 [0x41, 0x89, 0xF6]
    (mov_r32_r32_rex_effect_step 0x1000022b8 0x41 0xf6 (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x1000022b8 0x41 0xf6 (by decide) (by decide))

theorem pinned22b8 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op22b8 wide).off (op22b8 wide).raw := by
  change Slice image 0x22b8 [0x41, 0x89, 0xF6]
  exact sectionAt (by decide +kernel)

noncomputable def op22bb (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x22bb [0x49, 0x89, 0xFF]
    (mov_r64_r64_effect_step 0x1000022bb 0x49 0xff (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000022bb 0x49 0xff (by decide) (by decide))

theorem pinned22bb (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op22bb wide).off (op22bb wide).raw := by
  change Slice image 0x22bb [0x49, 0x89, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op22be [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x22be [0xE8, 0x05, 0xDE, 0xFF, 0xFF]
    (call_rel32_effect_step_data 0x1000022be 0xffffde05 (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x1000022be 0xffffde05 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned22be [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op22be wide).off (op22be wide).raw := by
  change Slice image 0x22be [0xE8, 0x05, 0xDE, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op22c3 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x22c3 [0x48, 0x83, 0xF8, 0x0A]
    (cmp_r64_imm8_effect_step 0x1000022c3 0x48 0xf8 0xa (by decide) (by decide) (by decide))
    (cmp_r64_imm8_effect_exact 0x1000022c3 0x48 0xf8 0xa (by decide) (by decide) (by decide))

theorem pinned22c3 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op22c3 wide).off (op22c3 wide).raw := by
  change Slice image 0x22c3 [0x48, 0x83, 0xF8, 0x0A]
  exact sectionAt (by decide +kernel)

noncomputable def op22c7 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x22c7 [0x77, 0x70]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000022c7)
      (jcc_rel8_effect_step 0x1000022c7 7 0x70) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000022c7)
      (jcc_rel8_effect_exact 0x1000022c7 7 0x70) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned22c7 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op22c7 wide).off (op22c7 wide).raw := by
  change Slice image 0x22c7 [0x77, 0x70]
  exact sectionAt (by decide +kernel)

noncomputable def op22c9 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x22c9 [0x41, 0x8A, 0x07]
    (mov_r8_m8_rex_effect_step_data 0x1000022c9 0x41 (by decide) 0 (.base 15 .none) (by decide) (by decide) (by decide))
    (mov_r8_m8_rex_effect_exact_data 0x1000022c9 0x41 (by decide) 0 (.base 15 .none) (by decide) (by decide) (by decide))

theorem pinned22c9 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op22c9 wide).off (op22c9 wide).raw := by
  change Slice image 0x22c9 [0x41, 0x8A, 0x07]
  exact sectionAt (by decide +kernel)

noncomputable def op22cc (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x22cc [0x84, 0xC0]
    (test_r8_r8_effect_step 0x1000022cc 0xc0 (by decide) (by decide) (by decide))
    (test_r8_r8_effect_exact 0x1000022cc 0xc0 (by decide) (by decide) (by decide))

theorem pinned22cc (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op22cc wide).off (op22cc wide).raw := by
  change Slice image 0x22cc [0x84, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op22ce [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x22ce [0x74, 0x5A]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000022ce)
      (jcc_rel8_effect_step 0x1000022ce 4 0x5a) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000022ce)
      (jcc_rel8_effect_exact 0x1000022ce 4 0x5a) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned22ce [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op22ce wide).off (op22ce wide).raw := by
  change Slice image 0x22ce [0x74, 0x5A]
  exact sectionAt (by decide +kernel)

noncomputable def op22d0 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x22d0 [0x49, 0xFF, 0xC7]
    (inc_r64_effect_step 0x1000022d0 0x49 0xc7 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x1000022d0 0x49 0xc7 (by decide) (by decide) (by decide))

theorem pinned22d0 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op22d0 wide).off (op22d0 wide).raw := by
  change Slice image 0x22d0 [0x49, 0xFF, 0xC7]
  exact sectionAt (by decide +kernel)

noncomputable def op22d3 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x22d3 [0xB9, 0x10, 0x00, 0x00, 0x00]
    (mov_r32_imm32_effect_step 0x1000022d3 0xb9 (by decide) 0x10)
    (mov_r32_imm32_effect_exact 0x1000022d3 0xb9 (by decide) 0x10)

theorem pinned22d3 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op22d3 wide).off (op22d3 wide).raw := by
  change Slice image 0x22d3 [0xB9, 0x10, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op22d8 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x22d8 [0x31, 0xFF]
    (xor_r32_r32_effect_step 0x1000022d8 0xff (by decide))
    (xor_r32_r32_effect_exact 0x1000022d8 0xff (by decide))

theorem pinned22d8 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op22d8 wide).off (op22d8 wide).raw := by
  change Slice image 0x22d8 [0x31, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op22da (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x22da [0x45, 0x31, 0xE4]
    (xor_r32_r32_rex_effect_step 0x1000022da 0x45 0xe4 (by decide) (by decide))
    (xor_r32_r32_rex_effect_exact 0x1000022da 0x45 0xe4 (by decide) (by decide))

theorem pinned22da (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op22da wide).off (op22da wide).raw := by
  change Slice image 0x22da [0x45, 0x31, 0xE4]
  exact sectionAt (by decide +kernel)

noncomputable def op22dd (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x22dd [0x0F, 0xBE, 0xC0]
    (movsx_r32_r8_effect_step 0x1000022dd 0xc0 (by decide) (by decide))
    (movsx_r32_r8_effect_exact 0x1000022dd 0xc0 (by decide) (by decide))

theorem pinned22dd (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op22dd wide).off (op22dd wide).raw := by
  change Slice image 0x22dd [0x0F, 0xBE, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op22e0 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x22e0 [0x8D, 0x50, 0xBF]
    (lea_r32_effect_step 0x1000022e0 2 (.base 0 (.d8 0xbf)) (by decide) (by decide) (by decide))
    (lea_r32_effect_exact 0x1000022e0 2 (.base 0 (.d8 0xbf)) (by decide) (by decide) (by decide))

theorem pinned22e0 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op22e0 wide).off (op22e0 wide).raw := by
  change Slice image 0x22e0 [0x8D, 0x50, 0xBF]
  exact sectionAt (by decide +kernel)

noncomputable def op22e3 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x22e3 [0x8D, 0x70, 0x20]
    (lea_r32_effect_step 0x1000022e3 6 (.base 0 (.d8 0x20)) (by decide) (by decide) (by decide))
    (lea_r32_effect_exact 0x1000022e3 6 (.base 0 (.d8 0x20)) (by decide) (by decide) (by decide))

theorem pinned22e3 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op22e3 wide).off (op22e3 wide).raw := by
  change Slice image 0x22e3 [0x8D, 0x70, 0x20]
  exact sectionAt (by decide +kernel)

noncomputable def op22e6 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x22e6 [0x83, 0xFA, 0x1A]
    (cmp_r32_imm8_effect_step 0x1000022e6 0xfa 0x1a (by decide) (by decide))
    (cmp_r32_imm8_effect_exact 0x1000022e6 0xfa 0x1a (by decide) (by decide))

theorem pinned22e6 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op22e6 wide).off (op22e6 wide).raw := by
  change Slice image 0x22e6 [0x83, 0xFA, 0x1A]
  exact sectionAt (by decide +kernel)

noncomputable def op22e9 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x22e9 [0x0F, 0x43, 0xF0]
    (StepEffect.atFlags fun c => (cmov_r32_r32_effect_step 0x1000022e9 3 0xf0 (by decide) c))
    (StepExact.atFlags fun c => (cmov_r32_r32_effect_exact 0x1000022e9 3 0xf0 (by decide) c))

theorem pinned22e9 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op22e9 wide).off (op22e9 wide).raw := by
  change Slice image 0x22e9 [0x0F, 0x43, 0xF0]
  exact sectionAt (by decide +kernel)

noncomputable def op22ec (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x22ec [0x8D, 0x46, 0xD0]
    (lea_r32_effect_step 0x1000022ec 0 (.base 6 (.d8 0xd0)) (by decide) (by decide) (by decide))
    (lea_r32_effect_exact 0x1000022ec 0 (.base 6 (.d8 0xd0)) (by decide) (by decide) (by decide))

theorem pinned22ec (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op22ec wide).off (op22ec wide).raw := by
  change Slice image 0x22ec [0x8D, 0x46, 0xD0]
  exact sectionAt (by decide +kernel)

noncomputable def op22ef (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x22ef [0x8D, 0x56, 0x9F]
    (lea_r32_effect_step 0x1000022ef 2 (.base 6 (.d8 0x9f)) (by decide) (by decide) (by decide))
    (lea_r32_effect_exact 0x1000022ef 2 (.base 6 (.d8 0x9f)) (by decide) (by decide) (by decide))

theorem pinned22ef (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op22ef wide).off (op22ef wide).raw := by
  change Slice image 0x22ef [0x8D, 0x56, 0x9F]
  exact sectionAt (by decide +kernel)

noncomputable def op22f2 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x22f2 [0x83, 0xC6, 0xA9]
    (add_r32_imm8_effect_step 0x1000022f2 0xc6 0xa9 (by decide) (by decide))
    (add_r32_imm8_effect_exact 0x1000022f2 0xc6 0xa9 (by decide) (by decide))

theorem pinned22f2 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op22f2 wide).off (op22f2 wide).raw := by
  change Slice image 0x22f2 [0x83, 0xC6, 0xA9]
  exact sectionAt (by decide +kernel)

noncomputable def op22f5 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x22f5 [0x83, 0xFA, 0x06]
    (cmp_r32_imm8_effect_step 0x1000022f5 0xfa 0x6 (by decide) (by decide))
    (cmp_r32_imm8_effect_exact 0x1000022f5 0xfa 0x6 (by decide) (by decide))

theorem pinned22f5 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op22f5 wide).off (op22f5 wide).raw := by
  change Slice image 0x22f5 [0x83, 0xFA, 0x06]
  exact sectionAt (by decide +kernel)

noncomputable def op22f8 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x22f8 [0x0F, 0x43, 0xF1]
    (StepEffect.atFlags fun c => (cmov_r32_r32_effect_step 0x1000022f8 3 0xf1 (by decide) c))
    (StepExact.atFlags fun c => (cmov_r32_r32_effect_exact 0x1000022f8 3 0xf1 (by decide) c))

theorem pinned22f8 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op22f8 wide).off (op22f8 wide).raw := by
  change Slice image 0x22f8 [0x0F, 0x43, 0xF1]
  exact sectionAt (by decide +kernel)

noncomputable def op22fb (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x22fb [0x83, 0xF8, 0x0A]
    (cmp_r32_imm8_effect_step 0x1000022fb 0xf8 0xa (by decide) (by decide))
    (cmp_r32_imm8_effect_exact 0x1000022fb 0xf8 0xa (by decide) (by decide))

theorem pinned22fb (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op22fb wide).off (op22fb wide).raw := by
  change Slice image 0x22fb [0x83, 0xF8, 0x0A]
  exact sectionAt (by decide +kernel)

noncomputable def op22fe (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x22fe [0x0F, 0x42, 0xF0]
    (StepEffect.atFlags fun c => (cmov_r32_r32_effect_step 0x1000022fe 2 0xf0 (by decide) c))
    (StepExact.atFlags fun c => (cmov_r32_r32_effect_exact 0x1000022fe 2 0xf0 (by decide) c))

theorem pinned22fe (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op22fe wide).off (op22fe wide).raw := by
  change Slice image 0x22fe [0x0F, 0x42, 0xF0]
  exact sectionAt (by decide +kernel)

noncomputable def op2301 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2301 [0x44, 0x39, 0xF6]
    (cmp_r32_r32_rex_effect_step 0x100002301 0x44 0xf6 (by decide) (by decide))
    (cmp_r32_r32_rex_effect_exact 0x100002301 0x44 0xf6 (by decide) (by decide))

theorem pinned2301 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2301 wide).off (op2301 wide).raw := by
  change Slice image 0x2301 [0x44, 0x39, 0xF6]
  exact sectionAt (by decide +kernel)

noncomputable def op2304 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2304 [0x73, 0x30]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100002304)
      (jcc_rel8_effect_step 0x100002304 3 0x30) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100002304)
      (jcc_rel8_effect_exact 0x100002304 3 0x30) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned2304 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2304 wide).off (op2304 wide).raw := by
  change Slice image 0x2304 [0x73, 0x30]
  exact sectionAt (by decide +kernel)

noncomputable def op2306 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2306 [0xB8, 0x00, 0x00, 0x40, 0x00]
    (mov_r32_imm32_effect_step 0x100002306 0xb8 (by decide) 0x400000)
    (mov_r32_imm32_effect_exact 0x100002306 0xb8 (by decide) 0x400000)

theorem pinned2306 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2306 wide).off (op2306 wide).raw := by
  change Slice image 0x2306 [0xB8, 0x00, 0x00, 0x40, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op230b (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x230b [0x29, 0xF0]
    (sub_r32_r32_effect_step 0x10000230b 0xf0 (by decide))
    (sub_r32_r32_effect_exact 0x10000230b 0xf0 (by decide))

theorem pinned230b (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op230b wide).off (op230b wide).raw := by
  change Slice image 0x230b [0x29, 0xF0]
  exact sectionAt (by decide +kernel)

noncomputable def op230d (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x230d [0x31, 0xD2]
    (xor_r32_r32_effect_step 0x10000230d 0xd2 (by decide))
    (xor_r32_r32_effect_exact 0x10000230d 0xd2 (by decide))

theorem pinned230d (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op230d wide).off (op230d wide).raw := by
  change Slice image 0x230d [0x31, 0xD2]
  exact sectionAt (by decide +kernel)

noncomputable def op230f (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x230f [0x41, 0xF7, 0xF6]
    (div_r32_rex_effect_step 0x10000230f 0x41 0xf6 (by decide) (by decide) (by decide))
    (div_r32_rex_effect_exact 0x10000230f 0x41 0xf6 (by decide) (by decide) (by decide))

theorem pinned230f (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op230f wide).off (op230f wide).raw := by
  change Slice image 0x230f [0x41, 0xF7, 0xF6]
  exact sectionAt (by decide +kernel)

noncomputable def op2312 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2312 [0x39, 0xC7]
    (cmp_r32_r32_effect_step 0x100002312 0xc7 (by decide))
    (cmp_r32_r32_effect_exact 0x100002312 0xc7 (by decide))

theorem pinned2312 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2312 wide).off (op2312 wide).raw := by
  change Slice image 0x2312 [0x39, 0xC7]
  exact sectionAt (by decide +kernel)

noncomputable def op2314 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2314 [0x77, 0x23]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100002314)
      (jcc_rel8_effect_step 0x100002314 7 0x23) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100002314)
      (jcc_rel8_effect_exact 0x100002314 7 0x23) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned2314 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2314 wide).off (op2314 wide).raw := by
  change Slice image 0x2314 [0x77, 0x23]
  exact sectionAt (by decide +kernel)

noncomputable def op2316 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2316 [0x41, 0x0F, 0xAF, 0xFE]
    (imul_r32_r32_rex_effect_step 0x100002316 0x41 (by decide) 0xfe (by decide))
    (imul_r32_r32_rex_effect_exact 0x100002316 0x41 (by decide) 0xfe (by decide))

theorem pinned2316 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2316 wide).off (op2316 wide).raw := by
  change Slice image 0x2316 [0x41, 0x0F, 0xAF, 0xFE]
  exact sectionAt (by decide +kernel)

noncomputable def op231a (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x231a [0x01, 0xFE]
    (add_r32_r32_effect_step 0x10000231a 0xfe (by decide))
    (add_r32_r32_effect_exact 0x10000231a 0xfe (by decide))

theorem pinned231a (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op231a wide).off (op231a wide).raw := by
  change Slice image 0x231a [0x01, 0xFE]
  exact sectionAt (by decide +kernel)

noncomputable def op231c [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x231c [0x41, 0x8A, 0x07]
    (mov_r8_m8_rex_effect_step_data 0x10000231c 0x41 (by decide) 0 (.base 15 .none) (by decide) (by decide) (by decide))
    (mov_r8_m8_rex_effect_exact_data 0x10000231c 0x41 (by decide) 0 (.base 15 .none) (by decide) (by decide) (by decide))

theorem pinned231c [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op231c wide).off (op231c wide).raw := by
  change Slice image 0x231c [0x41, 0x8A, 0x07]
  exact sectionAt (by decide +kernel)

noncomputable def op231f (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x231f [0x49, 0xFF, 0xC7]
    (inc_r64_effect_step 0x10000231f 0x49 0xc7 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x10000231f 0x49 0xc7 (by decide) (by decide) (by decide))

theorem pinned231f (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op231f wide).off (op231f wide).raw := by
  change Slice image 0x231f [0x49, 0xFF, 0xC7]
  exact sectionAt (by decide +kernel)

noncomputable def op2322 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2322 [0x89, 0xF7]
    (mov_r32_r32_effect_step 0x100002322 0xf7 (by decide))
    (mov_r32_r32_effect_exact 0x100002322 0xf7 (by decide))

theorem pinned2322 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2322 wide).off (op2322 wide).raw := by
  change Slice image 0x2322 [0x89, 0xF7]
  exact sectionAt (by decide +kernel)

noncomputable def op2324 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2324 [0x84, 0xC0]
    (test_r8_r8_effect_step 0x100002324 0xc0 (by decide) (by decide) (by decide))
    (test_r8_r8_effect_exact 0x100002324 0xc0 (by decide) (by decide) (by decide))

theorem pinned2324 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2324 wide).off (op2324 wide).raw := by
  change Slice image 0x2324 [0x84, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op2326 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2326 [0x75, 0xB5]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100002326)
      (jcc_rel8_effect_step 0x100002326 5 0xb5) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100002326)
      (jcc_rel8_effect_exact 0x100002326 5 0xb5) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned2326 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2326 wide).off (op2326 wide).raw := by
  change Slice image 0x2326 [0x75, 0xB5]
  exact sectionAt (by decide +kernel)

noncomputable def op2328 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2328 [0xEB, 0x02]
    (jmp_rel8_effect_step_data 0x100002328 0x2 (Nat.lt_of_lt_of_le (by decide) wide))
    (jmp_rel8_effect_exact_data 0x100002328 0x2 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned2328 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2328 wide).off (op2328 wide).raw := by
  change Slice image 0x2328 [0xEB, 0x02]
  exact sectionAt (by decide +kernel)

noncomputable def op232a (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x232a [0x31, 0xF6]
    (xor_r32_r32_effect_step 0x10000232a 0xf6 (by decide))
    (xor_r32_r32_effect_exact 0x10000232a 0xf6 (by decide))

theorem pinned232a (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op232a wide).off (op232a wide).raw := by
  change Slice image 0x232a [0x31, 0xF6]
  exact sectionAt (by decide +kernel)

noncomputable def op232c [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x232c [0x89, 0x33]
    (mov_m32_r32_low_effect_step_data 0x10000232c 6 (.base 3 .none) (by decide) (by decide) (by decide))
    (mov_m32_r32_low_effect_exact_data 0x10000232c 6 (.base 3 .none) (by decide) (by decide) (by decide))

theorem pinned232c [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op232c wide).off (op232c wide).raw := by
  change Slice image 0x232c [0x89, 0x33]
  exact sectionAt (by decide +kernel)

noncomputable def op232e (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x232e [0x41, 0xBC, 0x01, 0x00, 0x00, 0x00]
    (mov_r32_imm32_rex_effect_step 0x10000232e 0x41 0xbc (by decide) (by decide) 0x1)
    (mov_r32_imm32_rex_effect_exact 0x10000232e 0x41 0xbc (by decide) (by decide) 0x1)

theorem pinned232e (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op232e wide).off (op232e wide).raw := by
  change Slice image 0x232e [0x41, 0xBC, 0x01, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2334 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2334 [0xEB, 0x03]
    (jmp_rel8_effect_step_data 0x100002334 0x3 (Nat.lt_of_lt_of_le (by decide) wide))
    (jmp_rel8_effect_exact_data 0x100002334 0x3 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned2334 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2334 wide).off (op2334 wide).raw := by
  change Slice image 0x2334 [0xEB, 0x03]
  exact sectionAt (by decide +kernel)

noncomputable def op2336 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2336 [0x45, 0x31, 0xE4]
    (xor_r32_r32_rex_effect_step 0x100002336 0x45 0xe4 (by decide) (by decide))
    (xor_r32_r32_rex_effect_exact 0x100002336 0x45 0xe4 (by decide) (by decide))

theorem pinned2336 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2336 wide).off (op2336 wide).raw := by
  change Slice image 0x2336 [0x45, 0x31, 0xE4]
  exact sectionAt (by decide +kernel)

noncomputable def op2339 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2339 [0x44, 0x89, 0xE0]
    (mov_r32_r32_rex_effect_step 0x100002339 0x44 0xe0 (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x100002339 0x44 0xe0 (by decide) (by decide))

theorem pinned2339 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2339 wide).off (op2339 wide).raw := by
  change Slice image 0x2339 [0x44, 0x89, 0xE0]
  exact sectionAt (by decide +kernel)

noncomputable def op233c [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x233c [0x5B]
    (pop_r64_effect_step_data 0x10000233c 0x5b (by decide) (by decide))
    (pop_r64_effect_exact_data 0x10000233c 0x5b (by decide))

theorem pinned233c [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op233c wide).off (op233c wide).raw := by
  change Slice image 0x233c [0x5B]
  exact sectionAt (by decide +kernel)

noncomputable def op233d [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x233d [0x41, 0x5C]
    (pop_r64_rex_effect_step_data 0x10000233d 0x41 0x5c (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x10000233d 0x41 0x5c (by decide) (by decide))

theorem pinned233d [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op233d wide).off (op233d wide).raw := by
  change Slice image 0x233d [0x41, 0x5C]
  exact sectionAt (by decide +kernel)

noncomputable def op233f [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x233f [0x41, 0x5E]
    (pop_r64_rex_effect_step_data 0x10000233f 0x41 0x5e (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x10000233f 0x41 0x5e (by decide) (by decide))

theorem pinned233f [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op233f wide).off (op233f wide).raw := by
  change Slice image 0x233f [0x41, 0x5E]
  exact sectionAt (by decide +kernel)

noncomputable def op2341 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2341 [0x41, 0x5F]
    (pop_r64_rex_effect_step_data 0x100002341 0x41 0x5f (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x100002341 0x41 0x5f (by decide) (by decide))

theorem pinned2341 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2341 wide).off (op2341 wide).raw := by
  change Slice image 0x2341 [0x41, 0x5F]
  exact sectionAt (by decide +kernel)

noncomputable def op2343 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2343 [0x5D]
    (pop_r64_effect_step_data 0x100002343 0x5d (by decide) (by decide))
    (pop_r64_effect_exact_data 0x100002343 0x5d (by decide))

theorem pinned2343 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2343 wide).off (op2343 wide).raw := by
  change Slice image 0x2343 [0x5D]
  exact sectionAt (by decide +kernel)

noncomputable def op2344 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2344 [0xC3]
    (ret_effect_step_data 0x100002344)
    (ret_effect_exact_data 0x100002344)

theorem pinned2344 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2344 wide).off (op2344 wide).raw := by
  change Slice image 0x2344 [0xC3]
  exact sectionAt (by decide +kernel)

noncomputable def op2345 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2345 [0x8B, 0x05, 0x31, 0x23, 0x16, 0x00]
    (mov_r32_m32_low_effect_step_data 0x100002345 0 (.rip 0x162331) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x100002345 0 (.rip 0x162331) (by decide) (by decide) (by decide))

theorem pinned2345 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2345 wide).off (op2345 wide).raw := by
  change Slice image 0x2345 [0x8B, 0x05, 0x31, 0x23, 0x16, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op234b [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x234b [0x3B, 0x05, 0x2F, 0x23, 0x16, 0x00]
    (cmp_r32_m32_effect_step_data 0x10000234b 0 (.rip 0x16232f) (by decide) (by decide) (by decide))
    (cmp_r32_m32_effect_exact_data 0x10000234b 0 (.rip 0x16232f) (by decide) (by decide) (by decide))

theorem pinned234b [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op234b wide).off (op234b wide).raw := by
  change Slice image 0x234b [0x3B, 0x05, 0x2F, 0x23, 0x16, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2351 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2351 [0x75, 0x31]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100002351)
      (jcc_rel8_effect_step 0x100002351 5 0x31) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100002351)
      (jcc_rel8_effect_exact 0x100002351 5 0x31) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned2351 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2351 wide).off (op2351 wide).raw := by
  change Slice image 0x2351 [0x75, 0x31]
  exact sectionAt (by decide +kernel)

noncomputable def op2353 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2353 [0x55]
    (push_r64_effect_step_data 0x100002353 0x55 (by decide))
    (push_r64_effect_exact_data 0x100002353 0x55 (by decide))

theorem pinned2353 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2353 wide).off (op2353 wide).raw := by
  change Slice image 0x2353 [0x55]
  exact sectionAt (by decide +kernel)

noncomputable def op2354 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2354 [0x48, 0x89, 0xE5]
    (mov_r64_r64_effect_step 0x100002354 0x48 0xe5 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100002354 0x48 0xe5 (by decide) (by decide))

theorem pinned2354 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2354 wide).off (op2354 wide).raw := by
  change Slice image 0x2354 [0x48, 0x89, 0xE5]
  exact sectionAt (by decide +kernel)

noncomputable def op2357 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2357 [0x48, 0x8D, 0x3D, 0x1E, 0xE3, 0x15, 0x00]
    (lea_r64_effect_step 0x100002357 0x48 (by decide) 7 (.rip 0x15e31e) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100002357 0x48 (by decide) 7 (.rip 0x15e31e) (by decide) (by decide) (by decide))

theorem pinned2357 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2357 wide).off (op2357 wide).raw := by
  change Slice image 0x2357 [0x48, 0x8D, 0x3D, 0x1E, 0xE3, 0x15, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op235e (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x235e [0xBE, 0x00, 0x40, 0x00, 0x00]
    (mov_r32_imm32_effect_step 0x10000235e 0xbe (by decide) 0x4000)
    (mov_r32_imm32_effect_exact 0x10000235e 0xbe (by decide) 0x4000)

theorem pinned235e (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op235e wide).off (op235e wide).raw := by
  change Slice image 0x235e [0xBE, 0x00, 0x40, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2363 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2363 [0xE8, 0x25, 0xF4, 0xFF, 0xFF]
    (call_rel32_effect_step_data 0x100002363 0xfffff425 (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x100002363 0xfffff425 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned2363 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2363 wide).off (op2363 wide).raw := by
  change Slice image 0x2363 [0xE8, 0x25, 0xF4, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op2368 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2368 [0x8D, 0x90, 0xFF, 0xBF, 0xFF, 0xFF]
    (lea_r32_effect_step 0x100002368 2 (.base 0 (.d32 0xffffbfff)) (by decide) (by decide) (by decide))
    (lea_r32_effect_exact 0x100002368 2 (.base 0 (.d32 0xffffbfff)) (by decide) (by decide) (by decide))

theorem pinned2368 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2368 wide).off (op2368 wide).raw := by
  change Slice image 0x2368 [0x8D, 0x90, 0xFF, 0xBF, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op236e (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x236e [0xB9, 0xFF, 0xFF, 0xFF, 0xFF]
    (mov_r32_imm32_effect_step 0x10000236e 0xb9 (by decide) 0xffffffff)
    (mov_r32_imm32_effect_exact 0x10000236e 0xb9 (by decide) 0xffffffff)

theorem pinned236e (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op236e wide).off (op236e wide).raw := by
  change Slice image 0x236e [0xB9, 0xFF, 0xFF, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op2373 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2373 [0x81, 0xFA, 0x00, 0xC0, 0xFF, 0xFF]
    (cmp_r32_imm32_effect_step 0x100002373 0xfa 0xffffc000 (by decide) (by decide))
    (cmp_r32_imm32_effect_exact 0x100002373 0xfa 0xffffc000 (by decide) (by decide))

theorem pinned2373 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2373 wide).off (op2373 wide).raw := by
  change Slice image 0x2373 [0x81, 0xFA, 0x00, 0xC0, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op2379 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2379 [0x5D]
    (pop_r64_effect_step_data 0x100002379 0x5d (by decide) (by decide))
    (pop_r64_effect_exact_data 0x100002379 0x5d (by decide))

theorem pinned2379 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2379 wide).off (op2379 wide).raw := by
  change Slice image 0x2379 [0x5D]
  exact sectionAt (by decide +kernel)

noncomputable def op237a [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x237a [0x72, 0x1E]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000237a)
      (jcc_rel8_effect_step 0x10000237a 2 0x1e) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000237a)
      (jcc_rel8_effect_exact 0x10000237a 2 0x1e) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned237a [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op237a wide).off (op237a wide).raw := by
  change Slice image 0x237a [0x72, 0x1E]
  exact sectionAt (by decide +kernel)

noncomputable def op237c [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x237c [0x89, 0x05, 0xFE, 0x22, 0x16, 0x00]
    (mov_m32_r32_low_effect_step_data 0x10000237c 0 (.rip 0x1622fe) (by decide) (by decide) (by decide))
    (mov_m32_r32_low_effect_exact_data 0x10000237c 0 (.rip 0x1622fe) (by decide) (by decide) (by decide))

theorem pinned237c [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op237c wide).off (op237c wide).raw := by
  change Slice image 0x237c [0x89, 0x05, 0xFE, 0x22, 0x16, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2382 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2382 [0x31, 0xC0]
    (xor_r32_r32_effect_step 0x100002382 0xc0 (by decide))
    (xor_r32_r32_effect_exact 0x100002382 0xc0 (by decide))

theorem pinned2382 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2382 wide).off (op2382 wide).raw := by
  change Slice image 0x2382 [0x31, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op2384 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2384 [0x8D, 0x48, 0x01]
    (lea_r32_effect_step 0x100002384 1 (.base 0 (.d8 0x1)) (by decide) (by decide) (by decide))
    (lea_r32_effect_exact 0x100002384 1 (.base 0 (.d8 0x1)) (by decide) (by decide) (by decide))

theorem pinned2384 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2384 wide).off (op2384 wide).raw := by
  change Slice image 0x2384 [0x8D, 0x48, 0x01]
  exact sectionAt (by decide +kernel)

noncomputable def op2387 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2387 [0x89, 0x0D, 0xEF, 0x22, 0x16, 0x00]
    (mov_m32_r32_low_effect_step_data 0x100002387 1 (.rip 0x1622ef) (by decide) (by decide) (by decide))
    (mov_m32_r32_low_effect_exact_data 0x100002387 1 (.rip 0x1622ef) (by decide) (by decide) (by decide))

theorem pinned2387 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2387 wide).off (op2387 wide).raw := by
  change Slice image 0x2387 [0x89, 0x0D, 0xEF, 0x22, 0x16, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op238d (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x238d [0x48, 0x8D, 0x0D, 0xE8, 0xE2, 0x15, 0x00]
    (lea_r64_effect_step 0x10000238d 0x48 (by decide) 1 (.rip 0x15e2e8) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x10000238d 0x48 (by decide) 1 (.rip 0x15e2e8) (by decide) (by decide) (by decide))

theorem pinned238d (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op238d wide).off (op238d wide).raw := by
  change Slice image 0x238d [0x48, 0x8D, 0x0D, 0xE8, 0xE2, 0x15, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2394 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2394 [0x89, 0xC0]
    (mov_r32_r32_effect_step 0x100002394 0xc0 (by decide))
    (mov_r32_r32_effect_exact 0x100002394 0xc0 (by decide))

theorem pinned2394 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2394 wide).off (op2394 wide).raw := by
  change Slice image 0x2394 [0x89, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op2396 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2396 [0x0F, 0xB6, 0x0C, 0x08]
    (movzx_r32_m8_effect_step_data 0x100002396 1 (.sib 0 (some 1) 0 .none) (by decide) (by decide) (by decide))
    (movzx_r32_m8_effect_exact_data 0x100002396 1 (.sib 0 (some 1) 0 .none) (by decide) (by decide) (by decide))

theorem pinned2396 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2396 wide).off (op2396 wide).raw := by
  change Slice image 0x2396 [0x0F, 0xB6, 0x0C, 0x08]
  exact sectionAt (by decide +kernel)

noncomputable def op239a (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x239a [0x89, 0xC8]
    (mov_r32_r32_effect_step 0x10000239a 0xc8 (by decide))
    (mov_r32_r32_effect_exact 0x10000239a 0xc8 (by decide))

theorem pinned239a (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op239a wide).off (op239a wide).raw := by
  change Slice image 0x239a [0x89, 0xC8]
  exact sectionAt (by decide +kernel)

noncomputable def op239c [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x239c [0xC3]
    (ret_effect_step_data 0x10000239c)
    (ret_effect_exact_data 0x10000239c)

theorem pinned239c [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op239c wide).off (op239c wide).raw := by
  change Slice image 0x239c [0xC3]
  exact sectionAt (by decide +kernel)

end JobChannel.HTTPS.Agent.ServiceElf.Ops
