import Harness.Proofs.ServiceElfSteps
import X86Proofs.Instructions.Add.Generated.AccImm32.Triple
import X86Proofs.Instructions.Add.Generated.Imm32.Triple
import X86Proofs.Instructions.Add.Generated.RR.Triple
import X86Proofs.Instructions.Branch.Triple
import X86Proofs.Instructions.Call.Triple
import X86Proofs.Instructions.Cmov.Generated.RR.Triple
import X86Proofs.Instructions.Cmp.Generated.AccImm32.Triple
import X86Proofs.Instructions.Cmp.Generated.Imm32.Triple
import X86Proofs.Instructions.Cmp.Generated.Imm8.Triple
import X86Proofs.Instructions.Cmp.Generated.RR.Triple
import X86Proofs.Instructions.Imul.Generated.RRImm32.Triple
import X86Proofs.Instructions.Inc.Generated.R.Triple
import X86Proofs.Instructions.Lea.Generated.RM.Triple
import X86Proofs.Instructions.Lea.Triple
import X86Proofs.Instructions.Mov.Generated.M8R8.Triple
import X86Proofs.Instructions.Mov.Generated.R8M8.Triple
import X86Proofs.Instructions.Mov.Generated.RM.Triple
import X86Proofs.Instructions.Mov.Triple
import X86Proofs.Instructions.MovLoad.Triple
import X86Proofs.Instructions.MovStore.Triple
import X86Proofs.Instructions.Movzx.Generated.RR16.Triple
import X86Proofs.Instructions.Pop.Triple
import X86Proofs.Instructions.Push.Triple
import X86Proofs.Instructions.Sub.Generated.RR.Triple
import X86Proofs.Instructions.Test.Generated.AccImm32.Triple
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

noncomputable def opddc [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xddc [0x55]
    (push_r64_effect_step_data 0x100000ddc 0x55 (by decide))
    (push_r64_effect_exact_data 0x100000ddc 0x55 (by decide))

theorem pinnedddc [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opddc wide).off (opddc wide).raw := by
  change Slice image 0xddc [0x55]
  exact sectionAt (by decide +kernel)

noncomputable def opddd (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xddd [0x48, 0x89, 0xE5]
    (mov_r64_r64_effect_step 0x100000ddd 0x48 0xe5 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100000ddd 0x48 0xe5 (by decide) (by decide))

theorem pinnedddd (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opddd wide).off (opddd wide).raw := by
  change Slice image 0xddd [0x48, 0x89, 0xE5]
  exact sectionAt (by decide +kernel)

noncomputable def opde0 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xde0 [0x41, 0x57]
    (push_r64_rex_effect_step_data 0x100000de0 0x41 0x57 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x100000de0 0x41 0x57 (by decide) (by decide))

theorem pinnedde0 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opde0 wide).off (opde0 wide).raw := by
  change Slice image 0xde0 [0x41, 0x57]
  exact sectionAt (by decide +kernel)

noncomputable def opde2 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xde2 [0x41, 0x56]
    (push_r64_rex_effect_step_data 0x100000de2 0x41 0x56 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x100000de2 0x41 0x56 (by decide) (by decide))

theorem pinnedde2 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opde2 wide).off (opde2 wide).raw := by
  change Slice image 0xde2 [0x41, 0x56]
  exact sectionAt (by decide +kernel)

noncomputable def opde4 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xde4 [0x41, 0x54]
    (push_r64_rex_effect_step_data 0x100000de4 0x41 0x54 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x100000de4 0x41 0x54 (by decide) (by decide))

theorem pinnedde4 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opde4 wide).off (opde4 wide).raw := by
  change Slice image 0xde4 [0x41, 0x54]
  exact sectionAt (by decide +kernel)

noncomputable def opde6 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xde6 [0x53]
    (push_r64_effect_step_data 0x100000de6 0x53 (by decide))
    (push_r64_effect_exact_data 0x100000de6 0x53 (by decide))

theorem pinnedde6 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opde6 wide).off (opde6 wide).raw := by
  change Slice image 0xde6 [0x53]
  exact sectionAt (by decide +kernel)

noncomputable def opde7 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xde7 [0x48, 0x89, 0xD3]
    (mov_r64_r64_effect_step 0x100000de7 0x48 0xd3 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100000de7 0x48 0xd3 (by decide) (by decide))

theorem pinnedde7 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opde7 wide).off (opde7 wide).raw := by
  change Slice image 0xde7 [0x48, 0x89, 0xD3]
  exact sectionAt (by decide +kernel)

noncomputable def opdea (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xdea [0x49, 0x89, 0xF7]
    (mov_r64_r64_effect_step 0x100000dea 0x49 0xf7 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100000dea 0x49 0xf7 (by decide) (by decide))

theorem pinneddea (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opdea wide).off (opdea wide).raw := by
  change Slice image 0xdea [0x49, 0x89, 0xF7]
  exact sectionAt (by decide +kernel)

noncomputable def opded (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xded [0x49, 0x89, 0xFE]
    (mov_r64_r64_effect_step 0x100000ded 0x49 0xfe (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100000ded 0x49 0xfe (by decide) (by decide))

theorem pinnedded (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opded wide).off (opded wide).raw := by
  change Slice image 0xded [0x49, 0x89, 0xFE]
  exact sectionAt (by decide +kernel)

noncomputable def opdf0 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xdf0 [0xE8, 0x6F, 0xF3, 0xFF, 0xFF]
    (call_rel32_effect_step_data 0x100000df0 0xfffff36f (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x100000df0 0xfffff36f (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinneddf0 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opdf0 wide).off (opdf0 wide).raw := by
  change Slice image 0xdf0 [0xE8, 0x6F, 0xF3, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def opdf5 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xdf5 [0x4C, 0x69, 0xE3, 0x40, 0x42, 0x0F, 0x00]
    (imul_r64_r64_imm32_effect_step 0x100000df5 0x4c (by decide) 0xe3 (by decide) 0xf4240)
    (imul_r64_r64_imm32_effect_exact 0x100000df5 0x4c (by decide) 0xe3 (by decide) 0xf4240)

theorem pinneddf5 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opdf5 wide).off (opdf5 wide).raw := by
  change Slice image 0xdf5 [0x4C, 0x69, 0xE3, 0x40, 0x42, 0x0F, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def opdfc (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xdfc [0x49, 0x01, 0xC4]
    (add_r64_r64_effect_step 0x100000dfc 0x49 0xc4 (by decide) (by decide))
    (add_r64_r64_effect_exact 0x100000dfc 0x49 0xc4 (by decide) (by decide))

theorem pinneddfc (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opdfc wide).off (opdfc wide).raw := by
  change Slice image 0xdfc [0x49, 0x01, 0xC4]
  exact sectionAt (by decide +kernel)

noncomputable def opdff (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xdff [0x48, 0xC7, 0xC3, 0xFF, 0xFF, 0xFF, 0xFF]
    (mov_r64_imm32_effect_step 0x100000dff 0x48 0xc3 (by decide) (by decide) (by decide) 0xffffffff)
    (mov_r64_imm32_effect_exact 0x100000dff 0x48 0xc3 (by decide) (by decide) (by decide) 0xffffffff)

theorem pinneddff (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opdff wide).off (opdff wide).raw := by
  change Slice image 0xdff [0x48, 0xC7, 0xC3, 0xFF, 0xFF, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def ope06 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xe06 [0x48, 0x8B, 0x05, 0x9B, 0xE4, 0x02, 0x00]
    (mov_r64_m64_effect_step_data 0x100000e06 0x48 (by decide) 0 (.rip 0x2e49b) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x100000e06 0x48 (by decide) 0 (.rip 0x2e49b) (by decide) (by decide) (by decide))

theorem pinnede06 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (ope06 wide).off (ope06 wide).raw := by
  change Slice image 0xe06 [0x48, 0x8B, 0x05, 0x9B, 0xE4, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def ope0d (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xe0d [0x48, 0x85, 0xC0]
    (test_r64_r64_effect_step 0x100000e0d 0x48 0xc0 (by decide) (by decide))
    (test_r64_r64_effect_exact 0x100000e0d 0x48 0xc0 (by decide) (by decide))

theorem pinnede0d (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (ope0d wide).off (ope0d wide).raw := by
  change Slice image 0xe0d [0x48, 0x85, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def ope10 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xe10 [0x75, 0x44]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000e10)
      (jcc_rel8_effect_step 0x100000e10 5 0x44) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000e10)
      (jcc_rel8_effect_exact 0x100000e10 5 0x44) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinnede10 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (ope10 wide).off (ope10 wide).raw := by
  change Slice image 0xe10 [0x75, 0x44]
  exact sectionAt (by decide +kernel)

noncomputable def ope12 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xe12 [0x8B, 0x05, 0xAC, 0xE4, 0x02, 0x00]
    (mov_r32_m32_low_effect_step_data 0x100000e12 0 (.rip 0x2e4ac) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x100000e12 0 (.rip 0x2e4ac) (by decide) (by decide) (by decide))

theorem pinnede12 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (ope12 wide).off (ope12 wide).raw := by
  change Slice image 0xe12 [0x8B, 0x05, 0xAC, 0xE4, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def ope18 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xe18 [0x83, 0xF8, 0x03]
    (cmp_r32_imm8_effect_step 0x100000e18 0xf8 0x3 (by decide) (by decide))
    (cmp_r32_imm8_effect_exact 0x100000e18 0xf8 0x3 (by decide) (by decide))

theorem pinnede18 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (ope18 wide).off (ope18 wide).raw := by
  change Slice image 0xe18 [0x83, 0xF8, 0x03]
  exact sectionAt (by decide +kernel)

noncomputable def ope1b [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xe1b [0x0F, 0x84, 0xB7, 0x00, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000e1b)
      (jcc_rel32_effect_step 0x100000e1b 4 0xb7) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000e1b)
      (jcc_rel32_effect_exact 0x100000e1b 4 0xb7) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinnede1b [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (ope1b wide).off (ope1b wide).raw := by
  change Slice image 0xe1b [0x0F, 0x84, 0xB7, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def ope21 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xe21 [0xA9, 0xFB, 0xFF, 0xFF, 0xFF]
    (test_eax_imm32_effect_step 0x100000e21 0xfffffffb)
    (test_eax_imm32_effect_exact 0x100000e21 0xfffffffb)

theorem pinnede21 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (ope21 wide).off (ope21 wide).raw := by
  change Slice image 0xe21 [0xA9, 0xFB, 0xFF, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def ope26 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xe26 [0x0F, 0x84, 0xAE, 0x00, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000e26)
      (jcc_rel32_effect_step 0x100000e26 4 0xae) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000e26)
      (jcc_rel32_effect_exact 0x100000e26 4 0xae) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinnede26 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (ope26 wide).off (ope26 wide).raw := by
  change Slice image 0xe26 [0x0F, 0x84, 0xAE, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def ope2c [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xe2c [0xE8, 0x2C, 0xF9, 0xFF, 0xFF]
    (call_rel32_effect_step_data 0x100000e2c 0xfffff92c (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x100000e2c 0xfffff92c (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinnede2c [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (ope2c wide).off (ope2c wide).raw := by
  change Slice image 0xe2c [0xE8, 0x2C, 0xF9, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def ope31 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xe31 [0x85, 0xC0]
    (test_r32_r32_effect_step 0x100000e31 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x100000e31 0xc0 (by decide))

theorem pinnede31 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (ope31 wide).off (ope31 wide).raw := by
  change Slice image 0xe31 [0x85, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def ope33 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xe33 [0x0F, 0x88, 0xA1, 0x00, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000e33)
      (jcc_rel32_effect_step 0x100000e33 8 0xa1) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000e33)
      (jcc_rel32_effect_exact 0x100000e33 8 0xa1) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinnede33 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (ope33 wide).off (ope33 wide).raw := by
  change Slice image 0xe33 [0x0F, 0x88, 0xA1, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def ope39 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xe39 [0xE8, 0x26, 0xF3, 0xFF, 0xFF]
    (call_rel32_effect_step_data 0x100000e39 0xfffff326 (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x100000e39 0xfffff326 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinnede39 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (ope39 wide).off (ope39 wide).raw := by
  change Slice image 0xe39 [0xE8, 0x26, 0xF3, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def ope3e (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xe3e [0x4C, 0x39, 0xE0]
    (cmp_r64_r64_effect_step 0x100000e3e 0x4c 0xe0 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x100000e3e 0x4c 0xe0 (by decide) (by decide))

theorem pinnede3e (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (ope3e wide).off (ope3e wide).raw := by
  change Slice image 0xe3e [0x4C, 0x39, 0xE0]
  exact sectionAt (by decide +kernel)

noncomputable def ope41 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xe41 [0x72, 0xC3]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000e41)
      (jcc_rel8_effect_step 0x100000e41 2 0xc3) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000e41)
      (jcc_rel8_effect_exact 0x100000e41 2 0xc3) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinnede41 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (ope41 wide).off (ope41 wide).raw := by
  change Slice image 0xe41 [0x72, 0xC3]
  exact sectionAt (by decide +kernel)

noncomputable def ope43 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xe43 [0x48, 0x8D, 0x05, 0x87, 0x65, 0x02, 0x00]
    (lea_r64_effect_step 0x100000e43 0x48 (by decide) 0 (.rip 0x26587) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100000e43 0x48 (by decide) 0 (.rip 0x26587) (by decide) (by decide) (by decide))

theorem pinnede43 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (ope43 wide).off (ope43 wide).raw := by
  change Slice image 0xe43 [0x48, 0x8D, 0x05, 0x87, 0x65, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def ope4a [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xe4a [0x48, 0x89, 0x05, 0xAF, 0xD1, 0x02, 0x00]
    (mov_m64_r64_effect_step_data 0x100000e4a 0x48 (by decide) 0 (.rip 0x2d1af) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x100000e4a 0x48 (by decide) 0 (.rip 0x2d1af) (by decide) (by decide) (by decide))

theorem pinnede4a [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (ope4a wide).off (ope4a wide).raw := by
  change Slice image 0xe4a [0x48, 0x89, 0x05, 0xAF, 0xD1, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def ope51 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xe51 [0xE9, 0x84, 0x00, 0x00, 0x00]
    (jmp_rel32_effect_step_data 0x100000e51 0x84 (Nat.lt_of_lt_of_le (by decide) wide))
    (jmp_rel32_effect_exact_data 0x100000e51 0x84 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinnede51 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (ope51 wide).off (ope51 wide).raw := by
  change Slice image 0xe51 [0xE9, 0x84, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def ope56 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xe56 [0x4C, 0x39, 0xF8]
    (cmp_r64_r64_effect_step 0x100000e56 0x4c 0xf8 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x100000e56 0x4c 0xf8 (by decide) (by decide))

theorem pinnede56 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (ope56 wide).off (ope56 wide).raw := by
  change Slice image 0xe56 [0x4C, 0x39, 0xF8]
  exact sectionAt (by decide +kernel)

noncomputable def ope59 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xe59 [0x4C, 0x89, 0xFB]
    (mov_r64_r64_effect_step 0x100000e59 0x4c 0xfb (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100000e59 0x4c 0xfb (by decide) (by decide))

theorem pinnede59 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (ope59 wide).off (ope59 wide).raw := by
  change Slice image 0xe59 [0x4C, 0x89, 0xFB]
  exact sectionAt (by decide +kernel)

noncomputable def ope5c (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xe5c [0x48, 0x0F, 0x42, 0xD8]
    (StepEffect.atFlags fun c => (cmov_r64_r64_effect_step 0x100000e5c 2 0x48 (by decide) 0xd8 (by decide) c))
    (StepExact.atFlags fun c => (cmov_r64_r64_effect_exact 0x100000e5c 2 0x48 (by decide) 0xd8 (by decide) c))

theorem pinnede5c (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (ope5c wide).off (ope5c wide).raw := by
  change Slice image 0xe5c [0x48, 0x0F, 0x42, 0xD8]
  exact sectionAt (by decide +kernel)

noncomputable def ope60 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xe60 [0x48, 0x8B, 0x0D, 0x49, 0xE4, 0x02, 0x00]
    (mov_r64_m64_effect_step_data 0x100000e60 0x48 (by decide) 1 (.rip 0x2e449) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x100000e60 0x48 (by decide) 1 (.rip 0x2e449) (by decide) (by decide) (by decide))

theorem pinnede60 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (ope60 wide).off (ope60 wide).raw := by
  change Slice image 0xe60 [0x48, 0x8B, 0x0D, 0x49, 0xE4, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def ope67 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xe67 [0x4D, 0x85, 0xFF]
    (test_r64_r64_effect_step 0x100000e67 0x4d 0xff (by decide) (by decide))
    (test_r64_r64_effect_exact 0x100000e67 0x4d 0xff (by decide) (by decide))

theorem pinnede67 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (ope67 wide).off (ope67 wide).raw := by
  change Slice image 0xe67 [0x4D, 0x85, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def ope6a [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xe6a [0x74, 0x1F]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000e6a)
      (jcc_rel8_effect_step 0x100000e6a 4 0x1f) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000e6a)
      (jcc_rel8_effect_exact 0x100000e6a 4 0x1f) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinnede6a [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (ope6a wide).off (ope6a wide).raw := by
  change Slice image 0xe6a [0x74, 0x1F]
  exact sectionAt (by decide +kernel)

noncomputable def ope6c (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xe6c [0x31, 0xD2]
    (xor_r32_r32_effect_step 0x100000e6c 0xd2 (by decide))
    (xor_r32_r32_effect_exact 0x100000e6c 0xd2 (by decide))

theorem pinnede6c (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (ope6c wide).off (ope6c wide).raw := by
  change Slice image 0xe6c [0x31, 0xD2]
  exact sectionAt (by decide +kernel)

noncomputable def ope6e (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xe6e [0x48, 0x8D, 0x35, 0xAB, 0xE4, 0x04, 0x00]
    (lea_r64_effect_step 0x100000e6e 0x48 (by decide) 6 (.rip 0x4e4ab) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100000e6e 0x48 (by decide) 6 (.rip 0x4e4ab) (by decide) (by decide) (by decide))

theorem pinnede6e (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (ope6e wide).off (ope6e wide).raw := by
  change Slice image 0xe6e [0x48, 0x8D, 0x35, 0xAB, 0xE4, 0x04, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def ope75 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xe75 [0x8D, 0x3C, 0x11]
    (lea_r32_effect_step 0x100000e75 7 (.sib 1 (some 2) 0 .none) (by decide) (by decide) (by decide))
    (lea_r32_effect_exact 0x100000e75 7 (.sib 1 (some 2) 0 .none) (by decide) (by decide) (by decide))

theorem pinnede75 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (ope75 wide).off (ope75 wide).raw := by
  change Slice image 0xe75 [0x8D, 0x3C, 0x11]
  exact sectionAt (by decide +kernel)

noncomputable def ope78 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xe78 [0x0F, 0xB7, 0xFF]
    (movzx_r32_r16_effect_step 0x100000e78 0xff (by decide))
    (movzx_r32_r16_effect_exact 0x100000e78 0xff (by decide))

theorem pinnede78 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (ope78 wide).off (ope78 wide).raw := by
  change Slice image 0xe78 [0x0F, 0xB7, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def ope7b [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xe7b [0x40, 0x8A, 0x3C, 0x37]
    (mov_r8_m8_rex_effect_step_data 0x100000e7b 0x40 (by decide) 7 (.sib 7 (some 6) 0 .none) (by decide) (by decide) (by decide))
    (mov_r8_m8_rex_effect_exact_data 0x100000e7b 0x40 (by decide) 7 (.sib 7 (some 6) 0 .none) (by decide) (by decide) (by decide))

theorem pinnede7b [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (ope7b wide).off (ope7b wide).raw := by
  change Slice image 0xe7b [0x40, 0x8A, 0x3C, 0x37]
  exact sectionAt (by decide +kernel)

noncomputable def ope7f [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xe7f [0x41, 0x88, 0x3C, 0x16]
    (mov_m8_r8_rex_effect_step_data 0x100000e7f 0x41 (by decide) 7 (.sib 14 (some 2) 0 .none) (by decide) (by decide) (by decide))
    (mov_m8_r8_rex_effect_exact_data 0x100000e7f 0x41 (by decide) 7 (.sib 14 (some 2) 0 .none) (by decide) (by decide) (by decide))

theorem pinnede7f [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (ope7f wide).off (ope7f wide).raw := by
  change Slice image 0xe7f [0x41, 0x88, 0x3C, 0x16]
  exact sectionAt (by decide +kernel)

noncomputable def ope83 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xe83 [0x48, 0xFF, 0xC2]
    (inc_r64_effect_step 0x100000e83 0x48 0xc2 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x100000e83 0x48 0xc2 (by decide) (by decide) (by decide))

theorem pinnede83 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (ope83 wide).off (ope83 wide).raw := by
  change Slice image 0xe83 [0x48, 0xFF, 0xC2]
  exact sectionAt (by decide +kernel)

noncomputable def ope86 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xe86 [0x48, 0x39, 0xD3]
    (cmp_r64_r64_effect_step 0x100000e86 0x48 0xd3 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x100000e86 0x48 0xd3 (by decide) (by decide))

theorem pinnede86 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (ope86 wide).off (ope86 wide).raw := by
  change Slice image 0xe86 [0x48, 0x39, 0xD3]
  exact sectionAt (by decide +kernel)

noncomputable def ope89 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xe89 [0x75, 0xEA]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000e89)
      (jcc_rel8_effect_step 0x100000e89 5 0xea) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000e89)
      (jcc_rel8_effect_exact 0x100000e89 5 0xea) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinnede89 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (ope89 wide).off (ope89 wide).raw := by
  change Slice image 0xe89 [0x75, 0xEA]
  exact sectionAt (by decide +kernel)

noncomputable def ope8b (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xe8b [0x01, 0xD9]
    (add_r32_r32_effect_step 0x100000e8b 0xd9 (by decide))
    (add_r32_r32_effect_exact 0x100000e8b 0xd9 (by decide))

theorem pinnede8b (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (ope8b wide).off (ope8b wide).raw := by
  change Slice image 0xe8b [0x01, 0xD9]
  exact sectionAt (by decide +kernel)

noncomputable def ope8d (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xe8d [0x0F, 0xB7, 0xC9]
    (movzx_r32_r16_effect_step 0x100000e8d 0xc9 (by decide))
    (movzx_r32_r16_effect_exact 0x100000e8d 0xc9 (by decide))

theorem pinnede8d (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (ope8d wide).off (ope8d wide).raw := by
  change Slice image 0xe8d [0x0F, 0xB7, 0xC9]
  exact sectionAt (by decide +kernel)

noncomputable def ope90 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xe90 [0x48, 0x89, 0x0D, 0x19, 0xE4, 0x02, 0x00]
    (mov_m64_r64_effect_step_data 0x100000e90 0x48 (by decide) 1 (.rip 0x2e419) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x100000e90 0x48 (by decide) 1 (.rip 0x2e419) (by decide) (by decide) (by decide))

theorem pinnede90 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (ope90 wide).off (ope90 wide).raw := by
  change Slice image 0xe90 [0x48, 0x89, 0x0D, 0x19, 0xE4, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def ope97 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xe97 [0x48, 0x89, 0xC1]
    (mov_r64_r64_effect_step 0x100000e97 0x48 0xc1 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100000e97 0x48 0xc1 (by decide) (by decide))

theorem pinnede97 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (ope97 wide).off (ope97 wide).raw := by
  change Slice image 0xe97 [0x48, 0x89, 0xC1]
  exact sectionAt (by decide +kernel)

noncomputable def ope9a (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xe9a [0x48, 0x29, 0xD9]
    (sub_r64_r64_effect_step 0x100000e9a 0x48 0xd9 (by decide) (by decide))
    (sub_r64_r64_effect_exact 0x100000e9a 0x48 0xd9 (by decide) (by decide))

theorem pinnede9a (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (ope9a wide).off (ope9a wide).raw := by
  change Slice image 0xe9a [0x48, 0x29, 0xD9]
  exact sectionAt (by decide +kernel)

noncomputable def ope9d [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xe9d [0x48, 0x89, 0x0D, 0x04, 0xE4, 0x02, 0x00]
    (mov_m64_r64_effect_step_data 0x100000e9d 0x48 (by decide) 1 (.rip 0x2e404) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x100000e9d 0x48 (by decide) 1 (.rip 0x2e404) (by decide) (by decide) (by decide))

theorem pinnede9d [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (ope9d wide).off (ope9d wide).raw := by
  change Slice image 0xe9d [0x48, 0x89, 0x0D, 0x04, 0xE4, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def opea4 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xea4 [0x48, 0x05, 0xB3, 0x05, 0xFF, 0xFF]
    (add_rax_imm32_effect_step 0x100000ea4 0x48 0xffff05b3 (by decide))
    (add_rax_imm32_effect_exact 0x100000ea4 0x48 0xffff05b3 (by decide))

theorem pinnedea4 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opea4 wide).off (opea4 wide).raw := by
  change Slice image 0xea4 [0x48, 0x05, 0xB3, 0x05, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def opeaa (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xeaa [0x48, 0x3D, 0xB3, 0x05, 0x00, 0x00]
    (cmp_rax_imm32_effect_step 0x100000eaa 0x48 0x5b3 (by decide))
    (cmp_rax_imm32_effect_exact 0x100000eaa 0x48 0x5b3 (by decide))

theorem pinnedeaa (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opeaa wide).off (opeaa wide).raw := by
  change Slice image 0xeaa [0x48, 0x3D, 0xB3, 0x05, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def opeb0 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xeb0 [0x77, 0x28]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000eb0)
      (jcc_rel8_effect_step 0x100000eb0 7 0x28) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000eb0)
      (jcc_rel8_effect_exact 0x100000eb0 7 0x28) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinnedeb0 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opeb0 wide).off (opeb0 wide).raw := by
  change Slice image 0xeb0 [0x77, 0x28]
  exact sectionAt (by decide +kernel)

noncomputable def opeb2 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xeb2 [0x48, 0x81, 0xC1, 0xFF, 0xFF, 0xFE, 0xFF]
    (add_r64_imm32_effect_step 0x100000eb2 0x48 0xc1 0xfffeffff (by decide) (by decide) (by decide))
    (add_r64_imm32_effect_exact 0x100000eb2 0x48 0xc1 0xfffeffff (by decide) (by decide) (by decide))

theorem pinnedeb2 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opeb2 wide).off (opeb2 wide).raw := by
  change Slice image 0xeb2 [0x48, 0x81, 0xC1, 0xFF, 0xFF, 0xFE, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def opeb9 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xeb9 [0x48, 0x81, 0xF9, 0x4C, 0xFA, 0xFF, 0xFF]
    (cmp_r64_imm32_effect_step 0x100000eb9 0x48 0xf9 0xfffffa4c (by decide) (by decide) (by decide))
    (cmp_r64_imm32_effect_exact 0x100000eb9 0x48 0xf9 0xfffffa4c (by decide) (by decide) (by decide))

theorem pinnedeb9 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opeb9 wide).off (opeb9 wide).raw := by
  change Slice image 0xeb9 [0x48, 0x81, 0xF9, 0x4C, 0xFA, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def opec0 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xec0 [0x73, 0x18]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000ec0)
      (jcc_rel8_effect_step 0x100000ec0 3 0x18) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000ec0)
      (jcc_rel8_effect_exact 0x100000ec0 3 0x18) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinnedec0 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opec0 wide).off (opec0 wide).raw := by
  change Slice image 0xec0 [0x73, 0x18]
  exact sectionAt (by decide +kernel)

noncomputable def opec2 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xec2 [0x8B, 0x3D, 0xF4, 0xE3, 0x02, 0x00]
    (mov_r32_m32_low_effect_step_data 0x100000ec2 7 (.rip 0x2e3f4) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x100000ec2 7 (.rip 0x2e3f4) (by decide) (by decide) (by decide))

theorem pinnedec2 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opec2 wide).off (opec2 wide).raw := by
  change Slice image 0xec2 [0x8B, 0x3D, 0xF4, 0xE3, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def opec8 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xec8 [0xBE, 0x10, 0x00, 0x00, 0x00]
    (mov_r32_imm32_effect_step 0x100000ec8 0xbe (by decide) 0x10)
    (mov_r32_imm32_effect_exact 0x100000ec8 0xbe (by decide) 0x10)

theorem pinnedec8 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opec8 wide).off (opec8 wide).raw := by
  change Slice image 0xec8 [0xBE, 0x10, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def opecd (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xecd [0x31, 0xD2]
    (xor_r32_r32_effect_step 0x100000ecd 0xd2 (by decide))
    (xor_r32_r32_effect_exact 0x100000ecd 0xd2 (by decide))

theorem pinnedecd (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opecd wide).off (opecd wide).raw := by
  change Slice image 0xecd [0x31, 0xD2]
  exact sectionAt (by decide +kernel)

noncomputable def opecf (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xecf [0x31, 0xC9]
    (xor_r32_r32_effect_step 0x100000ecf 0xc9 (by decide))
    (xor_r32_r32_effect_exact 0x100000ecf 0xc9 (by decide))

theorem pinnedecf (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opecf wide).off (opecf wide).raw := by
  change Slice image 0xecf [0x31, 0xC9]
  exact sectionAt (by decide +kernel)

noncomputable def oped1 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xed1 [0xE8, 0x1E, 0xF5, 0xFF, 0xFF]
    (call_rel32_effect_step_data 0x100000ed1 0xfffff51e (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x100000ed1 0xfffff51e (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinneded1 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (oped1 wide).off (oped1 wide).raw := by
  change Slice image 0xed1 [0xE8, 0x1E, 0xF5, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def oped6 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xed6 [0xEB, 0x02]
    (jmp_rel8_effect_step_data 0x100000ed6 0x2 (Nat.lt_of_lt_of_le (by decide) wide))
    (jmp_rel8_effect_exact_data 0x100000ed6 0x2 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinneded6 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (oped6 wide).off (oped6 wide).raw := by
  change Slice image 0xed6 [0xEB, 0x02]
  exact sectionAt (by decide +kernel)

noncomputable def oped8 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xed8 [0x31, 0xDB]
    (xor_r32_r32_effect_step 0x100000ed8 0xdb (by decide))
    (xor_r32_r32_effect_exact 0x100000ed8 0xdb (by decide))

theorem pinneded8 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (oped8 wide).off (oped8 wide).raw := by
  change Slice image 0xed8 [0x31, 0xDB]
  exact sectionAt (by decide +kernel)

noncomputable def opeda (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xeda [0x48, 0x89, 0xD8]
    (mov_r64_r64_effect_step 0x100000eda 0x48 0xd8 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100000eda 0x48 0xd8 (by decide) (by decide))

theorem pinnededa (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opeda wide).off (opeda wide).raw := by
  change Slice image 0xeda [0x48, 0x89, 0xD8]
  exact sectionAt (by decide +kernel)

noncomputable def opedd [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xedd [0x5B]
    (pop_r64_effect_step_data 0x100000edd 0x5b (by decide) (by decide))
    (pop_r64_effect_exact_data 0x100000edd 0x5b (by decide))

theorem pinnededd [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opedd wide).off (opedd wide).raw := by
  change Slice image 0xedd [0x5B]
  exact sectionAt (by decide +kernel)

noncomputable def opede [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xede [0x41, 0x5C]
    (pop_r64_rex_effect_step_data 0x100000ede 0x41 0x5c (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x100000ede 0x41 0x5c (by decide) (by decide))

theorem pinnedede [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opede wide).off (opede wide).raw := by
  change Slice image 0xede [0x41, 0x5C]
  exact sectionAt (by decide +kernel)

noncomputable def opee0 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xee0 [0x41, 0x5E]
    (pop_r64_rex_effect_step_data 0x100000ee0 0x41 0x5e (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x100000ee0 0x41 0x5e (by decide) (by decide))

theorem pinnedee0 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opee0 wide).off (opee0 wide).raw := by
  change Slice image 0xee0 [0x41, 0x5E]
  exact sectionAt (by decide +kernel)

noncomputable def opee2 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xee2 [0x41, 0x5F]
    (pop_r64_rex_effect_step_data 0x100000ee2 0x41 0x5f (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x100000ee2 0x41 0x5f (by decide) (by decide))

theorem pinnedee2 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opee2 wide).off (opee2 wide).raw := by
  change Slice image 0xee2 [0x41, 0x5F]
  exact sectionAt (by decide +kernel)

noncomputable def opee4 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xee4 [0x5D]
    (pop_r64_effect_step_data 0x100000ee4 0x5d (by decide) (by decide))
    (pop_r64_effect_exact_data 0x100000ee4 0x5d (by decide))

theorem pinnedee4 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opee4 wide).off (opee4 wide).raw := by
  change Slice image 0xee4 [0x5D]
  exact sectionAt (by decide +kernel)

noncomputable def opee5 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xee5 [0xC3]
    (ret_effect_step_data 0x100000ee5)
    (ret_effect_exact_data 0x100000ee5)

theorem pinnedee5 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opee5 wide).off (opee5 wide).raw := by
  change Slice image 0xee5 [0xC3]
  exact sectionAt (by decide +kernel)

end JobChannel.HTTPS.Agent.ServiceElf.Ops
