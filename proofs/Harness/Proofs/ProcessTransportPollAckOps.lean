import Harness.Proofs.ServiceElfSteps
import X86Proofs.Instructions.Add.Generated.RM.Triple
import X86Proofs.Instructions.Branch.Triple
import X86Proofs.Instructions.Call.Triple
import X86Proofs.Instructions.Cmp.Generated.MR.Triple
import X86Proofs.Instructions.Cmp.Generated.RR.Triple
import X86Proofs.Instructions.Lea.Triple
import X86Proofs.Instructions.Mov.Generated.MImm32C7.Triple
import X86Proofs.Instructions.Mov.Generated.MR.Triple
import X86Proofs.Instructions.Mov.Generated.RM.Triple
import X86Proofs.Instructions.Mov.Triple
import X86Proofs.Instructions.MovLoad.Triple
import X86Proofs.Instructions.MovStore.Triple
import X86Proofs.Instructions.Pop.Triple
import X86Proofs.Instructions.Push.Triple
import X86Proofs.Instructions.Sub.Generated.MR.Triple
import X86Proofs.Instructions.Sub.Generated.RR.Triple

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

noncomputable def opef7 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xef7 [0x8B, 0x0D, 0xC3, 0xE3, 0x02, 0x00]
    (mov_r32_m32_low_effect_step_data 0x100000ef7 1 (.rip 0x2e3c3) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x100000ef7 1 (.rip 0x2e3c3) (by decide) (by decide) (by decide))

theorem pinnedef7 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opef7 wide).off (opef7 wide).raw := by
  change Slice image 0xef7 [0x8B, 0x0D, 0xC3, 0xE3, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def opefd (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xefd [0x89, 0xF8]
    (mov_r32_r32_effect_step 0x100000efd 0xf8 (by decide))
    (mov_r32_r32_effect_exact 0x100000efd 0xf8 (by decide))

theorem pinnedefd (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opefd wide).off (opefd wide).raw := by
  change Slice image 0xefd [0x89, 0xF8]
  exact sectionAt (by decide +kernel)

noncomputable def opeff (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xeff [0x29, 0xC8]
    (sub_r32_r32_effect_step 0x100000eff 0xc8 (by decide))
    (sub_r32_r32_effect_exact 0x100000eff 0xc8 (by decide))

theorem pinnedeff (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opeff wide).off (opeff wide).raw := by
  change Slice image 0xeff [0x29, 0xC8]
  exact sectionAt (by decide +kernel)

noncomputable def opf01 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xf01 [0x74, 0x73]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000f01)
      (jcc_rel8_effect_step 0x100000f01 4 0x73) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000f01)
      (jcc_rel8_effect_exact 0x100000f01 4 0x73) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinnedf01 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opf01 wide).off (opf01 wide).raw := by
  change Slice image 0xf01 [0x74, 0x73]
  exact sectionAt (by decide +kernel)

noncomputable def opf03 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xf03 [0x8B, 0x15, 0xB3, 0xE3, 0x02, 0x00]
    (mov_r32_m32_low_effect_step_data 0x100000f03 2 (.rip 0x2e3b3) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x100000f03 2 (.rip 0x2e3b3) (by decide) (by decide) (by decide))

theorem pinnedf03 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opf03 wide).off (opf03 wide).raw := by
  change Slice image 0xf03 [0x8B, 0x15, 0xB3, 0xE3, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def opf09 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xf09 [0x29, 0xCA]
    (sub_r32_r32_effect_step 0x100000f09 0xca (by decide))
    (sub_r32_r32_effect_exact 0x100000f09 0xca (by decide))

theorem pinnedf09 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opf09 wide).off (opf09 wide).raw := by
  change Slice image 0xf09 [0x29, 0xCA]
  exact sectionAt (by decide +kernel)

noncomputable def opf0b (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xf0b [0x39, 0xD0]
    (cmp_r32_r32_effect_step 0x100000f0b 0xd0 (by decide))
    (cmp_r32_r32_effect_exact 0x100000f0b 0xd0 (by decide))

theorem pinnedf0b (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opf0b wide).off (opf0b wide).raw := by
  change Slice image 0xf0b [0x39, 0xD0]
  exact sectionAt (by decide +kernel)

noncomputable def opf0d [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xf0d [0x77, 0x67]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000f0d)
      (jcc_rel8_effect_step 0x100000f0d 7 0x67) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000f0d)
      (jcc_rel8_effect_exact 0x100000f0d 7 0x67) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinnedf0d [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opf0d wide).off (opf0d wide).raw := by
  change Slice image 0xf0d [0x77, 0x67]
  exact sectionAt (by decide +kernel)

noncomputable def opf0f [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xf0f [0x55]
    (push_r64_effect_step_data 0x100000f0f 0x55 (by decide))
    (push_r64_effect_exact_data 0x100000f0f 0x55 (by decide))

theorem pinnedf0f [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opf0f wide).off (opf0f wide).raw := by
  change Slice image 0xf0f [0x55]
  exact sectionAt (by decide +kernel)

noncomputable def opf10 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xf10 [0x48, 0x89, 0xE5]
    (mov_r64_r64_effect_step 0x100000f10 0x48 0xe5 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100000f10 0x48 0xe5 (by decide) (by decide))

theorem pinnedf10 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opf10 wide).off (opf10 wide).raw := by
  change Slice image 0xf10 [0x48, 0x89, 0xE5]
  exact sectionAt (by decide +kernel)

noncomputable def opf13 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xf13 [0x41, 0x56]
    (push_r64_rex_effect_step_data 0x100000f13 0x41 0x56 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x100000f13 0x41 0x56 (by decide) (by decide))

theorem pinnedf13 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opf13 wide).off (opf13 wide).raw := by
  change Slice image 0xf13 [0x41, 0x56]
  exact sectionAt (by decide +kernel)

noncomputable def opf15 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xf15 [0x53]
    (push_r64_effect_step_data 0x100000f15 0x53 (by decide))
    (push_r64_effect_exact_data 0x100000f15 0x53 (by decide))

theorem pinnedf15 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opf15 wide).off (opf15 wide).raw := by
  change Slice image 0xf15 [0x53]
  exact sectionAt (by decide +kernel)

noncomputable def opf16 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xf16 [0x89, 0xFB]
    (mov_r32_r32_effect_step 0x100000f16 0xfb (by decide))
    (mov_r32_r32_effect_exact 0x100000f16 0xfb (by decide))

theorem pinnedf16 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opf16 wide).off (opf16 wide).raw := by
  change Slice image 0xf16 [0x89, 0xFB]
  exact sectionAt (by decide +kernel)

noncomputable def opf18 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xf18 [0x41, 0x89, 0xC6]
    (mov_r32_r32_rex_effect_step 0x100000f18 0x41 0xc6 (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x100000f18 0x41 0xc6 (by decide) (by decide))

theorem pinnedf18 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opf18 wide).off (opf18 wide).raw := by
  change Slice image 0xf18 [0x41, 0x89, 0xC6]
  exact sectionAt (by decide +kernel)

noncomputable def opf1b (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xf1b [0x48, 0x8D, 0x3D, 0xFE, 0xE3, 0x02, 0x00]
    (lea_r64_effect_step 0x100000f1b 0x48 (by decide) 7 (.rip 0x2e3fe) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100000f1b 0x48 (by decide) 7 (.rip 0x2e3fe) (by decide) (by decide) (by decide))

theorem pinnedf1b (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opf1b wide).off (opf1b wide).raw := by
  change Slice image 0xf1b [0x48, 0x8D, 0x3D, 0xFE, 0xE3, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def opf22 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xf22 [0x4A, 0x8D, 0x34, 0x37]
    (lea_r64_effect_step 0x100000f22 0x4a (by decide) 6 (.sib 7 (some 14) 0 .none) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100000f22 0x4a (by decide) 6 (.sib 7 (some 14) 0 .none) (by decide) (by decide) (by decide))

theorem pinnedf22 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opf22 wide).off (opf22 wide).raw := by
  change Slice image 0xf22 [0x4A, 0x8D, 0x34, 0x37]
  exact sectionAt (by decide +kernel)

noncomputable def opf26 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xf26 [0x48, 0x8B, 0x15, 0x73, 0xE3, 0x02, 0x00]
    (mov_r64_m64_effect_step_data 0x100000f26 0x48 (by decide) 2 (.rip 0x2e373) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x100000f26 0x48 (by decide) 2 (.rip 0x2e373) (by decide) (by decide) (by decide))

theorem pinnedf26 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opf26 wide).off (opf26 wide).raw := by
  change Slice image 0xf26 [0x48, 0x8B, 0x15, 0x73, 0xE3, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def opf2d (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xf2d [0x4C, 0x29, 0xF2]
    (sub_r64_r64_effect_step 0x100000f2d 0x4c 0xf2 (by decide) (by decide))
    (sub_r64_r64_effect_exact 0x100000f2d 0x4c 0xf2 (by decide) (by decide))

theorem pinnedf2d (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opf2d wide).off (opf2d wide).raw := by
  change Slice image 0xf2d [0x4C, 0x29, 0xF2]
  exact sectionAt (by decide +kernel)

noncomputable def opf30 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xf30 [0xE8, 0x0A, 0xF1, 0xFF, 0xFF]
    (call_rel32_effect_step_data 0x100000f30 0xfffff10a (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x100000f30 0xfffff10a (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinnedf30 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opf30 wide).off (opf30 wide).raw := by
  change Slice image 0xf30 [0xE8, 0x0A, 0xF1, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def opf35 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xf35 [0x4C, 0x29, 0x35, 0x64, 0xE3, 0x02, 0x00]
    (sub_m64_r64_effect_step_data 0x100000f35 0x4c (by decide) 6 (.rip 0x2e364) (by decide) (by decide) (by decide))
    (sub_m64_r64_effect_exact_data 0x100000f35 0x4c (by decide) 6 (.rip 0x2e364) (by decide) (by decide) (by decide))

theorem pinnedf35 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opf35 wide).off (opf35 wide).raw := by
  change Slice image 0xf35 [0x4C, 0x29, 0x35, 0x64, 0xE3, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def opf3c [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xf3c [0x89, 0x1D, 0x7E, 0xE3, 0x02, 0x00]
    (mov_m32_r32_low_effect_step_data 0x100000f3c 3 (.rip 0x2e37e) (by decide) (by decide) (by decide))
    (mov_m32_r32_low_effect_exact_data 0x100000f3c 3 (.rip 0x2e37e) (by decide) (by decide) (by decide))

theorem pinnedf3c [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opf3c wide).off (opf3c wide).raw := by
  change Slice image 0xf3c [0x89, 0x1D, 0x7E, 0xE3, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def opf42 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xf42 [0xC7, 0x05, 0x7C, 0xE3, 0x02, 0x00, 0x00, 0x00, 0x00, 0x00]
    (mov_m32_imm32_effect_step_data 0x100000f42 (.rip 0x2e37c) (by decide) (by decide) (by decide) 0x0)
    (mov_m32_imm32_effect_exact_data 0x100000f42 (.rip 0x2e37c) (by decide) (by decide) (by decide) 0x0)

theorem pinnedf42 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opf42 wide).off (opf42 wide).raw := by
  change Slice image 0xf42 [0xC7, 0x05, 0x7C, 0xE3, 0x02, 0x00, 0x00, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def opf4c [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xf4c [0x48, 0xC7, 0x05, 0x79, 0xE3, 0x02, 0x00, 0x00, 0xC2, 0xEB, 0x0B]
    (mov_m64_imm32_effect_step_data 0x100000f4c 0x48 (by decide) (.rip 0x2e379) (by decide) (by decide) (by decide) 0xbebc200)
    (mov_m64_imm32_effect_exact_data 0x100000f4c 0x48 (by decide) (.rip 0x2e379) (by decide) (by decide) (by decide) 0xbebc200)

theorem pinnedf4c [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opf4c wide).off (opf4c wide).raw := by
  change Slice image 0xf4c [0x48, 0xC7, 0x05, 0x79, 0xE3, 0x02, 0x00, 0x00, 0xC2, 0xEB, 0x0B]
  exact sectionAt (by decide +kernel)

noncomputable def opf57 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xf57 [0x39, 0x1D, 0x5F, 0xE3, 0x02, 0x00]
    (cmp_m32_r32_effect_step_data 0x100000f57 3 (.rip 0x2e35f) (by decide) (by decide) (by decide))
    (cmp_m32_r32_effect_exact_data 0x100000f57 3 (.rip 0x2e35f) (by decide) (by decide) (by decide))

theorem pinnedf57 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opf57 wide).off (opf57 wide).raw := by
  change Slice image 0xf57 [0x39, 0x1D, 0x5F, 0xE3, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def opf5d [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xf5d [0x74, 0x13]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000f5d)
      (jcc_rel8_effect_step 0x100000f5d 4 0x13) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000f5d)
      (jcc_rel8_effect_exact 0x100000f5d 4 0x13) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinnedf5d [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opf5d wide).off (opf5d wide).raw := by
  change Slice image 0xf5d [0x74, 0x13]
  exact sectionAt (by decide +kernel)

noncomputable def opf5f [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xf5f [0xE8, 0x00, 0xF2, 0xFF, 0xFF]
    (call_rel32_effect_step_data 0x100000f5f 0xfffff200 (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x100000f5f 0xfffff200 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinnedf5f [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opf5f wide).off (opf5f wide).raw := by
  change Slice image 0xf5f [0xE8, 0x00, 0xF2, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def opf64 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xf64 [0x48, 0x03, 0x05, 0x65, 0xE3, 0x02, 0x00]
    (add_r64_m64_effect_step_data 0x100000f64 0x48 (by decide) 0 (.rip 0x2e365) (by decide) (by decide) (by decide))
    (add_r64_m64_effect_exact_data 0x100000f64 0x48 (by decide) 0 (.rip 0x2e365) (by decide) (by decide) (by decide))

theorem pinnedf64 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opf64 wide).off (opf64 wide).raw := by
  change Slice image 0xf64 [0x48, 0x03, 0x05, 0x65, 0xE3, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def opf6b [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xf6b [0x48, 0x89, 0x05, 0x9E, 0xF1, 0x05, 0x00]
    (mov_m64_r64_effect_step_data 0x100000f6b 0x48 (by decide) 0 (.rip 0x5f19e) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x100000f6b 0x48 (by decide) 0 (.rip 0x5f19e) (by decide) (by decide) (by decide))

theorem pinnedf6b [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opf6b wide).off (opf6b wide).raw := by
  change Slice image 0xf6b [0x48, 0x89, 0x05, 0x9E, 0xF1, 0x05, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def opf72 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xf72 [0x5B]
    (pop_r64_effect_step_data 0x100000f72 0x5b (by decide) (by decide))
    (pop_r64_effect_exact_data 0x100000f72 0x5b (by decide))

theorem pinnedf72 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opf72 wide).off (opf72 wide).raw := by
  change Slice image 0xf72 [0x5B]
  exact sectionAt (by decide +kernel)

noncomputable def opf73 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xf73 [0x41, 0x5E]
    (pop_r64_rex_effect_step_data 0x100000f73 0x41 0x5e (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x100000f73 0x41 0x5e (by decide) (by decide))

theorem pinnedf73 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opf73 wide).off (opf73 wide).raw := by
  change Slice image 0xf73 [0x41, 0x5E]
  exact sectionAt (by decide +kernel)

noncomputable def opf75 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xf75 [0x5D]
    (pop_r64_effect_step_data 0x100000f75 0x5d (by decide) (by decide))
    (pop_r64_effect_exact_data 0x100000f75 0x5d (by decide))

theorem pinnedf75 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opf75 wide).off (opf75 wide).raw := by
  change Slice image 0xf75 [0x5D]
  exact sectionAt (by decide +kernel)

noncomputable def opf76 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xf76 [0xC3]
    (ret_effect_step_data 0x100000f76)
    (ret_effect_exact_data 0x100000f76)

theorem pinnedf76 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opf76 wide).off (opf76 wide).raw := by
  change Slice image 0xf76 [0xC3]
  exact sectionAt (by decide +kernel)

end JobChannel.HTTPS.Agent.ServiceElf.Ops
