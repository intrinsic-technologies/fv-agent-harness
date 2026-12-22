import Harness.Proofs.ServiceElfSteps
import X86Proofs.Instructions.Add.Generated.Imm8.Triple
import X86Proofs.Instructions.Add.Generated.RM.Triple
import X86Proofs.Instructions.Add.Generated.RR.Triple
import X86Proofs.Instructions.Branch.Triple
import X86Proofs.Instructions.Call.Triple
import X86Proofs.Instructions.Cmov.Generated.RR.Triple
import X86Proofs.Instructions.Cmp.Generated.Imm8.Triple
import X86Proofs.Instructions.Cmp.Generated.M8Imm8.Triple
import X86Proofs.Instructions.Cmp.Generated.R8.Triple
import X86Proofs.Instructions.Cmp.Generated.R8M8.Triple
import X86Proofs.Instructions.Cmp.Generated.RR.Triple
import X86Proofs.Instructions.Dec.Generated.R.Triple
import X86Proofs.Instructions.Imul.Generated.RMImm32.Triple
import X86Proofs.Instructions.Inc.Generated.R.Triple
import X86Proofs.Instructions.Lea.Generated.RM.Triple
import X86Proofs.Instructions.Lea.Triple
import X86Proofs.Instructions.Mov.Generated.M8R8.Triple
import X86Proofs.Instructions.Mov.Generated.MImm32C7.Triple
import X86Proofs.Instructions.Mov.Generated.R8M8.Triple
import X86Proofs.Instructions.Mov.Triple
import X86Proofs.Instructions.MovLoad.Triple
import X86Proofs.Instructions.MovStore.Triple
import X86Proofs.Instructions.Movsx.Generated.RM8.Triple
import X86Proofs.Instructions.Movsx.Generated.RR8.Triple
import X86Proofs.Instructions.Movzx.Generated.RM8.Triple
import X86Proofs.Instructions.Movzx.Generated.RR8.Triple
import X86Proofs.Instructions.Mul.Generated.R.Triple
import X86Proofs.Instructions.Not.Generated.R.Triple
import X86Proofs.Instructions.Or.Generated.R8Imm8.Triple
import X86Proofs.Instructions.Pop.Triple
import X86Proofs.Instructions.Push.Triple
import X86Proofs.Instructions.Sar.Generated.R.Triple
import X86Proofs.Instructions.Shr.Generated.R.Triple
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

noncomputable def op1f [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1f [0x55]
    (push_r64_effect_step_data 0x10000001f 0x55 (by decide))
    (push_r64_effect_exact_data 0x10000001f 0x55 (by decide))

theorem pinned1f [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1f wide).off (op1f wide).raw := by
  change Slice image 0x1f [0x55]
  exact sectionAt (by decide +kernel)

noncomputable def op20 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x20 [0x48, 0x89, 0xE5]
    (mov_r64_r64_effect_step 0x100000020 0x48 0xe5 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100000020 0x48 0xe5 (by decide) (by decide))

theorem pinned20 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op20 wide).off (op20 wide).raw := by
  change Slice image 0x20 [0x48, 0x89, 0xE5]
  exact sectionAt (by decide +kernel)

noncomputable def op23 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x23 [0x48, 0x89, 0xF8]
    (mov_r64_r64_effect_step 0x100000023 0x48 0xf8 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100000023 0x48 0xf8 (by decide) (by decide))

theorem pinned23 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op23 wide).off (op23 wide).raw := by
  change Slice image 0x23 [0x48, 0x89, 0xF8]
  exact sectionAt (by decide +kernel)

noncomputable def op26 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x26 [0x48, 0x85, 0xD2]
    (test_r64_r64_effect_step 0x100000026 0x48 0xd2 (by decide) (by decide))
    (test_r64_r64_effect_exact 0x100000026 0x48 0xd2 (by decide) (by decide))

theorem pinned26 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op26 wide).off (op26 wide).raw := by
  change Slice image 0x26 [0x48, 0x85, 0xD2]
  exact sectionAt (by decide +kernel)

noncomputable def op29 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x29 [0x74, 0x12]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000029)
      (jcc_rel8_effect_step 0x100000029 4 0x12) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000029)
      (jcc_rel8_effect_exact 0x100000029 4 0x12) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned29 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op29 wide).off (op29 wide).raw := by
  change Slice image 0x29 [0x74, 0x12]
  exact sectionAt (by decide +kernel)

noncomputable def op2b (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2b [0x31, 0xC9]
    (xor_r32_r32_effect_step 0x10000002b 0xc9 (by decide))
    (xor_r32_r32_effect_exact 0x10000002b 0xc9 (by decide))

theorem pinned2b (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2b wide).off (op2b wide).raw := by
  change Slice image 0x2b [0x31, 0xC9]
  exact sectionAt (by decide +kernel)

noncomputable def op2d [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2d [0x40, 0x8A, 0x3C, 0x0E]
    (mov_r8_m8_rex_effect_step_data 0x10000002d 0x40 (by decide) 7 (.sib 6 (some 1) 0 .none) (by decide) (by decide) (by decide))
    (mov_r8_m8_rex_effect_exact_data 0x10000002d 0x40 (by decide) 7 (.sib 6 (some 1) 0 .none) (by decide) (by decide) (by decide))

theorem pinned2d [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2d wide).off (op2d wide).raw := by
  change Slice image 0x2d [0x40, 0x8A, 0x3C, 0x0E]
  exact sectionAt (by decide +kernel)

noncomputable def op31 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x31 [0x40, 0x88, 0x3C, 0x08]
    (mov_m8_r8_rex_effect_step_data 0x100000031 0x40 (by decide) 7 (.sib 0 (some 1) 0 .none) (by decide) (by decide) (by decide))
    (mov_m8_r8_rex_effect_exact_data 0x100000031 0x40 (by decide) 7 (.sib 0 (some 1) 0 .none) (by decide) (by decide) (by decide))

theorem pinned31 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op31 wide).off (op31 wide).raw := by
  change Slice image 0x31 [0x40, 0x88, 0x3C, 0x08]
  exact sectionAt (by decide +kernel)

noncomputable def op35 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x35 [0x48, 0xFF, 0xC1]
    (inc_r64_effect_step 0x100000035 0x48 0xc1 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x100000035 0x48 0xc1 (by decide) (by decide) (by decide))

theorem pinned35 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op35 wide).off (op35 wide).raw := by
  change Slice image 0x35 [0x48, 0xFF, 0xC1]
  exact sectionAt (by decide +kernel)

noncomputable def op38 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x38 [0x48, 0x39, 0xCA]
    (cmp_r64_r64_effect_step 0x100000038 0x48 0xca (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x100000038 0x48 0xca (by decide) (by decide))

theorem pinned38 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op38 wide).off (op38 wide).raw := by
  change Slice image 0x38 [0x48, 0x39, 0xCA]
  exact sectionAt (by decide +kernel)

noncomputable def op3b [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x3b [0x75, 0xF0]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000003b)
      (jcc_rel8_effect_step 0x10000003b 5 0xf0) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000003b)
      (jcc_rel8_effect_exact 0x10000003b 5 0xf0) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned3b [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op3b wide).off (op3b wide).raw := by
  change Slice image 0x3b [0x75, 0xF0]
  exact sectionAt (by decide +kernel)

noncomputable def op3d [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x3d [0x5D]
    (pop_r64_effect_step_data 0x10000003d 0x5d (by decide) (by decide))
    (pop_r64_effect_exact_data 0x10000003d 0x5d (by decide))

theorem pinned3d [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op3d wide).off (op3d wide).raw := by
  change Slice image 0x3d [0x5D]
  exact sectionAt (by decide +kernel)

noncomputable def op3e [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x3e [0xC3]
    (ret_effect_step_data 0x10000003e)
    (ret_effect_exact_data 0x10000003e)

theorem pinned3e [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op3e wide).off (op3e wide).raw := by
  change Slice image 0x3e [0xC3]
  exact sectionAt (by decide +kernel)

noncomputable def op3f [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x3f [0x55]
    (push_r64_effect_step_data 0x10000003f 0x55 (by decide))
    (push_r64_effect_exact_data 0x10000003f 0x55 (by decide))

theorem pinned3f [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op3f wide).off (op3f wide).raw := by
  change Slice image 0x3f [0x55]
  exact sectionAt (by decide +kernel)

noncomputable def op40 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x40 [0x48, 0x89, 0xE5]
    (mov_r64_r64_effect_step 0x100000040 0x48 0xe5 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100000040 0x48 0xe5 (by decide) (by decide))

theorem pinned40 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op40 wide).off (op40 wide).raw := by
  change Slice image 0x40 [0x48, 0x89, 0xE5]
  exact sectionAt (by decide +kernel)

noncomputable def op43 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x43 [0x48, 0x89, 0xF8]
    (mov_r64_r64_effect_step 0x100000043 0x48 0xf8 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100000043 0x48 0xf8 (by decide) (by decide))

theorem pinned43 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op43 wide).off (op43 wide).raw := by
  change Slice image 0x43 [0x48, 0x89, 0xF8]
  exact sectionAt (by decide +kernel)

noncomputable def op46 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x46 [0x48, 0x39, 0xF7]
    (cmp_r64_r64_effect_step 0x100000046 0x48 0xf7 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x100000046 0x48 0xf7 (by decide) (by decide))

theorem pinned46 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op46 wide).off (op46 wide).raw := by
  change Slice image 0x46 [0x48, 0x39, 0xF7]
  exact sectionAt (by decide +kernel)

noncomputable def op49 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x49 [0x73, 0x19]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000049)
      (jcc_rel8_effect_step 0x100000049 3 0x19) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000049)
      (jcc_rel8_effect_exact 0x100000049 3 0x19) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned49 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op49 wide).off (op49 wide).raw := by
  change Slice image 0x49 [0x73, 0x19]
  exact sectionAt (by decide +kernel)

noncomputable def op4b (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4b [0x48, 0x85, 0xD2]
    (test_r64_r64_effect_step 0x10000004b 0x48 0xd2 (by decide) (by decide))
    (test_r64_r64_effect_exact 0x10000004b 0x48 0xd2 (by decide) (by decide))

theorem pinned4b (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4b wide).off (op4b wide).raw := by
  change Slice image 0x4b [0x48, 0x85, 0xD2]
  exact sectionAt (by decide +kernel)

noncomputable def op4e [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x4e [0x74, 0x30]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000004e)
      (jcc_rel8_effect_step 0x10000004e 4 0x30) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000004e)
      (jcc_rel8_effect_exact 0x10000004e 4 0x30) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned4e [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op4e wide).off (op4e wide).raw := by
  change Slice image 0x4e [0x74, 0x30]
  exact sectionAt (by decide +kernel)

noncomputable def op50 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x50 [0x31, 0xC9]
    (xor_r32_r32_effect_step 0x100000050 0xc9 (by decide))
    (xor_r32_r32_effect_exact 0x100000050 0xc9 (by decide))

theorem pinned50 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op50 wide).off (op50 wide).raw := by
  change Slice image 0x50 [0x31, 0xC9]
  exact sectionAt (by decide +kernel)

noncomputable def op52 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x52 [0x40, 0x8A, 0x3C, 0x0E]
    (mov_r8_m8_rex_effect_step_data 0x100000052 0x40 (by decide) 7 (.sib 6 (some 1) 0 .none) (by decide) (by decide) (by decide))
    (mov_r8_m8_rex_effect_exact_data 0x100000052 0x40 (by decide) 7 (.sib 6 (some 1) 0 .none) (by decide) (by decide) (by decide))

theorem pinned52 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op52 wide).off (op52 wide).raw := by
  change Slice image 0x52 [0x40, 0x8A, 0x3C, 0x0E]
  exact sectionAt (by decide +kernel)

noncomputable def op56 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x56 [0x40, 0x88, 0x3C, 0x08]
    (mov_m8_r8_rex_effect_step_data 0x100000056 0x40 (by decide) 7 (.sib 0 (some 1) 0 .none) (by decide) (by decide) (by decide))
    (mov_m8_r8_rex_effect_exact_data 0x100000056 0x40 (by decide) 7 (.sib 0 (some 1) 0 .none) (by decide) (by decide) (by decide))

theorem pinned56 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op56 wide).off (op56 wide).raw := by
  change Slice image 0x56 [0x40, 0x88, 0x3C, 0x08]
  exact sectionAt (by decide +kernel)

noncomputable def op5a (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x5a [0x48, 0xFF, 0xC1]
    (inc_r64_effect_step 0x10000005a 0x48 0xc1 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x10000005a 0x48 0xc1 (by decide) (by decide) (by decide))

theorem pinned5a (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op5a wide).off (op5a wide).raw := by
  change Slice image 0x5a [0x48, 0xFF, 0xC1]
  exact sectionAt (by decide +kernel)

noncomputable def op5d (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x5d [0x48, 0x39, 0xCA]
    (cmp_r64_r64_effect_step 0x10000005d 0x48 0xca (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x10000005d 0x48 0xca (by decide) (by decide))

theorem pinned5d (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op5d wide).off (op5d wide).raw := by
  change Slice image 0x5d [0x48, 0x39, 0xCA]
  exact sectionAt (by decide +kernel)

noncomputable def op60 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x60 [0x75, 0xF0]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000060)
      (jcc_rel8_effect_step 0x100000060 5 0xf0) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000060)
      (jcc_rel8_effect_exact 0x100000060 5 0xf0) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned60 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op60 wide).off (op60 wide).raw := by
  change Slice image 0x60 [0x75, 0xF0]
  exact sectionAt (by decide +kernel)

noncomputable def op62 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x62 [0xEB, 0x1C]
    (jmp_rel8_effect_step_data 0x100000062 0x1c (Nat.lt_of_lt_of_le (by decide) wide))
    (jmp_rel8_effect_exact_data 0x100000062 0x1c (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned62 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op62 wide).off (op62 wide).raw := by
  change Slice image 0x62 [0xEB, 0x1C]
  exact sectionAt (by decide +kernel)

noncomputable def op64 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x64 [0x76, 0x1A]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000064)
      (jcc_rel8_effect_step 0x100000064 6 0x1a) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000064)
      (jcc_rel8_effect_exact 0x100000064 6 0x1a) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned64 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op64 wide).off (op64 wide).raw := by
  change Slice image 0x64 [0x76, 0x1A]
  exact sectionAt (by decide +kernel)

noncomputable def op66 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x66 [0x48, 0x85, 0xD2]
    (test_r64_r64_effect_step 0x100000066 0x48 0xd2 (by decide) (by decide))
    (test_r64_r64_effect_exact 0x100000066 0x48 0xd2 (by decide) (by decide))

theorem pinned66 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op66 wide).off (op66 wide).raw := by
  change Slice image 0x66 [0x48, 0x85, 0xD2]
  exact sectionAt (by decide +kernel)

noncomputable def op69 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x69 [0x74, 0x15]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000069)
      (jcc_rel8_effect_step 0x100000069 4 0x15) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000069)
      (jcc_rel8_effect_exact 0x100000069 4 0x15) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned69 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op69 wide).off (op69 wide).raw := by
  change Slice image 0x69 [0x74, 0x15]
  exact sectionAt (by decide +kernel)

noncomputable def op6b (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x6b [0x48, 0x89, 0xD1]
    (mov_r64_r64_effect_step 0x10000006b 0x48 0xd1 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x10000006b 0x48 0xd1 (by decide) (by decide))

theorem pinned6b (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op6b wide).off (op6b wide).raw := by
  change Slice image 0x6b [0x48, 0x89, 0xD1]
  exact sectionAt (by decide +kernel)

noncomputable def op6e [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x6e [0x40, 0x8A, 0x7C, 0x16, 0xFF]
    (mov_r8_m8_rex_effect_step_data 0x10000006e 0x40 (by decide) 7 (.sib 6 (some 2) 0 (.d8 0xff)) (by decide) (by decide) (by decide))
    (mov_r8_m8_rex_effect_exact_data 0x10000006e 0x40 (by decide) 7 (.sib 6 (some 2) 0 (.d8 0xff)) (by decide) (by decide) (by decide))

theorem pinned6e [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op6e wide).off (op6e wide).raw := by
  change Slice image 0x6e [0x40, 0x8A, 0x7C, 0x16, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op73 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x73 [0x40, 0x88, 0x7C, 0x10, 0xFF]
    (mov_m8_r8_rex_effect_step_data 0x100000073 0x40 (by decide) 7 (.sib 0 (some 2) 0 (.d8 0xff)) (by decide) (by decide) (by decide))
    (mov_m8_r8_rex_effect_exact_data 0x100000073 0x40 (by decide) 7 (.sib 0 (some 2) 0 (.d8 0xff)) (by decide) (by decide) (by decide))

theorem pinned73 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op73 wide).off (op73 wide).raw := by
  change Slice image 0x73 [0x40, 0x88, 0x7C, 0x10, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op78 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x78 [0x48, 0xFF, 0xC9]
    (dec_r64_effect_step 0x100000078 0x48 0xc9 (by decide) (by decide) (by decide))
    (dec_r64_effect_exact 0x100000078 0x48 0xc9 (by decide) (by decide) (by decide))

theorem pinned78 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op78 wide).off (op78 wide).raw := by
  change Slice image 0x78 [0x48, 0xFF, 0xC9]
  exact sectionAt (by decide +kernel)

noncomputable def op7b (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x7b [0x48, 0x89, 0xCA]
    (mov_r64_r64_effect_step 0x10000007b 0x48 0xca (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x10000007b 0x48 0xca (by decide) (by decide))

theorem pinned7b (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op7b wide).off (op7b wide).raw := by
  change Slice image 0x7b [0x48, 0x89, 0xCA]
  exact sectionAt (by decide +kernel)

noncomputable def op7e [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x7e [0x75, 0xEE]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000007e)
      (jcc_rel8_effect_step 0x10000007e 5 0xee) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000007e)
      (jcc_rel8_effect_exact 0x10000007e 5 0xee) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned7e [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op7e wide).off (op7e wide).raw := by
  change Slice image 0x7e [0x75, 0xEE]
  exact sectionAt (by decide +kernel)

noncomputable def op80 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x80 [0x5D]
    (pop_r64_effect_step_data 0x100000080 0x5d (by decide) (by decide))
    (pop_r64_effect_exact_data 0x100000080 0x5d (by decide))

theorem pinned80 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op80 wide).off (op80 wide).raw := by
  change Slice image 0x80 [0x5D]
  exact sectionAt (by decide +kernel)

noncomputable def op81 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x81 [0xC3]
    (ret_effect_step_data 0x100000081)
    (ret_effect_exact_data 0x100000081)

theorem pinned81 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op81 wide).off (op81 wide).raw := by
  change Slice image 0x81 [0xC3]
  exact sectionAt (by decide +kernel)

noncomputable def op82 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x82 [0x55]
    (push_r64_effect_step_data 0x100000082 0x55 (by decide))
    (push_r64_effect_exact_data 0x100000082 0x55 (by decide))

theorem pinned82 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op82 wide).off (op82 wide).raw := by
  change Slice image 0x82 [0x55]
  exact sectionAt (by decide +kernel)

noncomputable def op83 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x83 [0x48, 0x89, 0xE5]
    (mov_r64_r64_effect_step 0x100000083 0x48 0xe5 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100000083 0x48 0xe5 (by decide) (by decide))

theorem pinned83 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op83 wide).off (op83 wide).raw := by
  change Slice image 0x83 [0x48, 0x89, 0xE5]
  exact sectionAt (by decide +kernel)

noncomputable def op86 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x86 [0x48, 0x89, 0xF8]
    (mov_r64_r64_effect_step 0x100000086 0x48 0xf8 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100000086 0x48 0xf8 (by decide) (by decide))

theorem pinned86 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op86 wide).off (op86 wide).raw := by
  change Slice image 0x86 [0x48, 0x89, 0xF8]
  exact sectionAt (by decide +kernel)

noncomputable def op89 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x89 [0x48, 0x85, 0xD2]
    (test_r64_r64_effect_step 0x100000089 0x48 0xd2 (by decide) (by decide))
    (test_r64_r64_effect_exact 0x100000089 0x48 0xd2 (by decide) (by decide))

theorem pinned89 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op89 wide).off (op89 wide).raw := by
  change Slice image 0x89 [0x48, 0x85, 0xD2]
  exact sectionAt (by decide +kernel)

noncomputable def op8c [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x8c [0x74, 0x0E]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000008c)
      (jcc_rel8_effect_step 0x10000008c 4 0xe) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000008c)
      (jcc_rel8_effect_exact 0x10000008c 4 0xe) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned8c [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op8c wide).off (op8c wide).raw := by
  change Slice image 0x8c [0x74, 0x0E]
  exact sectionAt (by decide +kernel)

noncomputable def op8e (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x8e [0x31, 0xC9]
    (xor_r32_r32_effect_step 0x10000008e 0xc9 (by decide))
    (xor_r32_r32_effect_exact 0x10000008e 0xc9 (by decide))

theorem pinned8e (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op8e wide).off (op8e wide).raw := by
  change Slice image 0x8e [0x31, 0xC9]
  exact sectionAt (by decide +kernel)

noncomputable def op90 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x90 [0x40, 0x88, 0x34, 0x08]
    (mov_m8_r8_rex_effect_step_data 0x100000090 0x40 (by decide) 6 (.sib 0 (some 1) 0 .none) (by decide) (by decide) (by decide))
    (mov_m8_r8_rex_effect_exact_data 0x100000090 0x40 (by decide) 6 (.sib 0 (some 1) 0 .none) (by decide) (by decide) (by decide))

theorem pinned90 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op90 wide).off (op90 wide).raw := by
  change Slice image 0x90 [0x40, 0x88, 0x34, 0x08]
  exact sectionAt (by decide +kernel)

noncomputable def op94 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x94 [0x48, 0xFF, 0xC1]
    (inc_r64_effect_step 0x100000094 0x48 0xc1 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x100000094 0x48 0xc1 (by decide) (by decide) (by decide))

theorem pinned94 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op94 wide).off (op94 wide).raw := by
  change Slice image 0x94 [0x48, 0xFF, 0xC1]
  exact sectionAt (by decide +kernel)

noncomputable def op97 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x97 [0x48, 0x39, 0xCA]
    (cmp_r64_r64_effect_step 0x100000097 0x48 0xca (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x100000097 0x48 0xca (by decide) (by decide))

theorem pinned97 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op97 wide).off (op97 wide).raw := by
  change Slice image 0x97 [0x48, 0x39, 0xCA]
  exact sectionAt (by decide +kernel)

noncomputable def op9a [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x9a [0x75, 0xF4]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000009a)
      (jcc_rel8_effect_step 0x10000009a 5 0xf4) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000009a)
      (jcc_rel8_effect_exact 0x10000009a 5 0xf4) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned9a [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op9a wide).off (op9a wide).raw := by
  change Slice image 0x9a [0x75, 0xF4]
  exact sectionAt (by decide +kernel)

noncomputable def op9c [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x9c [0x5D]
    (pop_r64_effect_step_data 0x10000009c 0x5d (by decide) (by decide))
    (pop_r64_effect_exact_data 0x10000009c 0x5d (by decide))

theorem pinned9c [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op9c wide).off (op9c wide).raw := by
  change Slice image 0x9c [0x5D]
  exact sectionAt (by decide +kernel)

noncomputable def op9d [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x9d [0xC3]
    (ret_effect_step_data 0x10000009d)
    (ret_effect_exact_data 0x10000009d)

theorem pinned9d [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op9d wide).off (op9d wide).raw := by
  change Slice image 0x9d [0xC3]
  exact sectionAt (by decide +kernel)

noncomputable def op9e [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x9e [0x55]
    (push_r64_effect_step_data 0x10000009e 0x55 (by decide))
    (push_r64_effect_exact_data 0x10000009e 0x55 (by decide))

theorem pinned9e [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op9e wide).off (op9e wide).raw := by
  change Slice image 0x9e [0x55]
  exact sectionAt (by decide +kernel)

noncomputable def op9f (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x9f [0x48, 0x89, 0xE5]
    (mov_r64_r64_effect_step 0x10000009f 0x48 0xe5 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x10000009f 0x48 0xe5 (by decide) (by decide))

theorem pinned9f (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op9f wide).off (op9f wide).raw := by
  change Slice image 0x9f [0x48, 0x89, 0xE5]
  exact sectionAt (by decide +kernel)

noncomputable def opa2 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xa2 [0x48, 0x85, 0xD2]
    (test_r64_r64_effect_step 0x1000000a2 0x48 0xd2 (by decide) (by decide))
    (test_r64_r64_effect_exact 0x1000000a2 0x48 0xd2 (by decide) (by decide))

theorem pinneda2 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opa2 wide).off (opa2 wide).raw := by
  change Slice image 0xa2 [0x48, 0x85, 0xD2]
  exact sectionAt (by decide +kernel)

noncomputable def opa5 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xa5 [0x74, 0x18]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000000a5)
      (jcc_rel8_effect_step 0x1000000a5 4 0x18) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000000a5)
      (jcc_rel8_effect_exact 0x1000000a5 4 0x18) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinneda5 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opa5 wide).off (opa5 wide).raw := by
  change Slice image 0xa5 [0x74, 0x18]
  exact sectionAt (by decide +kernel)

noncomputable def opa7 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xa7 [0x31, 0xC9]
    (xor_r32_r32_effect_step 0x1000000a7 0xc9 (by decide))
    (xor_r32_r32_effect_exact 0x1000000a7 0xc9 (by decide))

theorem pinneda7 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opa7 wide).off (opa7 wide).raw := by
  change Slice image 0xa7 [0x31, 0xC9]
  exact sectionAt (by decide +kernel)

noncomputable def opa9 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xa9 [0x0F, 0xB6, 0x04, 0x0F]
    (movzx_r32_m8_effect_step_data 0x1000000a9 0 (.sib 7 (some 1) 0 .none) (by decide) (by decide) (by decide))
    (movzx_r32_m8_effect_exact_data 0x1000000a9 0 (.sib 7 (some 1) 0 .none) (by decide) (by decide) (by decide))

theorem pinneda9 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opa9 wide).off (opa9 wide).raw := by
  change Slice image 0xa9 [0x0F, 0xB6, 0x04, 0x0F]
  exact sectionAt (by decide +kernel)

noncomputable def opad [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xad [0x44, 0x0F, 0xB6, 0x04, 0x0E]
    (movzx_r32_m8_rex_effect_step_data 0x1000000ad 0x44 (by decide) 0 (.sib 6 (some 1) 0 .none) (by decide) (by decide) (by decide))
    (movzx_r32_m8_rex_effect_exact_data 0x1000000ad 0x44 (by decide) 0 (.sib 6 (some 1) 0 .none) (by decide) (by decide) (by decide))

theorem pinnedad [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opad wide).off (opad wide).raw := by
  change Slice image 0xad [0x44, 0x0F, 0xB6, 0x04, 0x0E]
  exact sectionAt (by decide +kernel)

noncomputable def opb2 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xb2 [0x44, 0x38, 0xC0]
    (cmp_r8_r8_rex_effect_step 0x1000000b2 0x44 0xc0 (by decide) (by decide))
    (cmp_r8_r8_rex_effect_exact 0x1000000b2 0x44 0xc0 (by decide) (by decide))

theorem pinnedb2 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opb2 wide).off (opb2 wide).raw := by
  change Slice image 0xb2 [0x44, 0x38, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def opb5 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xb5 [0x75, 0x0C]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000000b5)
      (jcc_rel8_effect_step 0x1000000b5 5 0xc) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000000b5)
      (jcc_rel8_effect_exact 0x1000000b5 5 0xc) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinnedb5 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opb5 wide).off (opb5 wide).raw := by
  change Slice image 0xb5 [0x75, 0x0C]
  exact sectionAt (by decide +kernel)

noncomputable def opb7 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xb7 [0x48, 0xFF, 0xC1]
    (inc_r64_effect_step 0x1000000b7 0x48 0xc1 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x1000000b7 0x48 0xc1 (by decide) (by decide) (by decide))

theorem pinnedb7 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opb7 wide).off (opb7 wide).raw := by
  change Slice image 0xb7 [0x48, 0xFF, 0xC1]
  exact sectionAt (by decide +kernel)

noncomputable def opba (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xba [0x48, 0x39, 0xCA]
    (cmp_r64_r64_effect_step 0x1000000ba 0x48 0xca (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x1000000ba 0x48 0xca (by decide) (by decide))

theorem pinnedba (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opba wide).off (opba wide).raw := by
  change Slice image 0xba [0x48, 0x39, 0xCA]
  exact sectionAt (by decide +kernel)

noncomputable def opbd [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xbd [0x75, 0xEA]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000000bd)
      (jcc_rel8_effect_step 0x1000000bd 5 0xea) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000000bd)
      (jcc_rel8_effect_exact 0x1000000bd 5 0xea) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinnedbd [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opbd wide).off (opbd wide).raw := by
  change Slice image 0xbd [0x75, 0xEA]
  exact sectionAt (by decide +kernel)

noncomputable def opbf (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xbf [0x31, 0xC0]
    (xor_r32_r32_effect_step 0x1000000bf 0xc0 (by decide))
    (xor_r32_r32_effect_exact 0x1000000bf 0xc0 (by decide))

theorem pinnedbf (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opbf wide).off (opbf wide).raw := by
  change Slice image 0xbf [0x31, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def opc1 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xc1 [0xEB, 0x03]
    (jmp_rel8_effect_step_data 0x1000000c1 0x3 (Nat.lt_of_lt_of_le (by decide) wide))
    (jmp_rel8_effect_exact_data 0x1000000c1 0x3 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinnedc1 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opc1 wide).off (opc1 wide).raw := by
  change Slice image 0xc1 [0xEB, 0x03]
  exact sectionAt (by decide +kernel)

noncomputable def opc3 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xc3 [0x44, 0x29, 0xC0]
    (sub_r32_r32_rex_effect_step 0x1000000c3 0x44 0xc0 (by decide) (by decide))
    (sub_r32_r32_rex_effect_exact 0x1000000c3 0x44 0xc0 (by decide) (by decide))

theorem pinnedc3 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opc3 wide).off (opc3 wide).raw := by
  change Slice image 0xc3 [0x44, 0x29, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def opc6 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xc6 [0x5D]
    (pop_r64_effect_step_data 0x1000000c6 0x5d (by decide) (by decide))
    (pop_r64_effect_exact_data 0x1000000c6 0x5d (by decide))

theorem pinnedc6 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opc6 wide).off (opc6 wide).raw := by
  change Slice image 0xc6 [0x5D]
  exact sectionAt (by decide +kernel)

noncomputable def opc7 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xc7 [0xC3]
    (ret_effect_step_data 0x1000000c7)
    (ret_effect_exact_data 0x1000000c7)

theorem pinnedc7 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opc7 wide).off (opc7 wide).raw := by
  change Slice image 0xc7 [0xC3]
  exact sectionAt (by decide +kernel)

noncomputable def opc8 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xc8 [0x55]
    (push_r64_effect_step_data 0x1000000c8 0x55 (by decide))
    (push_r64_effect_exact_data 0x1000000c8 0x55 (by decide))

theorem pinnedc8 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opc8 wide).off (opc8 wide).raw := by
  change Slice image 0xc8 [0x55]
  exact sectionAt (by decide +kernel)

noncomputable def opc9 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xc9 [0x48, 0x89, 0xE5]
    (mov_r64_r64_effect_step 0x1000000c9 0x48 0xe5 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000000c9 0x48 0xe5 (by decide) (by decide))

theorem pinnedc9 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opc9 wide).off (opc9 wide).raw := by
  change Slice image 0xc9 [0x48, 0x89, 0xE5]
  exact sectionAt (by decide +kernel)

noncomputable def opcc (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xcc [0x48, 0xC7, 0xC0, 0xFF, 0xFF, 0xFF, 0xFF]
    (mov_r64_imm32_effect_step 0x1000000cc 0x48 0xc0 (by decide) (by decide) (by decide) 0xffffffff)
    (mov_r64_imm32_effect_exact 0x1000000cc 0x48 0xc0 (by decide) (by decide) (by decide) 0xffffffff)

theorem pinnedcc (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opcc wide).off (opcc wide).raw := by
  change Slice image 0xcc [0x48, 0xC7, 0xC0, 0xFF, 0xFF, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def opd3 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xd3 [0x80, 0x7C, 0x07, 0x01, 0x00]
    (cmp_m8_imm8_effect_step_data 0x1000000d3 (.sib 7 (some 0) 0 (.d8 0x1)) (by decide) (by decide) (by decide) 0x0)
    (cmp_m8_imm8_effect_exact_data 0x1000000d3 (.sib 7 (some 0) 0 (.d8 0x1)) (by decide) (by decide) (by decide) 0x0)

theorem pinnedd3 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opd3 wide).off (opd3 wide).raw := by
  change Slice image 0xd3 [0x80, 0x7C, 0x07, 0x01, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def opd8 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xd8 [0x48, 0x8D, 0x40, 0x01]
    (lea_r64_effect_step 0x1000000d8 0x48 (by decide) 0 (.base 0 (.d8 0x1)) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000000d8 0x48 (by decide) 0 (.base 0 (.d8 0x1)) (by decide) (by decide) (by decide))

theorem pinnedd8 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opd8 wide).off (opd8 wide).raw := by
  change Slice image 0xd8 [0x48, 0x8D, 0x40, 0x01]
  exact sectionAt (by decide +kernel)

noncomputable def opdc [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xdc [0x75, 0xF5]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000000dc)
      (jcc_rel8_effect_step 0x1000000dc 5 0xf5) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000000dc)
      (jcc_rel8_effect_exact 0x1000000dc 5 0xf5) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinneddc [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opdc wide).off (opdc wide).raw := by
  change Slice image 0xdc [0x75, 0xF5]
  exact sectionAt (by decide +kernel)

noncomputable def opde [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xde [0x5D]
    (pop_r64_effect_step_data 0x1000000de 0x5d (by decide) (by decide))
    (pop_r64_effect_exact_data 0x1000000de 0x5d (by decide))

theorem pinnedde [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opde wide).off (opde wide).raw := by
  change Slice image 0xde [0x5D]
  exact sectionAt (by decide +kernel)

noncomputable def opdf [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xdf [0xC3]
    (ret_effect_step_data 0x1000000df)
    (ret_effect_exact_data 0x1000000df)

theorem pinneddf [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opdf wide).off (opdf wide).raw := by
  change Slice image 0xdf [0xC3]
  exact sectionAt (by decide +kernel)

noncomputable def ope0 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xe0 [0x55]
    (push_r64_effect_step_data 0x1000000e0 0x55 (by decide))
    (push_r64_effect_exact_data 0x1000000e0 0x55 (by decide))

theorem pinnede0 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (ope0 wide).off (ope0 wide).raw := by
  change Slice image 0xe0 [0x55]
  exact sectionAt (by decide +kernel)

noncomputable def ope1 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xe1 [0x48, 0x89, 0xE5]
    (mov_r64_r64_effect_step 0x1000000e1 0x48 0xe5 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000000e1 0x48 0xe5 (by decide) (by decide))

theorem pinnede1 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (ope1 wide).off (ope1 wide).raw := by
  change Slice image 0xe1 [0x48, 0x89, 0xE5]
  exact sectionAt (by decide +kernel)

noncomputable def ope4 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xe4 [0x8A, 0x07]
    (mov_r8_m8_effect_step_data 0x1000000e4 0 (by decide) (.base 7 .none) (by decide) (by decide) (by decide))
    (mov_r8_m8_effect_exact_data 0x1000000e4 0 (by decide) (.base 7 .none) (by decide) (by decide) (by decide))

theorem pinnede4 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (ope4 wide).off (ope4 wide).raw := by
  change Slice image 0xe4 [0x8A, 0x07]
  exact sectionAt (by decide +kernel)

noncomputable def ope6 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xe6 [0x84, 0xC0]
    (test_r8_r8_effect_step 0x1000000e6 0xc0 (by decide) (by decide) (by decide))
    (test_r8_r8_effect_exact 0x1000000e6 0xc0 (by decide) (by decide) (by decide))

theorem pinnede6 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (ope6 wide).off (ope6 wide).raw := by
  change Slice image 0xe6 [0x84, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def ope8 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xe8 [0x74, 0x1A]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000000e8)
      (jcc_rel8_effect_step 0x1000000e8 4 0x1a) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000000e8)
      (jcc_rel8_effect_exact 0x1000000e8 4 0x1a) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinnede8 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (ope8 wide).off (ope8 wide).raw := by
  change Slice image 0xe8 [0x74, 0x1A]
  exact sectionAt (by decide +kernel)

noncomputable def opea (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xea [0x48, 0xFF, 0xC7]
    (inc_r64_effect_step 0x1000000ea 0x48 0xc7 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x1000000ea 0x48 0xc7 (by decide) (by decide) (by decide))

theorem pinnedea (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opea wide).off (opea wide).raw := by
  change Slice image 0xea [0x48, 0xFF, 0xC7]
  exact sectionAt (by decide +kernel)

noncomputable def oped [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xed [0x3A, 0x06]
    (cmp_r8_m8_effect_step_data 0x1000000ed 0 (by decide) (.base 6 .none) (by decide) (by decide) (by decide))
    (cmp_r8_m8_effect_exact_data 0x1000000ed 0 (by decide) (.base 6 .none) (by decide) (by decide) (by decide))

theorem pinneded [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (oped wide).off (oped wide).raw := by
  change Slice image 0xed [0x3A, 0x06]
  exact sectionAt (by decide +kernel)

noncomputable def opef [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xef [0x75, 0x0E]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000000ef)
      (jcc_rel8_effect_step 0x1000000ef 5 0xe) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000000ef)
      (jcc_rel8_effect_exact 0x1000000ef 5 0xe) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinnedef [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opef wide).off (opef wide).raw := by
  change Slice image 0xef [0x75, 0x0E]
  exact sectionAt (by decide +kernel)

noncomputable def opf1 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xf1 [0x48, 0xFF, 0xC6]
    (inc_r64_effect_step 0x1000000f1 0x48 0xc6 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x1000000f1 0x48 0xc6 (by decide) (by decide) (by decide))

theorem pinnedf1 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opf1 wide).off (opf1 wide).raw := by
  change Slice image 0xf1 [0x48, 0xFF, 0xC6]
  exact sectionAt (by decide +kernel)

noncomputable def opf4 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xf4 [0x8A, 0x07]
    (mov_r8_m8_effect_step_data 0x1000000f4 0 (by decide) (.base 7 .none) (by decide) (by decide) (by decide))
    (mov_r8_m8_effect_exact_data 0x1000000f4 0 (by decide) (.base 7 .none) (by decide) (by decide) (by decide))

theorem pinnedf4 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opf4 wide).off (opf4 wide).raw := by
  change Slice image 0xf4 [0x8A, 0x07]
  exact sectionAt (by decide +kernel)

noncomputable def opf6 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xf6 [0x48, 0xFF, 0xC7]
    (inc_r64_effect_step 0x1000000f6 0x48 0xc7 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x1000000f6 0x48 0xc7 (by decide) (by decide) (by decide))

theorem pinnedf6 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opf6 wide).off (opf6 wide).raw := by
  change Slice image 0xf6 [0x48, 0xFF, 0xC7]
  exact sectionAt (by decide +kernel)

noncomputable def opf9 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xf9 [0x84, 0xC0]
    (test_r8_r8_effect_step 0x1000000f9 0xc0 (by decide) (by decide) (by decide))
    (test_r8_r8_effect_exact 0x1000000f9 0xc0 (by decide) (by decide) (by decide))

theorem pinnedf9 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opf9 wide).off (opf9 wide).raw := by
  change Slice image 0xf9 [0x84, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def opfb [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xfb [0x75, 0xF0]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000000fb)
      (jcc_rel8_effect_step 0x1000000fb 5 0xf0) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000000fb)
      (jcc_rel8_effect_exact 0x1000000fb 5 0xf0) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinnedfb [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opfb wide).off (opfb wide).raw := by
  change Slice image 0xfb [0x75, 0xF0]
  exact sectionAt (by decide +kernel)

noncomputable def opfd (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xfd [0x31, 0xC0]
    (xor_r32_r32_effect_step 0x1000000fd 0xc0 (by decide))
    (xor_r32_r32_effect_exact 0x1000000fd 0xc0 (by decide))

theorem pinnedfd (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opfd wide).off (opfd wide).raw := by
  change Slice image 0xfd [0x31, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def opff (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xff [0x0F, 0xB6, 0xC0]
    (movzx_r32_r8_effect_step 0x1000000ff 0xc0 (by decide) (by decide))
    (movzx_r32_r8_effect_exact 0x1000000ff 0xc0 (by decide) (by decide))

theorem pinnedff (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opff wide).off (opff wide).raw := by
  change Slice image 0xff [0x0F, 0xB6, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op102 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x102 [0xEB, 0x02]
    (jmp_rel8_effect_step_data 0x100000102 0x2 (Nat.lt_of_lt_of_le (by decide) wide))
    (jmp_rel8_effect_exact_data 0x100000102 0x2 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned102 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op102 wide).off (op102 wide).raw := by
  change Slice image 0x102 [0xEB, 0x02]
  exact sectionAt (by decide +kernel)

noncomputable def op104 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x104 [0x31, 0xC0]
    (xor_r32_r32_effect_step 0x100000104 0xc0 (by decide))
    (xor_r32_r32_effect_exact 0x100000104 0xc0 (by decide))

theorem pinned104 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op104 wide).off (op104 wide).raw := by
  change Slice image 0x104 [0x31, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op106 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x106 [0x0F, 0xB6, 0x0E]
    (movzx_r32_m8_effect_step_data 0x100000106 1 (.base 6 .none) (by decide) (by decide) (by decide))
    (movzx_r32_m8_effect_exact_data 0x100000106 1 (.base 6 .none) (by decide) (by decide) (by decide))

theorem pinned106 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op106 wide).off (op106 wide).raw := by
  change Slice image 0x106 [0x0F, 0xB6, 0x0E]
  exact sectionAt (by decide +kernel)

noncomputable def op109 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x109 [0x29, 0xC8]
    (sub_r32_r32_effect_step 0x100000109 0xc8 (by decide))
    (sub_r32_r32_effect_exact 0x100000109 0xc8 (by decide))

theorem pinned109 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op109 wide).off (op109 wide).raw := by
  change Slice image 0x109 [0x29, 0xC8]
  exact sectionAt (by decide +kernel)

noncomputable def op10b [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x10b [0x5D]
    (pop_r64_effect_step_data 0x10000010b 0x5d (by decide) (by decide))
    (pop_r64_effect_exact_data 0x10000010b 0x5d (by decide))

theorem pinned10b [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op10b wide).off (op10b wide).raw := by
  change Slice image 0x10b [0x5D]
  exact sectionAt (by decide +kernel)

noncomputable def op10c [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x10c [0xC3]
    (ret_effect_step_data 0x10000010c)
    (ret_effect_exact_data 0x10000010c)

theorem pinned10c [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op10c wide).off (op10c wide).raw := by
  change Slice image 0x10c [0xC3]
  exact sectionAt (by decide +kernel)

noncomputable def op10d [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x10d [0x55]
    (push_r64_effect_step_data 0x10000010d 0x55 (by decide))
    (push_r64_effect_exact_data 0x10000010d 0x55 (by decide))

theorem pinned10d [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op10d wide).off (op10d wide).raw := by
  change Slice image 0x10d [0x55]
  exact sectionAt (by decide +kernel)

noncomputable def op10e (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x10e [0x48, 0x89, 0xE5]
    (mov_r64_r64_effect_step 0x10000010e 0x48 0xe5 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x10000010e 0x48 0xe5 (by decide) (by decide))

theorem pinned10e (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op10e wide).off (op10e wide).raw := by
  change Slice image 0x10e [0x48, 0x89, 0xE5]
  exact sectionAt (by decide +kernel)

noncomputable def op111 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x111 [0x48, 0x85, 0xD2]
    (test_r64_r64_effect_step 0x100000111 0x48 0xd2 (by decide) (by decide))
    (test_r64_r64_effect_exact 0x100000111 0x48 0xd2 (by decide) (by decide))

theorem pinned111 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op111 wide).off (op111 wide).raw := by
  change Slice image 0x111 [0x48, 0x85, 0xD2]
  exact sectionAt (by decide +kernel)

noncomputable def op114 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x114 [0x74, 0x1B]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000114)
      (jcc_rel8_effect_step 0x100000114 4 0x1b) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000114)
      (jcc_rel8_effect_exact 0x100000114 4 0x1b) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned114 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op114 wide).off (op114 wide).raw := by
  change Slice image 0x114 [0x74, 0x1B]
  exact sectionAt (by decide +kernel)

noncomputable def op116 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x116 [0x31, 0xC9]
    (xor_r32_r32_effect_step 0x100000116 0xc9 (by decide))
    (xor_r32_r32_effect_exact 0x100000116 0xc9 (by decide))

theorem pinned116 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op116 wide).off (op116 wide).raw := by
  change Slice image 0x116 [0x31, 0xC9]
  exact sectionAt (by decide +kernel)

noncomputable def op118 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x118 [0x0F, 0xB6, 0x04, 0x0F]
    (movzx_r32_m8_effect_step_data 0x100000118 0 (.sib 7 (some 1) 0 .none) (by decide) (by decide) (by decide))
    (movzx_r32_m8_effect_exact_data 0x100000118 0 (.sib 7 (some 1) 0 .none) (by decide) (by decide) (by decide))

theorem pinned118 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op118 wide).off (op118 wide).raw := by
  change Slice image 0x118 [0x0F, 0xB6, 0x04, 0x0F]
  exact sectionAt (by decide +kernel)

noncomputable def op11c [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x11c [0x44, 0x8A, 0x04, 0x0E]
    (mov_r8_m8_rex_effect_step_data 0x10000011c 0x44 (by decide) 0 (.sib 6 (some 1) 0 .none) (by decide) (by decide) (by decide))
    (mov_r8_m8_rex_effect_exact_data 0x10000011c 0x44 (by decide) 0 (.sib 6 (some 1) 0 .none) (by decide) (by decide) (by decide))

theorem pinned11c [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op11c wide).off (op11c wide).raw := by
  change Slice image 0x11c [0x44, 0x8A, 0x04, 0x0E]
  exact sectionAt (by decide +kernel)

noncomputable def op120 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x120 [0x85, 0xC0]
    (test_r32_r32_effect_step 0x100000120 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x100000120 0xc0 (by decide))

theorem pinned120 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op120 wide).off (op120 wide).raw := by
  change Slice image 0x120 [0x85, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op122 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x122 [0x74, 0x11]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000122)
      (jcc_rel8_effect_step 0x100000122 4 0x11) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000122)
      (jcc_rel8_effect_exact 0x100000122 4 0x11) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned122 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op122 wide).off (op122 wide).raw := by
  change Slice image 0x122 [0x74, 0x11]
  exact sectionAt (by decide +kernel)

noncomputable def op124 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x124 [0x44, 0x38, 0xC0]
    (cmp_r8_r8_rex_effect_step 0x100000124 0x44 0xc0 (by decide) (by decide))
    (cmp_r8_r8_rex_effect_exact 0x100000124 0x44 0xc0 (by decide) (by decide))

theorem pinned124 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op124 wide).off (op124 wide).raw := by
  change Slice image 0x124 [0x44, 0x38, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op127 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x127 [0x75, 0x0C]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000127)
      (jcc_rel8_effect_step 0x100000127 5 0xc) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000127)
      (jcc_rel8_effect_exact 0x100000127 5 0xc) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned127 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op127 wide).off (op127 wide).raw := by
  change Slice image 0x127 [0x75, 0x0C]
  exact sectionAt (by decide +kernel)

noncomputable def op129 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x129 [0x48, 0xFF, 0xC1]
    (inc_r64_effect_step 0x100000129 0x48 0xc1 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x100000129 0x48 0xc1 (by decide) (by decide) (by decide))

theorem pinned129 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op129 wide).off (op129 wide).raw := by
  change Slice image 0x129 [0x48, 0xFF, 0xC1]
  exact sectionAt (by decide +kernel)

noncomputable def op12c (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x12c [0x48, 0x39, 0xCA]
    (cmp_r64_r64_effect_step 0x10000012c 0x48 0xca (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x10000012c 0x48 0xca (by decide) (by decide))

theorem pinned12c (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op12c wide).off (op12c wide).raw := by
  change Slice image 0x12c [0x48, 0x39, 0xCA]
  exact sectionAt (by decide +kernel)

noncomputable def op12f [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x12f [0x75, 0xE7]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000012f)
      (jcc_rel8_effect_step 0x10000012f 5 0xe7) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000012f)
      (jcc_rel8_effect_exact 0x10000012f 5 0xe7) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned12f [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op12f wide).off (op12f wide).raw := by
  change Slice image 0x12f [0x75, 0xE7]
  exact sectionAt (by decide +kernel)

noncomputable def op131 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x131 [0x31, 0xC0]
    (xor_r32_r32_effect_step 0x100000131 0xc0 (by decide))
    (xor_r32_r32_effect_exact 0x100000131 0xc0 (by decide))

theorem pinned131 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op131 wide).off (op131 wide).raw := by
  change Slice image 0x131 [0x31, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op133 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x133 [0xEB, 0x06]
    (jmp_rel8_effect_step_data 0x100000133 0x6 (Nat.lt_of_lt_of_le (by decide) wide))
    (jmp_rel8_effect_exact_data 0x100000133 0x6 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned133 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op133 wide).off (op133 wide).raw := by
  change Slice image 0x133 [0xEB, 0x06]
  exact sectionAt (by decide +kernel)

noncomputable def op135 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x135 [0x41, 0x0F, 0xB6, 0xC8]
    (movzx_r32_r8_rex_effect_step 0x100000135 0x41 (by decide) 0xc8 (by decide))
    (movzx_r32_r8_rex_effect_exact 0x100000135 0x41 (by decide) 0xc8 (by decide))

theorem pinned135 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op135 wide).off (op135 wide).raw := by
  change Slice image 0x135 [0x41, 0x0F, 0xB6, 0xC8]
  exact sectionAt (by decide +kernel)

noncomputable def op139 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x139 [0x29, 0xC8]
    (sub_r32_r32_effect_step 0x100000139 0xc8 (by decide))
    (sub_r32_r32_effect_exact 0x100000139 0xc8 (by decide))

theorem pinned139 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op139 wide).off (op139 wide).raw := by
  change Slice image 0x139 [0x29, 0xC8]
  exact sectionAt (by decide +kernel)

noncomputable def op13b [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x13b [0x5D]
    (pop_r64_effect_step_data 0x10000013b 0x5d (by decide) (by decide))
    (pop_r64_effect_exact_data 0x10000013b 0x5d (by decide))

theorem pinned13b [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op13b wide).off (op13b wide).raw := by
  change Slice image 0x13b [0x5D]
  exact sectionAt (by decide +kernel)

noncomputable def op13c [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x13c [0xC3]
    (ret_effect_step_data 0x10000013c)
    (ret_effect_exact_data 0x10000013c)

theorem pinned13c [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op13c wide).off (op13c wide).raw := by
  change Slice image 0x13c [0xC3]
  exact sectionAt (by decide +kernel)

noncomputable def op13d (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x13d [0x48, 0x89, 0xF8]
    (mov_r64_r64_effect_step 0x10000013d 0x48 0xf8 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x10000013d 0x48 0xf8 (by decide) (by decide))

theorem pinned13d (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op13d wide).off (op13d wide).raw := by
  change Slice image 0x13d [0x48, 0x89, 0xF8]
  exact sectionAt (by decide +kernel)

noncomputable def op140 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x140 [0x40, 0x0F, 0xBE, 0xCE]
    (movsx_r32_r8_rex_effect_step 0x100000140 0x40 (by decide) 0xce (by decide))
    (movsx_r32_r8_rex_effect_exact 0x100000140 0x40 (by decide) 0xce (by decide))

theorem pinned140 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op140 wide).off (op140 wide).raw := by
  change Slice image 0x140 [0x40, 0x0F, 0xBE, 0xCE]
  exact sectionAt (by decide +kernel)

noncomputable def op144 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x144 [0x0F, 0xBE, 0x17]
    (movsx_r32_m8_effect_step_data 0x100000144 2 (.base 7 .none) (by decide) (by decide) (by decide))
    (movsx_r32_m8_effect_exact_data 0x100000144 2 (.base 7 .none) (by decide) (by decide) (by decide))

theorem pinned144 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op144 wide).off (op144 wide).raw := by
  change Slice image 0x144 [0x0F, 0xBE, 0x17]
  exact sectionAt (by decide +kernel)

noncomputable def op147 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x147 [0x39, 0xD1]
    (cmp_r32_r32_effect_step 0x100000147 0xd1 (by decide))
    (cmp_r32_r32_effect_exact 0x100000147 0xd1 (by decide))

theorem pinned147 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op147 wide).off (op147 wide).raw := by
  change Slice image 0x147 [0x39, 0xD1]
  exact sectionAt (by decide +kernel)

noncomputable def op149 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x149 [0x74, 0x18]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000149)
      (jcc_rel8_effect_step 0x100000149 4 0x18) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000149)
      (jcc_rel8_effect_exact 0x100000149 4 0x18) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned149 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op149 wide).off (op149 wide).raw := by
  change Slice image 0x149 [0x74, 0x18]
  exact sectionAt (by decide +kernel)

noncomputable def op14b [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x14b [0x55]
    (push_r64_effect_step_data 0x10000014b 0x55 (by decide))
    (push_r64_effect_exact_data 0x10000014b 0x55 (by decide))

theorem pinned14b [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op14b wide).off (op14b wide).raw := by
  change Slice image 0x14b [0x55]
  exact sectionAt (by decide +kernel)

noncomputable def op14c (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x14c [0x48, 0x89, 0xE5]
    (mov_r64_r64_effect_step 0x10000014c 0x48 0xe5 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x10000014c 0x48 0xe5 (by decide) (by decide))

theorem pinned14c (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op14c wide).off (op14c wide).raw := by
  change Slice image 0x14c [0x48, 0x89, 0xE5]
  exact sectionAt (by decide +kernel)

noncomputable def op14f (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x14f [0x84, 0xD2]
    (test_r8_r8_effect_step 0x10000014f 0xd2 (by decide) (by decide) (by decide))
    (test_r8_r8_effect_exact 0x10000014f 0xd2 (by decide) (by decide) (by decide))

theorem pinned14f (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op14f wide).off (op14f wide).raw := by
  change Slice image 0x14f [0x84, 0xD2]
  exact sectionAt (by decide +kernel)

noncomputable def op151 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x151 [0x74, 0x0D]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000151)
      (jcc_rel8_effect_step 0x100000151 4 0xd) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000151)
      (jcc_rel8_effect_exact 0x100000151 4 0xd) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned151 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op151 wide).off (op151 wide).raw := by
  change Slice image 0x151 [0x74, 0x0D]
  exact sectionAt (by decide +kernel)

noncomputable def op153 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x153 [0x0F, 0xBE, 0x50, 0x01]
    (movsx_r32_m8_effect_step_data 0x100000153 2 (.base 0 (.d8 0x1)) (by decide) (by decide) (by decide))
    (movsx_r32_m8_effect_exact_data 0x100000153 2 (.base 0 (.d8 0x1)) (by decide) (by decide) (by decide))

theorem pinned153 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op153 wide).off (op153 wide).raw := by
  change Slice image 0x153 [0x0F, 0xBE, 0x50, 0x01]
  exact sectionAt (by decide +kernel)

noncomputable def op157 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x157 [0x48, 0xFF, 0xC0]
    (inc_r64_effect_step 0x100000157 0x48 0xc0 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x100000157 0x48 0xc0 (by decide) (by decide) (by decide))

theorem pinned157 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op157 wide).off (op157 wide).raw := by
  change Slice image 0x157 [0x48, 0xFF, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op15a (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x15a [0x39, 0xD1]
    (cmp_r32_r32_effect_step 0x10000015a 0xd1 (by decide))
    (cmp_r32_r32_effect_exact 0x10000015a 0xd1 (by decide))

theorem pinned15a (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op15a wide).off (op15a wide).raw := by
  change Slice image 0x15a [0x39, 0xD1]
  exact sectionAt (by decide +kernel)

noncomputable def op15c [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x15c [0x75, 0xF1]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000015c)
      (jcc_rel8_effect_step 0x10000015c 5 0xf1) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000015c)
      (jcc_rel8_effect_exact 0x10000015c 5 0xf1) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned15c [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op15c wide).off (op15c wide).raw := by
  change Slice image 0x15c [0x75, 0xF1]
  exact sectionAt (by decide +kernel)

noncomputable def op15e [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x15e [0xEB, 0x02]
    (jmp_rel8_effect_step_data 0x10000015e 0x2 (Nat.lt_of_lt_of_le (by decide) wide))
    (jmp_rel8_effect_exact_data 0x10000015e 0x2 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned15e [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op15e wide).off (op15e wide).raw := by
  change Slice image 0x15e [0xEB, 0x02]
  exact sectionAt (by decide +kernel)

noncomputable def op160 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x160 [0x31, 0xC0]
    (xor_r32_r32_effect_step 0x100000160 0xc0 (by decide))
    (xor_r32_r32_effect_exact 0x100000160 0xc0 (by decide))

theorem pinned160 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op160 wide).off (op160 wide).raw := by
  change Slice image 0x160 [0x31, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op162 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x162 [0x5D]
    (pop_r64_effect_step_data 0x100000162 0x5d (by decide) (by decide))
    (pop_r64_effect_exact_data 0x100000162 0x5d (by decide))

theorem pinned162 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op162 wide).off (op162 wide).raw := by
  change Slice image 0x162 [0x5D]
  exact sectionAt (by decide +kernel)

noncomputable def op163 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x163 [0xC3]
    (ret_effect_step_data 0x100000163)
    (ret_effect_exact_data 0x100000163)

theorem pinned163 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op163 wide).off (op163 wide).raw := by
  change Slice image 0x163 [0xC3]
  exact sectionAt (by decide +kernel)

noncomputable def op164 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x164 [0x55]
    (push_r64_effect_step_data 0x100000164 0x55 (by decide))
    (push_r64_effect_exact_data 0x100000164 0x55 (by decide))

theorem pinned164 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op164 wide).off (op164 wide).raw := by
  change Slice image 0x164 [0x55]
  exact sectionAt (by decide +kernel)

noncomputable def op165 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x165 [0x48, 0x89, 0xE5]
    (mov_r64_r64_effect_step 0x100000165 0x48 0xe5 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100000165 0x48 0xe5 (by decide) (by decide))

theorem pinned165 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op165 wide).off (op165 wide).raw := by
  change Slice image 0x165 [0x48, 0x89, 0xE5]
  exact sectionAt (by decide +kernel)

noncomputable def op168 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x168 [0x48, 0x83, 0xEC, 0x10]
    (sub_r64_imm8_effect_step 0x100000168 0x48 0xec 0x10 (by decide) (by decide) (by decide))
    (sub_r64_imm8_effect_exact 0x100000168 0x48 0xec 0x10 (by decide) (by decide) (by decide))

theorem pinned168 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op168 wide).off (op168 wide).raw := by
  change Slice image 0x168 [0x48, 0x83, 0xEC, 0x10]
  exact sectionAt (by decide +kernel)

noncomputable def op16c (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x16c [0x48, 0x8D, 0x7D, 0xF0]
    (lea_r64_effect_step 0x10000016c 0x48 (by decide) 7 (.base 5 (.d8 0xf0)) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x10000016c 0x48 (by decide) 7 (.base 5 (.d8 0xf0)) (by decide) (by decide) (by decide))

theorem pinned16c (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op16c wide).off (op16c wide).raw := by
  change Slice image 0x16c [0x48, 0x8D, 0x7D, 0xF0]
  exact sectionAt (by decide +kernel)

noncomputable def op170 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x170 [0xE8, 0xF3, 0x00, 0x00, 0x00]
    (call_rel32_effect_step_data 0x100000170 0xf3 (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x100000170 0xf3 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned170 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op170 wide).off (op170 wide).raw := by
  change Slice image 0x170 [0xE8, 0xF3, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op175 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x175 [0x48, 0x85, 0xC0]
    (test_r64_r64_effect_step 0x100000175 0x48 0xc0 (by decide) (by decide))
    (test_r64_r64_effect_exact 0x100000175 0x48 0xc0 (by decide) (by decide))

theorem pinned175 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op175 wide).off (op175 wide).raw := by
  change Slice image 0x175 [0x48, 0x85, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op178 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x178 [0x78, 0x0E]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000178)
      (jcc_rel8_effect_step 0x100000178 8 0xe) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000178)
      (jcc_rel8_effect_exact 0x100000178 8 0xe) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned178 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op178 wide).off (op178 wide).raw := by
  change Slice image 0x178 [0x78, 0x0E]
  exact sectionAt (by decide +kernel)

noncomputable def op17a [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x17a [0x48, 0x69, 0x45, 0xF0, 0x00, 0xCA, 0x9A, 0x3B]
    (imul_r64_m64_imm32_effect_step_data 0x10000017a 0x48 (by decide) 0 (.base 5 (.d8 0xf0)) (by decide) (by decide) (by decide) 0x3b9aca00)
    (imul_r64_m64_imm32_effect_exact_data 0x10000017a 0x48 (by decide) 0 (.base 5 (.d8 0xf0)) (by decide) (by decide) (by decide) 0x3b9aca00)

theorem pinned17a [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op17a wide).off (op17a wide).raw := by
  change Slice image 0x17a [0x48, 0x69, 0x45, 0xF0, 0x00, 0xCA, 0x9A, 0x3B]
  exact sectionAt (by decide +kernel)

noncomputable def op182 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x182 [0x48, 0x03, 0x45, 0xF8]
    (add_r64_m64_effect_step_data 0x100000182 0x48 (by decide) 0 (.base 5 (.d8 0xf8)) (by decide) (by decide) (by decide))
    (add_r64_m64_effect_exact_data 0x100000182 0x48 (by decide) 0 (.base 5 (.d8 0xf8)) (by decide) (by decide) (by decide))

theorem pinned182 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op182 wide).off (op182 wide).raw := by
  change Slice image 0x182 [0x48, 0x03, 0x45, 0xF8]
  exact sectionAt (by decide +kernel)

noncomputable def op186 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x186 [0xEB, 0x02]
    (jmp_rel8_effect_step_data 0x100000186 0x2 (Nat.lt_of_lt_of_le (by decide) wide))
    (jmp_rel8_effect_exact_data 0x100000186 0x2 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned186 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op186 wide).off (op186 wide).raw := by
  change Slice image 0x186 [0xEB, 0x02]
  exact sectionAt (by decide +kernel)

noncomputable def op188 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x188 [0x31, 0xC0]
    (xor_r32_r32_effect_step 0x100000188 0xc0 (by decide))
    (xor_r32_r32_effect_exact 0x100000188 0xc0 (by decide))

theorem pinned188 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op188 wide).off (op188 wide).raw := by
  change Slice image 0x188 [0x31, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op18a (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x18a [0x48, 0x83, 0xC4, 0x10]
    (add_r64_imm8_effect_step 0x10000018a 0x48 0xc4 0x10 (by decide) (by decide) (by decide))
    (add_r64_imm8_effect_exact 0x10000018a 0x48 0xc4 0x10 (by decide) (by decide) (by decide))

theorem pinned18a (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op18a wide).off (op18a wide).raw := by
  change Slice image 0x18a [0x48, 0x83, 0xC4, 0x10]
  exact sectionAt (by decide +kernel)

noncomputable def op18e [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x18e [0x5D]
    (pop_r64_effect_step_data 0x10000018e 0x5d (by decide) (by decide))
    (pop_r64_effect_exact_data 0x10000018e 0x5d (by decide))

theorem pinned18e [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op18e wide).off (op18e wide).raw := by
  change Slice image 0x18e [0x5D]
  exact sectionAt (by decide +kernel)

noncomputable def op18f [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x18f [0xC3]
    (ret_effect_step_data 0x10000018f)
    (ret_effect_exact_data 0x10000018f)

theorem pinned18f [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op18f wide).off (op18f wide).raw := by
  change Slice image 0x18f [0xC3]
  exact sectionAt (by decide +kernel)

noncomputable def op190 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x190 [0x48, 0x8B, 0x47, 0x08]
    (mov_r64_m64_effect_step_data 0x100000190 0x48 (by decide) 0 (.base 7 (.d8 0x8)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x100000190 0x48 (by decide) 0 (.base 7 (.d8 0x8)) (by decide) (by decide) (by decide))

theorem pinned190 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op190 wide).off (op190 wide).raw := by
  change Slice image 0x190 [0x48, 0x8B, 0x47, 0x08]
  exact sectionAt (by decide +kernel)

noncomputable def op194 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x194 [0x4C, 0x8B, 0x47, 0x10]
    (mov_r64_m64_effect_step_data 0x100000194 0x4c (by decide) 0 (.base 7 (.d8 0x10)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x100000194 0x4c (by decide) 0 (.base 7 (.d8 0x10)) (by decide) (by decide) (by decide))

theorem pinned194 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op194 wide).off (op194 wide).raw := by
  change Slice image 0x194 [0x4C, 0x8B, 0x47, 0x10]
  exact sectionAt (by decide +kernel)

noncomputable def op198 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x198 [0x4C, 0x8D, 0x48, 0x01]
    (lea_r64_effect_step 0x100000198 0x4c (by decide) 1 (.base 0 (.d8 0x1)) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100000198 0x4c (by decide) 1 (.base 0 (.d8 0x1)) (by decide) (by decide) (by decide))

theorem pinned198 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op198 wide).off (op198 wide).raw := by
  change Slice image 0x198 [0x4C, 0x8D, 0x48, 0x01]
  exact sectionAt (by decide +kernel)

noncomputable def op19c (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x19c [0x49, 0x89, 0xC2]
    (mov_r64_r64_effect_step 0x10000019c 0x49 0xc2 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x10000019c 0x49 0xc2 (by decide) (by decide))

theorem pinned19c (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op19c wide).off (op19c wide).raw := by
  change Slice image 0x19c [0x49, 0x89, 0xC2]
  exact sectionAt (by decide +kernel)

noncomputable def op19f (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x19f [0x49, 0xF7, 0xD2]
    (not_r64_effect_step 0x10000019f 0x49 0xd2 (by decide) (by decide) (by decide))
    (not_r64_effect_exact 0x10000019f 0x49 0xd2 (by decide) (by decide) (by decide))

theorem pinned19f (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op19f wide).off (op19f wide).raw := by
  change Slice image 0x19f [0x49, 0xF7, 0xD2]
  exact sectionAt (by decide +kernel)

noncomputable def op1a2 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1a2 [0x4D, 0x01, 0xC2]
    (add_r64_r64_effect_step 0x1000001a2 0x4d 0xc2 (by decide) (by decide))
    (add_r64_r64_effect_exact 0x1000001a2 0x4d 0xc2 (by decide) (by decide))

theorem pinned1a2 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1a2 wide).off (op1a2 wide).raw := by
  change Slice image 0x1a2 [0x4D, 0x01, 0xC2]
  exact sectionAt (by decide +kernel)

noncomputable def op1a5 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1a5 [0x31, 0xC9]
    (xor_r32_r32_effect_step 0x1000001a5 0xc9 (by decide))
    (xor_r32_r32_effect_exact 0x1000001a5 0xc9 (by decide))

theorem pinned1a5 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1a5 wide).off (op1a5 wide).raw := by
  change Slice image 0x1a5 [0x31, 0xC9]
  exact sectionAt (by decide +kernel)

noncomputable def op1a7 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1a7 [0x4D, 0x39, 0xC8]
    (cmp_r64_r64_effect_step 0x1000001a7 0x4d 0xc8 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x1000001a7 0x4d 0xc8 (by decide) (by decide))

theorem pinned1a7 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1a7 wide).off (op1a7 wide).raw := by
  change Slice image 0x1a7 [0x4D, 0x39, 0xC8]
  exact sectionAt (by decide +kernel)

noncomputable def op1aa (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1aa [0x49, 0x0F, 0x47, 0xCA]
    (StepEffect.atFlags fun c => (cmov_r64_r64_effect_step 0x1000001aa 7 0x49 (by decide) 0xca (by decide) c))
    (StepExact.atFlags fun c => (cmov_r64_r64_effect_exact 0x1000001aa 7 0x49 (by decide) 0xca (by decide) c))

theorem pinned1aa (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1aa wide).off (op1aa wide).raw := by
  change Slice image 0x1aa [0x49, 0x0F, 0x47, 0xCA]
  exact sectionAt (by decide +kernel)

noncomputable def op1ae (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1ae [0x48, 0x39, 0xD1]
    (cmp_r64_r64_effect_step 0x1000001ae 0x48 0xd1 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x1000001ae 0x48 0xd1 (by decide) (by decide))

theorem pinned1ae (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1ae wide).off (op1ae wide).raw := by
  change Slice image 0x1ae [0x48, 0x39, 0xD1]
  exact sectionAt (by decide +kernel)

noncomputable def op1b1 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1b1 [0x73, 0x0A]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000001b1)
      (jcc_rel8_effect_step 0x1000001b1 3 0xa) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000001b1)
      (jcc_rel8_effect_exact 0x1000001b1 3 0xa) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned1b1 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1b1 wide).off (op1b1 wide).raw := by
  change Slice image 0x1b1 [0x73, 0x0A]
  exact sectionAt (by decide +kernel)

noncomputable def op1b3 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1b3 [0xC7, 0x47, 0x18, 0x01, 0x00, 0x00, 0x00]
    (mov_m32_imm32_effect_step_data 0x1000001b3 (.base 7 (.d8 0x18)) (by decide) (by decide) (by decide) 0x1)
    (mov_m32_imm32_effect_exact_data 0x1000001b3 (.base 7 (.d8 0x18)) (by decide) (by decide) (by decide) 0x1)

theorem pinned1b3 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1b3 wide).off (op1b3 wide).raw := by
  change Slice image 0x1b3 [0xC7, 0x47, 0x18, 0x01, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1ba (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1ba [0x48, 0x89, 0xCA]
    (mov_r64_r64_effect_step 0x1000001ba 0x48 0xca (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000001ba 0x48 0xca (by decide) (by decide))

theorem pinned1ba (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1ba wide).off (op1ba wide).raw := by
  change Slice image 0x1ba [0x48, 0x89, 0xCA]
  exact sectionAt (by decide +kernel)

noncomputable def op1bd (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1bd [0x48, 0x85, 0xD2]
    (test_r64_r64_effect_step 0x1000001bd 0x48 0xd2 (by decide) (by decide))
    (test_r64_r64_effect_exact 0x1000001bd 0x48 0xd2 (by decide) (by decide))

theorem pinned1bd (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1bd wide).off (op1bd wide).raw := by
  change Slice image 0x1bd [0x48, 0x85, 0xD2]
  exact sectionAt (by decide +kernel)

noncomputable def op1c0 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1c0 [0x74, 0x1E]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000001c0)
      (jcc_rel8_effect_step 0x1000001c0 4 0x1e) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000001c0)
      (jcc_rel8_effect_exact 0x1000001c0 4 0x1e) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned1c0 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1c0 wide).off (op1c0 wide).raw := by
  change Slice image 0x1c0 [0x74, 0x1E]
  exact sectionAt (by decide +kernel)

noncomputable def op1c2 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1c2 [0x55]
    (push_r64_effect_step_data 0x1000001c2 0x55 (by decide))
    (push_r64_effect_exact_data 0x1000001c2 0x55 (by decide))

theorem pinned1c2 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1c2 wide).off (op1c2 wide).raw := by
  change Slice image 0x1c2 [0x55]
  exact sectionAt (by decide +kernel)

noncomputable def op1c3 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1c3 [0x48, 0x89, 0xE5]
    (mov_r64_r64_effect_step 0x1000001c3 0x48 0xe5 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000001c3 0x48 0xe5 (by decide) (by decide))

theorem pinned1c3 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1c3 wide).off (op1c3 wide).raw := by
  change Slice image 0x1c3 [0x48, 0x89, 0xE5]
  exact sectionAt (by decide +kernel)

noncomputable def op1c6 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1c6 [0x48, 0x03, 0x07]
    (add_r64_m64_effect_step_data 0x1000001c6 0x48 (by decide) 0 (.base 7 .none) (by decide) (by decide) (by decide))
    (add_r64_m64_effect_exact_data 0x1000001c6 0x48 (by decide) 0 (.base 7 .none) (by decide) (by decide) (by decide))

theorem pinned1c6 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1c6 wide).off (op1c6 wide).raw := by
  change Slice image 0x1c6 [0x48, 0x03, 0x07]
  exact sectionAt (by decide +kernel)

noncomputable def op1c9 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1c9 [0x31, 0xC9]
    (xor_r32_r32_effect_step 0x1000001c9 0xc9 (by decide))
    (xor_r32_r32_effect_exact 0x1000001c9 0xc9 (by decide))

theorem pinned1c9 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1c9 wide).off (op1c9 wide).raw := by
  change Slice image 0x1c9 [0x31, 0xC9]
  exact sectionAt (by decide +kernel)

noncomputable def op1cb [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1cb [0x44, 0x8A, 0x04, 0x0E]
    (mov_r8_m8_rex_effect_step_data 0x1000001cb 0x44 (by decide) 0 (.sib 6 (some 1) 0 .none) (by decide) (by decide) (by decide))
    (mov_r8_m8_rex_effect_exact_data 0x1000001cb 0x44 (by decide) 0 (.sib 6 (some 1) 0 .none) (by decide) (by decide) (by decide))

theorem pinned1cb [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1cb wide).off (op1cb wide).raw := by
  change Slice image 0x1cb [0x44, 0x8A, 0x04, 0x0E]
  exact sectionAt (by decide +kernel)

noncomputable def op1cf [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1cf [0x44, 0x88, 0x04, 0x08]
    (mov_m8_r8_rex_effect_step_data 0x1000001cf 0x44 (by decide) 0 (.sib 0 (some 1) 0 .none) (by decide) (by decide) (by decide))
    (mov_m8_r8_rex_effect_exact_data 0x1000001cf 0x44 (by decide) 0 (.sib 0 (some 1) 0 .none) (by decide) (by decide) (by decide))

theorem pinned1cf [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1cf wide).off (op1cf wide).raw := by
  change Slice image 0x1cf [0x44, 0x88, 0x04, 0x08]
  exact sectionAt (by decide +kernel)

noncomputable def op1d3 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1d3 [0x48, 0xFF, 0xC1]
    (inc_r64_effect_step 0x1000001d3 0x48 0xc1 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x1000001d3 0x48 0xc1 (by decide) (by decide) (by decide))

theorem pinned1d3 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1d3 wide).off (op1d3 wide).raw := by
  change Slice image 0x1d3 [0x48, 0xFF, 0xC1]
  exact sectionAt (by decide +kernel)

noncomputable def op1d6 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1d6 [0x48, 0x39, 0xCA]
    (cmp_r64_r64_effect_step 0x1000001d6 0x48 0xca (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x1000001d6 0x48 0xca (by decide) (by decide))

theorem pinned1d6 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1d6 wide).off (op1d6 wide).raw := by
  change Slice image 0x1d6 [0x48, 0x39, 0xCA]
  exact sectionAt (by decide +kernel)

noncomputable def op1d9 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1d9 [0x75, 0xF0]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000001d9)
      (jcc_rel8_effect_step 0x1000001d9 5 0xf0) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000001d9)
      (jcc_rel8_effect_exact 0x1000001d9 5 0xf0) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned1d9 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1d9 wide).off (op1d9 wide).raw := by
  change Slice image 0x1d9 [0x75, 0xF0]
  exact sectionAt (by decide +kernel)

noncomputable def op1db [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1db [0x48, 0x8B, 0x47, 0x08]
    (mov_r64_m64_effect_step_data 0x1000001db 0x48 (by decide) 0 (.base 7 (.d8 0x8)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x1000001db 0x48 (by decide) 0 (.base 7 (.d8 0x8)) (by decide) (by decide) (by decide))

theorem pinned1db [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1db wide).off (op1db wide).raw := by
  change Slice image 0x1db [0x48, 0x8B, 0x47, 0x08]
  exact sectionAt (by decide +kernel)

noncomputable def op1df [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1df [0x5D]
    (pop_r64_effect_step_data 0x1000001df 0x5d (by decide) (by decide))
    (pop_r64_effect_exact_data 0x1000001df 0x5d (by decide))

theorem pinned1df [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1df wide).off (op1df wide).raw := by
  change Slice image 0x1df [0x5D]
  exact sectionAt (by decide +kernel)

noncomputable def op1e0 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1e0 [0x48, 0x01, 0xD0]
    (add_r64_r64_effect_step 0x1000001e0 0x48 0xd0 (by decide) (by decide))
    (add_r64_r64_effect_exact 0x1000001e0 0x48 0xd0 (by decide) (by decide))

theorem pinned1e0 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1e0 wide).off (op1e0 wide).raw := by
  change Slice image 0x1e0 [0x48, 0x01, 0xD0]
  exact sectionAt (by decide +kernel)

noncomputable def op1e3 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1e3 [0x48, 0x89, 0x47, 0x08]
    (mov_m64_r64_effect_step_data 0x1000001e3 0x48 (by decide) 0 (.base 7 (.d8 0x8)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x1000001e3 0x48 (by decide) 0 (.base 7 (.d8 0x8)) (by decide) (by decide) (by decide))

theorem pinned1e3 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1e3 wide).off (op1e3 wide).raw := by
  change Slice image 0x1e3 [0x48, 0x89, 0x47, 0x08]
  exact sectionAt (by decide +kernel)

noncomputable def op1e7 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1e7 [0xC3]
    (ret_effect_step_data 0x1000001e7)
    (ret_effect_exact_data 0x1000001e7)

theorem pinned1e7 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1e7 wide).off (op1e7 wide).raw := by
  change Slice image 0x1e7 [0xC3]
  exact sectionAt (by decide +kernel)

noncomputable def op1e8 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1e8 [0x55]
    (push_r64_effect_step_data 0x1000001e8 0x55 (by decide))
    (push_r64_effect_exact_data 0x1000001e8 0x55 (by decide))

theorem pinned1e8 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1e8 wide).off (op1e8 wide).raw := by
  change Slice image 0x1e8 [0x55]
  exact sectionAt (by decide +kernel)

noncomputable def op1e9 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1e9 [0x48, 0x89, 0xE5]
    (mov_r64_r64_effect_step 0x1000001e9 0x48 0xe5 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000001e9 0x48 0xe5 (by decide) (by decide))

theorem pinned1e9 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1e9 wide).off (op1e9 wide).raw := by
  change Slice image 0x1e9 [0x48, 0x89, 0xE5]
  exact sectionAt (by decide +kernel)

noncomputable def op1ec (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1ec [0x48, 0xC7, 0xC2, 0xFF, 0xFF, 0xFF, 0xFF]
    (mov_r64_imm32_effect_step 0x1000001ec 0x48 0xc2 (by decide) (by decide) (by decide) 0xffffffff)
    (mov_r64_imm32_effect_exact 0x1000001ec 0x48 0xc2 (by decide) (by decide) (by decide) 0xffffffff)

theorem pinned1ec (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1ec wide).off (op1ec wide).raw := by
  change Slice image 0x1ec [0x48, 0xC7, 0xC2, 0xFF, 0xFF, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op1f3 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1f3 [0x80, 0x7C, 0x16, 0x01, 0x00]
    (cmp_m8_imm8_effect_step_data 0x1000001f3 (.sib 6 (some 2) 0 (.d8 0x1)) (by decide) (by decide) (by decide) 0x0)
    (cmp_m8_imm8_effect_exact_data 0x1000001f3 (.sib 6 (some 2) 0 (.d8 0x1)) (by decide) (by decide) (by decide) 0x0)

theorem pinned1f3 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1f3 wide).off (op1f3 wide).raw := by
  change Slice image 0x1f3 [0x80, 0x7C, 0x16, 0x01, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1f8 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1f8 [0x48, 0x8D, 0x52, 0x01]
    (lea_r64_effect_step 0x1000001f8 0x48 (by decide) 2 (.base 2 (.d8 0x1)) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000001f8 0x48 (by decide) 2 (.base 2 (.d8 0x1)) (by decide) (by decide) (by decide))

theorem pinned1f8 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1f8 wide).off (op1f8 wide).raw := by
  change Slice image 0x1f8 [0x48, 0x8D, 0x52, 0x01]
  exact sectionAt (by decide +kernel)

noncomputable def op1fc [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1fc [0x75, 0xF5]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000001fc)
      (jcc_rel8_effect_step 0x1000001fc 5 0xf5) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000001fc)
      (jcc_rel8_effect_exact 0x1000001fc 5 0xf5) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned1fc [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1fc wide).off (op1fc wide).raw := by
  change Slice image 0x1fc [0x75, 0xF5]
  exact sectionAt (by decide +kernel)

noncomputable def op1fe [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1fe [0x5D]
    (pop_r64_effect_step_data 0x1000001fe 0x5d (by decide) (by decide))
    (pop_r64_effect_exact_data 0x1000001fe 0x5d (by decide))

theorem pinned1fe [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1fe wide).off (op1fe wide).raw := by
  change Slice image 0x1fe [0x5D]
  exact sectionAt (by decide +kernel)

noncomputable def op1ff [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1ff [0xE9, 0x8C, 0xFF, 0xFF, 0xFF]
    (jmp_rel32_effect_step_data 0x1000001ff 0xffffff8c (Nat.lt_of_lt_of_le (by decide) wide))
    (jmp_rel32_effect_exact_data 0x1000001ff 0xffffff8c (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned1ff [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1ff wide).off (op1ff wide).raw := by
  change Slice image 0x1ff [0xE9, 0x8C, 0xFF, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op204 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x204 [0x55]
    (push_r64_effect_step_data 0x100000204 0x55 (by decide))
    (push_r64_effect_exact_data 0x100000204 0x55 (by decide))

theorem pinned204 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op204 wide).off (op204 wide).raw := by
  change Slice image 0x204 [0x55]
  exact sectionAt (by decide +kernel)

noncomputable def op205 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x205 [0x48, 0x89, 0xE5]
    (mov_r64_r64_effect_step 0x100000205 0x48 0xe5 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100000205 0x48 0xe5 (by decide) (by decide))

theorem pinned205 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op205 wide).off (op205 wide).raw := by
  change Slice image 0x205 [0x48, 0x89, 0xE5]
  exact sectionAt (by decide +kernel)

noncomputable def op208 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x208 [0x48, 0x83, 0xEC, 0x20]
    (sub_r64_imm8_effect_step 0x100000208 0x48 0xec 0x20 (by decide) (by decide) (by decide))
    (sub_r64_imm8_effect_exact 0x100000208 0x48 0xec 0x20 (by decide) (by decide) (by decide))

theorem pinned208 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op208 wide).off (op208 wide).raw := by
  change Slice image 0x208 [0x48, 0x83, 0xEC, 0x20]
  exact sectionAt (by decide +kernel)

noncomputable def op20c (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x20c [0x49, 0x89, 0xF0]
    (mov_r64_r64_effect_step 0x10000020c 0x49 0xf0 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x10000020c 0x49 0xf0 (by decide) (by decide))

theorem pinned20c (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op20c wide).off (op20c wide).raw := by
  change Slice image 0x20c [0x49, 0x89, 0xF0]
  exact sectionAt (by decide +kernel)

noncomputable def op20f (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x20f [0x48, 0x8D, 0x75, 0xF5]
    (lea_r64_effect_step 0x10000020f 0x48 (by decide) 6 (.base 5 (.d8 0xf5)) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x10000020f 0x48 (by decide) 6 (.base 5 (.d8 0xf5)) (by decide) (by decide) (by decide))

theorem pinned20f (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op20f wide).off (op20f wide).raw := by
  change Slice image 0x20f [0x48, 0x8D, 0x75, 0xF5]
  exact sectionAt (by decide +kernel)

noncomputable def op213 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x213 [0x31, 0xC9]
    (xor_r32_r32_effect_step 0x100000213 0xc9 (by decide))
    (xor_r32_r32_effect_exact 0x100000213 0xc9 (by decide))

theorem pinned213 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op213 wide).off (op213 wide).raw := by
  change Slice image 0x213 [0x31, 0xC9]
  exact sectionAt (by decide +kernel)

noncomputable def op215 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x215 [0x49, 0xB9, 0xCD, 0xCC, 0xCC, 0xCC, 0xCC, 0xCC, 0xCC, 0xCC]
    (mov_r64_imm64_effect_step 0x100000215 0x49 0xb9 (by decide) (by decide) 0xcccccccccccccccd)
    (mov_r64_imm64_effect_exact 0x100000215 0x49 0xb9 (by decide) (by decide) 0xcccccccccccccccd)

theorem pinned215 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op215 wide).off (op215 wide).raw := by
  change Slice image 0x215 [0x49, 0xB9, 0xCD, 0xCC, 0xCC, 0xCC, 0xCC, 0xCC, 0xCC, 0xCC]
  exact sectionAt (by decide +kernel)

noncomputable def op21f (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x21f [0x49, 0xBA, 0x00, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00]
    (mov_r64_imm64_effect_step 0x10000021f 0x49 0xba (by decide) (by decide) 0x100000000)
    (mov_r64_imm64_effect_exact 0x10000021f 0x49 0xba (by decide) (by decide) 0x100000000)

theorem pinned21f (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op21f wide).off (op21f wide).raw := by
  change Slice image 0x21f [0x49, 0xBA, 0x00, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op229 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x229 [0x4C, 0x89, 0xC0]
    (mov_r64_r64_effect_step 0x100000229 0x4c 0xc0 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100000229 0x4c 0xc0 (by decide) (by decide))

theorem pinned229 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op229 wide).off (op229 wide).raw := by
  change Slice image 0x229 [0x4C, 0x89, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op22c (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x22c [0x49, 0xF7, 0xE1]
    (mul_r64_effect_step 0x10000022c 0x49 0xe1 (by decide) (by decide) (by decide))
    (mul_r64_effect_exact 0x10000022c 0x49 0xe1 (by decide) (by decide) (by decide))

theorem pinned22c (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op22c wide).off (op22c wide).raw := by
  change Slice image 0x22c [0x49, 0xF7, 0xE1]
  exact sectionAt (by decide +kernel)

noncomputable def op22f (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x22f [0x4C, 0x01, 0xD1]
    (add_r64_r64_effect_step 0x10000022f 0x4c 0xd1 (by decide) (by decide))
    (add_r64_r64_effect_exact 0x10000022f 0x4c 0xd1 (by decide) (by decide))

theorem pinned22f (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op22f wide).off (op22f wide).raw := by
  change Slice image 0x22f [0x4C, 0x01, 0xD1]
  exact sectionAt (by decide +kernel)

noncomputable def op232 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x232 [0x48, 0xC1, 0xEA, 0x03]
    (shr_r64_imm8_effect_step 0x100000232 0x48 0xea 0x3 (by decide) (by decide) (by decide))
    (shr_r64_imm8_effect_exact 0x100000232 0x48 0xea 0x3 (by decide) (by decide) (by decide))

theorem pinned232 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op232 wide).off (op232 wide).raw := by
  change Slice image 0x232 [0x48, 0xC1, 0xEA, 0x03]
  exact sectionAt (by decide +kernel)

noncomputable def op236 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x236 [0x8D, 0x04, 0x12]
    (lea_r32_effect_step 0x100000236 0 (.sib 2 (some 2) 0 .none) (by decide) (by decide) (by decide))
    (lea_r32_effect_exact 0x100000236 0 (.sib 2 (some 2) 0 .none) (by decide) (by decide) (by decide))

theorem pinned236 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op236 wide).off (op236 wide).raw := by
  change Slice image 0x236 [0x8D, 0x04, 0x12]
  exact sectionAt (by decide +kernel)

noncomputable def op239 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x239 [0x8D, 0x04, 0x80]
    (lea_r32_effect_step 0x100000239 0 (.sib 0 (some 0) 2 .none) (by decide) (by decide) (by decide))
    (lea_r32_effect_exact 0x100000239 0 (.sib 0 (some 0) 2 .none) (by decide) (by decide) (by decide))

theorem pinned239 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op239 wide).off (op239 wide).raw := by
  change Slice image 0x239 [0x8D, 0x04, 0x80]
  exact sectionAt (by decide +kernel)

noncomputable def op23c (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x23c [0x45, 0x89, 0xC3]
    (mov_r32_r32_rex_effect_step 0x10000023c 0x45 0xc3 (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x10000023c 0x45 0xc3 (by decide) (by decide))

theorem pinned23c (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op23c wide).off (op23c wide).raw := by
  change Slice image 0x23c [0x45, 0x89, 0xC3]
  exact sectionAt (by decide +kernel)

noncomputable def op23f (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x23f [0x41, 0x29, 0xC3]
    (sub_r32_r32_rex_effect_step 0x10000023f 0x41 0xc3 (by decide) (by decide))
    (sub_r32_r32_rex_effect_exact 0x10000023f 0x41 0xc3 (by decide) (by decide))

theorem pinned23f (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op23f wide).off (op23f wide).raw := by
  change Slice image 0x23f [0x41, 0x29, 0xC3]
  exact sectionAt (by decide +kernel)

noncomputable def op242 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x242 [0x41, 0x80, 0xCB, 0x30]
    (or_r8_imm8_rex_effect_step 0x100000242 0x41 0xcb 0x30 (by decide) (by decide) (by decide))
    (or_r8_imm8_rex_effect_exact 0x100000242 0x41 0xcb 0x30 (by decide) (by decide) (by decide))

theorem pinned242 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op242 wide).off (op242 wide).raw := by
  change Slice image 0x242 [0x41, 0x80, 0xCB, 0x30]
  exact sectionAt (by decide +kernel)

noncomputable def op246 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x246 [0x44, 0x88, 0x5E, 0xFF]
    (mov_m8_r8_rex_effect_step_data 0x100000246 0x44 (by decide) 3 (.base 6 (.d8 0xff)) (by decide) (by decide) (by decide))
    (mov_m8_r8_rex_effect_exact_data 0x100000246 0x44 (by decide) 3 (.base 6 (.d8 0xff)) (by decide) (by decide) (by decide))

theorem pinned246 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op246 wide).off (op246 wide).raw := by
  change Slice image 0x246 [0x44, 0x88, 0x5E, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op24a (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x24a [0x48, 0xFF, 0xCE]
    (dec_r64_effect_step 0x10000024a 0x48 0xce (by decide) (by decide) (by decide))
    (dec_r64_effect_exact 0x10000024a 0x48 0xce (by decide) (by decide) (by decide))

theorem pinned24a (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op24a wide).off (op24a wide).raw := by
  change Slice image 0x24a [0x48, 0xFF, 0xCE]
  exact sectionAt (by decide +kernel)

noncomputable def op24d (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x24d [0x49, 0x83, 0xF8, 0x09]
    (cmp_r64_imm8_effect_step 0x10000024d 0x49 0xf8 0x9 (by decide) (by decide) (by decide))
    (cmp_r64_imm8_effect_exact 0x10000024d 0x49 0xf8 0x9 (by decide) (by decide) (by decide))

theorem pinned24d (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op24d wide).off (op24d wide).raw := by
  change Slice image 0x24d [0x49, 0x83, 0xF8, 0x09]
  exact sectionAt (by decide +kernel)

noncomputable def op251 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x251 [0x49, 0x89, 0xD0]
    (mov_r64_r64_effect_step 0x100000251 0x49 0xd0 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100000251 0x49 0xd0 (by decide) (by decide))

theorem pinned251 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op251 wide).off (op251 wide).raw := by
  change Slice image 0x251 [0x49, 0x89, 0xD0]
  exact sectionAt (by decide +kernel)

noncomputable def op254 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x254 [0x77, 0xD3]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000254)
      (jcc_rel8_effect_step 0x100000254 7 0xd3) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000254)
      (jcc_rel8_effect_exact 0x100000254 7 0xd3) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned254 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op254 wide).off (op254 wide).raw := by
  change Slice image 0x254 [0x77, 0xD3]
  exact sectionAt (by decide +kernel)

noncomputable def op256 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x256 [0x48, 0xC1, 0xF9, 0x20]
    (sar_r64_imm8_effect_step 0x100000256 0x48 0xf9 0x20 (by decide) (by decide) (by decide))
    (sar_r64_imm8_effect_exact 0x100000256 0x48 0xf9 0x20 (by decide) (by decide) (by decide))

theorem pinned256 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op256 wide).off (op256 wide).raw := by
  change Slice image 0x256 [0x48, 0xC1, 0xF9, 0x20]
  exact sectionAt (by decide +kernel)

noncomputable def op25a (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x25a [0x48, 0x89, 0xCA]
    (mov_r64_r64_effect_step 0x10000025a 0x48 0xca (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x10000025a 0x48 0xca (by decide) (by decide))

theorem pinned25a (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op25a wide).off (op25a wide).raw := by
  change Slice image 0x25a [0x48, 0x89, 0xCA]
  exact sectionAt (by decide +kernel)

noncomputable def op25d [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x25d [0xE8, 0x2E, 0xFF, 0xFF, 0xFF]
    (call_rel32_effect_step_data 0x10000025d 0xffffff2e (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x10000025d 0xffffff2e (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned25d [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op25d wide).off (op25d wide).raw := by
  change Slice image 0x25d [0xE8, 0x2E, 0xFF, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op262 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x262 [0x48, 0x83, 0xC4, 0x20]
    (add_r64_imm8_effect_step 0x100000262 0x48 0xc4 0x20 (by decide) (by decide) (by decide))
    (add_r64_imm8_effect_exact 0x100000262 0x48 0xc4 0x20 (by decide) (by decide) (by decide))

theorem pinned262 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op262 wide).off (op262 wide).raw := by
  change Slice image 0x262 [0x48, 0x83, 0xC4, 0x20]
  exact sectionAt (by decide +kernel)

noncomputable def op266 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x266 [0x5D]
    (pop_r64_effect_step_data 0x100000266 0x5d (by decide) (by decide))
    (pop_r64_effect_exact_data 0x100000266 0x5d (by decide))

theorem pinned266 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op266 wide).off (op266 wide).raw := by
  change Slice image 0x266 [0x5D]
  exact sectionAt (by decide +kernel)

noncomputable def op267 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x267 [0xC3]
    (ret_effect_step_data 0x100000267)
    (ret_effect_exact_data 0x100000267)

theorem pinned267 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op267 wide).off (op267 wide).raw := by
  change Slice image 0x267 [0xC3]
  exact sectionAt (by decide +kernel)

noncomputable def op268 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x268 [0x55]
    (push_r64_effect_step_data 0x100000268 0x55 (by decide))
    (push_r64_effect_exact_data 0x100000268 0x55 (by decide))

theorem pinned268 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op268 wide).off (op268 wide).raw := by
  change Slice image 0x268 [0x55]
  exact sectionAt (by decide +kernel)

noncomputable def op269 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x269 [0x48, 0x89, 0xE5]
    (mov_r64_r64_effect_step 0x100000269 0x48 0xe5 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100000269 0x48 0xe5 (by decide) (by decide))

theorem pinned269 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op269 wide).off (op269 wide).raw := by
  change Slice image 0x269 [0x48, 0x89, 0xE5]
  exact sectionAt (by decide +kernel)

noncomputable def op26c (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x26c [0x48, 0x89, 0xFE]
    (mov_r64_r64_effect_step 0x10000026c 0x48 0xfe (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x10000026c 0x48 0xfe (by decide) (by decide))

theorem pinned26c (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op26c wide).off (op26c wide).raw := by
  change Slice image 0x26c [0x48, 0x89, 0xFE]
  exact sectionAt (by decide +kernel)

noncomputable def op26f (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x26f [0xBF, 0x01, 0x00, 0x00, 0x00]
    (mov_r32_imm32_effect_step 0x10000026f 0xbf (by decide) 0x1)
    (mov_r32_imm32_effect_exact 0x10000026f 0xbf (by decide) 0x1)

theorem pinned26f (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op26f wide).off (op26f wide).raw := by
  change Slice image 0x26f [0xBF, 0x01, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op274 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x274 [0xB8, 0x20, 0x00, 0x00, 0x00]
    (mov_r32_imm32_effect_step 0x100000274 0xb8 (by decide) 0x20)
    (mov_r32_imm32_effect_exact 0x100000274 0xb8 (by decide) 0x20)

theorem pinned274 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op274 wide).off (op274 wide).raw := by
  change Slice image 0x274 [0xB8, 0x20, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

omit [Bindings] in
theorem pinned279 : Slice image 0x279 [0x0F, 0x05] :=
  sectionAt (by decide +kernel)

noncomputable def op27b [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x27b [0x5D]
    (pop_r64_effect_step_data 0x10000027b 0x5d (by decide) (by decide))
    (pop_r64_effect_exact_data 0x10000027b 0x5d (by decide))

theorem pinned27b [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op27b wide).off (op27b wide).raw := by
  change Slice image 0x27b [0x5D]
  exact sectionAt (by decide +kernel)

noncomputable def op27c [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x27c [0xC3]
    (ret_effect_step_data 0x10000027c)
    (ret_effect_exact_data 0x10000027c)

theorem pinned27c [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op27c wide).off (op27c wide).raw := by
  change Slice image 0x27c [0xC3]
  exact sectionAt (by decide +kernel)

end JobChannel.HTTPS.Agent.ServiceElf.Ops
