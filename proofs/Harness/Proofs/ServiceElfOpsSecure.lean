import Harness.Proofs.ServiceElfSteps
import X86Proofs.Instructions.Add.Generated.Imm32.Triple
import X86Proofs.Instructions.Add.Generated.Imm8.Triple
import X86Proofs.Instructions.Add.Generated.RR.Triple
import X86Proofs.Instructions.And.Generated.R8.Triple
import X86Proofs.Instructions.Branch.Triple
import X86Proofs.Instructions.Call.Triple
import X86Proofs.Instructions.Cmov.Generated.RR.Triple
import X86Proofs.Instructions.Cmp.Generated.Imm8.Triple
import X86Proofs.Instructions.Cmp.Generated.M8Imm8.Triple
import X86Proofs.Instructions.Cmp.Generated.MImm32.Triple
import X86Proofs.Instructions.Cmp.Generated.RM.Triple
import X86Proofs.Instructions.Cmp.Generated.RR.Triple
import X86Proofs.Instructions.Lea.Triple
import X86Proofs.Instructions.Mov.Generated.M8R8.Triple
import X86Proofs.Instructions.Mov.Generated.MoffsLoad.Triple
import X86Proofs.Instructions.Mov.Generated.R8Imm8.Triple
import X86Proofs.Instructions.Mov.Triple
import X86Proofs.Instructions.MovLoad.Triple
import X86Proofs.Instructions.MovStore.Triple
import X86Proofs.Instructions.Movzx.Generated.RR8.Triple
import X86Proofs.Instructions.Mul.Generated.R.Triple
import X86Proofs.Instructions.Not.Generated.R.Triple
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

noncomputable def op12aa [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x12aa [0x55]
    (push_r64_effect_step_data 0x1000012aa 0x55 (by decide))
    (push_r64_effect_exact_data 0x1000012aa 0x55 (by decide))

theorem pinned12aa [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op12aa wide).off (op12aa wide).raw := by
  change Slice image 0x12aa [0x55]
  exact sectionAt (by decide +kernel)

noncomputable def op12ab (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x12ab [0x48, 0x89, 0xE5]
    (mov_r64_r64_effect_step 0x1000012ab 0x48 0xe5 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000012ab 0x48 0xe5 (by decide) (by decide))

theorem pinned12ab (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op12ab wide).off (op12ab wide).raw := by
  change Slice image 0x12ab [0x48, 0x89, 0xE5]
  exact sectionAt (by decide +kernel)

noncomputable def op12ae [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x12ae [0xE8, 0xB1, 0xEE, 0xFF, 0xFF]
    (call_rel32_effect_step_data 0x1000012ae 0xffffeeb1 (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x1000012ae 0xffffeeb1 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned12ae [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op12ae wide).off (op12ae wide).raw := by
  change Slice image 0x12ae [0xE8, 0xB1, 0xEE, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op12b3 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x12b3 [0x48, 0x85, 0xC0]
    (test_r64_r64_effect_step 0x1000012b3 0x48 0xc0 (by decide) (by decide))
    (test_r64_r64_effect_exact 0x1000012b3 0x48 0xc0 (by decide) (by decide))

theorem pinned12b3 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op12b3 wide).off (op12b3 wide).raw := by
  change Slice image 0x12b3 [0x48, 0x85, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op12b6 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x12b6 [0x0F, 0x95, 0xC1]
    (StepEffect.atFlags fun c => (setcc_r8_effect_step 0x1000012b6 5 0xc1 (by decide) (by decide) c))
    (StepExact.atFlags fun c => (setcc_r8_effect_exact 0x1000012b6 5 0xc1 (by decide) (by decide) c))

theorem pinned12b6 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op12b6 wide).off (op12b6 wide).raw := by
  change Slice image 0x12b6 [0x0F, 0x95, 0xC1]
  exact sectionAt (by decide +kernel)

noncomputable def op12b9 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x12b9 [0x48, 0x3B, 0x05, 0x58, 0xEE, 0x05, 0x00]
    (cmp_r64_m64_effect_step_data 0x1000012b9 0x48 (by decide) 0 (.rip 0x5ee58) (by decide) (by decide) (by decide))
    (cmp_r64_m64_effect_exact_data 0x1000012b9 0x48 (by decide) 0 (.rip 0x5ee58) (by decide) (by decide) (by decide))

theorem pinned12b9 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op12b9 wide).off (op12b9 wide).raw := by
  change Slice image 0x12b9 [0x48, 0x3B, 0x05, 0x58, 0xEE, 0x05, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op12c0 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x12c0 [0x0F, 0x92, 0xC2]
    (StepEffect.atFlags fun c => (setcc_r8_effect_step 0x1000012c0 2 0xc2 (by decide) (by decide) c))
    (StepExact.atFlags fun c => (setcc_r8_effect_exact 0x1000012c0 2 0xc2 (by decide) (by decide) c))

theorem pinned12c0 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op12c0 wide).off (op12c0 wide).raw := by
  change Slice image 0x12c0 [0x0F, 0x92, 0xC2]
  exact sectionAt (by decide +kernel)

noncomputable def op12c3 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x12c3 [0x48, 0x3B, 0x05, 0x56, 0xEE, 0x05, 0x00]
    (cmp_r64_m64_effect_step_data 0x1000012c3 0x48 (by decide) 0 (.rip 0x5ee56) (by decide) (by decide) (by decide))
    (cmp_r64_m64_effect_exact_data 0x1000012c3 0x48 (by decide) 0 (.rip 0x5ee56) (by decide) (by decide) (by decide))

theorem pinned12c3 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op12c3 wide).off (op12c3 wide).raw := by
  change Slice image 0x12c3 [0x48, 0x3B, 0x05, 0x56, 0xEE, 0x05, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op12ca (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x12ca [0x0F, 0x92, 0xC0]
    (StepEffect.atFlags fun c => (setcc_r8_effect_step 0x1000012ca 2 0xc0 (by decide) (by decide) c))
    (StepExact.atFlags fun c => (setcc_r8_effect_exact 0x1000012ca 2 0xc0 (by decide) (by decide) c))

theorem pinned12ca (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op12ca wide).off (op12ca wide).raw := by
  change Slice image 0x12ca [0x0F, 0x92, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op12cd (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x12cd [0x20, 0xD0]
    (and_r8_r8_effect_step 0x1000012cd 0xd0 (by decide) (by decide) (by decide))
    (and_r8_r8_effect_exact 0x1000012cd 0xd0 (by decide) (by decide) (by decide))

theorem pinned12cd (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op12cd wide).off (op12cd wide).raw := by
  change Slice image 0x12cd [0x20, 0xD0]
  exact sectionAt (by decide +kernel)

noncomputable def op12cf (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x12cf [0x20, 0xC8]
    (and_r8_r8_effect_step 0x1000012cf 0xc8 (by decide) (by decide) (by decide))
    (and_r8_r8_effect_exact 0x1000012cf 0xc8 (by decide) (by decide) (by decide))

theorem pinned12cf (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op12cf wide).off (op12cf wide).raw := by
  change Slice image 0x12cf [0x20, 0xC8]
  exact sectionAt (by decide +kernel)

noncomputable def op12d1 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x12d1 [0x0F, 0xB6, 0xC0]
    (movzx_r32_r8_effect_step 0x1000012d1 0xc0 (by decide) (by decide))
    (movzx_r32_r8_effect_exact 0x1000012d1 0xc0 (by decide) (by decide))

theorem pinned12d1 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op12d1 wide).off (op12d1 wide).raw := by
  change Slice image 0x12d1 [0x0F, 0xB6, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op12d4 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x12d4 [0x5D]
    (pop_r64_effect_step_data 0x1000012d4 0x5d (by decide) (by decide))
    (pop_r64_effect_exact_data 0x1000012d4 0x5d (by decide))

theorem pinned12d4 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op12d4 wide).off (op12d4 wide).raw := by
  change Slice image 0x12d4 [0x5D]
  exact sectionAt (by decide +kernel)

noncomputable def op12d5 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x12d5 [0xC3]
    (ret_effect_step_data 0x1000012d5)
    (ret_effect_exact_data 0x1000012d5)

theorem pinned12d5 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op12d5 wide).off (op12d5 wide).raw := by
  change Slice image 0x12d5 [0xC3]
  exact sectionAt (by decide +kernel)

noncomputable def op12d6 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x12d6 [0x55]
    (push_r64_effect_step_data 0x1000012d6 0x55 (by decide))
    (push_r64_effect_exact_data 0x1000012d6 0x55 (by decide))

theorem pinned12d6 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op12d6 wide).off (op12d6 wide).raw := by
  change Slice image 0x12d6 [0x55]
  exact sectionAt (by decide +kernel)

noncomputable def op12d7 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x12d7 [0x48, 0x89, 0xE5]
    (mov_r64_r64_effect_step 0x1000012d7 0x48 0xe5 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000012d7 0x48 0xe5 (by decide) (by decide))

theorem pinned12d7 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op12d7 wide).off (op12d7 wide).raw := by
  change Slice image 0x12d7 [0x48, 0x89, 0xE5]
  exact sectionAt (by decide +kernel)

noncomputable def op12da [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x12da [0xE8, 0x85, 0xEE, 0xFF, 0xFF]
    (call_rel32_effect_step_data 0x1000012da 0xffffee85 (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x1000012da 0xffffee85 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned12da [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op12da wide).off (op12da wide).raw := by
  change Slice image 0x12da [0xE8, 0x85, 0xEE, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op12df (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x12df [0x48, 0x89, 0xC1]
    (mov_r64_r64_effect_step 0x1000012df 0x48 0xc1 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000012df 0x48 0xc1 (by decide) (by decide))

theorem pinned12df (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op12df wide).off (op12df wide).raw := by
  change Slice image 0x12df [0x48, 0x89, 0xC1]
  exact sectionAt (by decide +kernel)

noncomputable def op12e2 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x12e2 [0x31, 0xC0]
    (xor_r32_r32_effect_step 0x1000012e2 0xc0 (by decide))
    (xor_r32_r32_effect_exact 0x1000012e2 0xc0 (by decide))

theorem pinned12e2 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op12e2 wide).off (op12e2 wide).raw := by
  change Slice image 0x12e2 [0x31, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op12e4 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x12e4 [0x80, 0x3D, 0x3D, 0xEE, 0x05, 0x00, 0x01]
    (cmp_m8_imm8_effect_step_data 0x1000012e4 (.rip 0x5ee3d) (by decide) (by decide) (by decide) 0x1)
    (cmp_m8_imm8_effect_exact_data 0x1000012e4 (.rip 0x5ee3d) (by decide) (by decide) (by decide) 0x1)

theorem pinned12e4 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op12e4 wide).off (op12e4 wide).raw := by
  change Slice image 0x12e4 [0x80, 0x3D, 0x3D, 0xEE, 0x05, 0x00, 0x01]
  exact sectionAt (by decide +kernel)

noncomputable def op12eb [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x12eb [0x75, 0x36]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000012eb)
      (jcc_rel8_effect_step 0x1000012eb 5 0x36) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000012eb)
      (jcc_rel8_effect_exact 0x1000012eb 5 0x36) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned12eb [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op12eb wide).off (op12eb wide).raw := by
  change Slice image 0x12eb [0x75, 0x36]
  exact sectionAt (by decide +kernel)

noncomputable def op12ed (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x12ed [0x48, 0x85, 0xC9]
    (test_r64_r64_effect_step 0x1000012ed 0x48 0xc9 (by decide) (by decide))
    (test_r64_r64_effect_exact 0x1000012ed 0x48 0xc9 (by decide) (by decide))

theorem pinned12ed (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op12ed wide).off (op12ed wide).raw := by
  change Slice image 0x12ed [0x48, 0x85, 0xC9]
  exact sectionAt (by decide +kernel)

noncomputable def op12f0 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x12f0 [0x74, 0x31]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000012f0)
      (jcc_rel8_effect_step 0x1000012f0 4 0x31) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000012f0)
      (jcc_rel8_effect_exact 0x1000012f0 4 0x31) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned12f0 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op12f0 wide).off (op12f0 wide).raw := by
  change Slice image 0x12f0 [0x74, 0x31]
  exact sectionAt (by decide +kernel)

noncomputable def op12f2 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x12f2 [0x48, 0xBA, 0xFF, 0x4F, 0x71, 0x0F, 0xE4, 0xFF, 0xFF, 0xFF]
    (mov_r64_imm64_effect_step 0x1000012f2 0x48 0xba (by decide) (by decide) 0xffffffe40f714fff)
    (mov_r64_imm64_effect_exact 0x1000012f2 0x48 0xba (by decide) (by decide) 0xffffffe40f714fff)

theorem pinned12f2 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op12f2 wide).off (op12f2 wide).raw := by
  change Slice image 0x12f2 [0x48, 0xBA, 0xFF, 0x4F, 0x71, 0x0F, 0xE4, 0xFF, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op12fc (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x12fc [0x48, 0x39, 0xD1]
    (cmp_r64_r64_effect_step 0x1000012fc 0x48 0xd1 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x1000012fc 0x48 0xd1 (by decide) (by decide))

theorem pinned12fc (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op12fc wide).off (op12fc wide).raw := by
  change Slice image 0x12fc [0x48, 0x39, 0xD1]
  exact sectionAt (by decide +kernel)

noncomputable def op12ff [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x12ff [0x77, 0x22]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000012ff)
      (jcc_rel8_effect_step 0x1000012ff 7 0x22) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000012ff)
      (jcc_rel8_effect_exact 0x1000012ff 7 0x22) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned12ff [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op12ff wide).off (op12ff wide).raw := by
  change Slice image 0x12ff [0x77, 0x22]
  exact sectionAt (by decide +kernel)

noncomputable def op1301 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1301 [0x48, 0x3B, 0x0D, 0x18, 0xEE, 0x05, 0x00]
    (cmp_r64_m64_effect_step_data 0x100001301 0x48 (by decide) 1 (.rip 0x5ee18) (by decide) (by decide) (by decide))
    (cmp_r64_m64_effect_exact_data 0x100001301 0x48 (by decide) 1 (.rip 0x5ee18) (by decide) (by decide) (by decide))

theorem pinned1301 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1301 wide).off (op1301 wide).raw := by
  change Slice image 0x1301 [0x48, 0x3B, 0x0D, 0x18, 0xEE, 0x05, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1308 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1308 [0x73, 0x19]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001308)
      (jcc_rel8_effect_step 0x100001308 3 0x19) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001308)
      (jcc_rel8_effect_exact 0x100001308 3 0x19) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned1308 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1308 wide).off (op1308 wide).raw := by
  change Slice image 0x1308 [0x73, 0x19]
  exact sectionAt (by decide +kernel)

noncomputable def op130a (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x130a [0x48, 0xB8, 0x00, 0xB0, 0x8E, 0xF0, 0x1B, 0x00, 0x00, 0x00]
    (mov_r64_imm64_effect_step 0x10000130a 0x48 0xb8 (by decide) (by decide) 0x1bf08eb000)
    (mov_r64_imm64_effect_exact 0x10000130a 0x48 0xb8 (by decide) (by decide) 0x1bf08eb000)

theorem pinned130a (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op130a wide).off (op130a wide).raw := by
  change Slice image 0x130a [0x48, 0xB8, 0x00, 0xB0, 0x8E, 0xF0, 0x1B, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1314 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1314 [0x48, 0x01, 0xC1]
    (add_r64_r64_effect_step 0x100001314 0x48 0xc1 (by decide) (by decide))
    (add_r64_r64_effect_exact 0x100001314 0x48 0xc1 (by decide) (by decide))

theorem pinned1314 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1314 wide).off (op1314 wide).raw := by
  change Slice image 0x1314 [0x48, 0x01, 0xC1]
  exact sectionAt (by decide +kernel)

noncomputable def op1317 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1317 [0x48, 0x89, 0x0D, 0xFA, 0xED, 0x05, 0x00]
    (mov_m64_r64_effect_step_data 0x100001317 0x48 (by decide) 1 (.rip 0x5edfa) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x100001317 0x48 (by decide) 1 (.rip 0x5edfa) (by decide) (by decide) (by decide))

theorem pinned1317 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1317 wide).off (op1317 wide).raw := by
  change Slice image 0x1317 [0x48, 0x89, 0x0D, 0xFA, 0xED, 0x05, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op131e (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x131e [0xB8, 0x01, 0x00, 0x00, 0x00]
    (mov_r32_imm32_effect_step 0x10000131e 0xb8 (by decide) 0x1)
    (mov_r32_imm32_effect_exact 0x10000131e 0xb8 (by decide) 0x1)

theorem pinned131e (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op131e wide).off (op131e wide).raw := by
  change Slice image 0x131e [0xB8, 0x01, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1323 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1323 [0x5D]
    (pop_r64_effect_step_data 0x100001323 0x5d (by decide) (by decide))
    (pop_r64_effect_exact_data 0x100001323 0x5d (by decide))

theorem pinned1323 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1323 wide).off (op1323 wide).raw := by
  change Slice image 0x1323 [0x5D]
  exact sectionAt (by decide +kernel)

noncomputable def op1324 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1324 [0xC3]
    (ret_effect_step_data 0x100001324)
    (ret_effect_exact_data 0x100001324)

theorem pinned1324 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1324 wide).off (op1324 wide).raw := by
  change Slice image 0x1324 [0xC3]
  exact sectionAt (by decide +kernel)

noncomputable def op1325 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1325 [0x55]
    (push_r64_effect_step_data 0x100001325 0x55 (by decide))
    (push_r64_effect_exact_data 0x100001325 0x55 (by decide))

theorem pinned1325 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1325 wide).off (op1325 wide).raw := by
  change Slice image 0x1325 [0x55]
  exact sectionAt (by decide +kernel)

noncomputable def op1326 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1326 [0x48, 0x89, 0xE5]
    (mov_r64_r64_effect_step 0x100001326 0x48 0xe5 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001326 0x48 0xe5 (by decide) (by decide))

theorem pinned1326 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1326 wide).off (op1326 wide).raw := by
  change Slice image 0x1326 [0x48, 0x89, 0xE5]
  exact sectionAt (by decide +kernel)

noncomputable def op1329 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1329 [0x41, 0x57]
    (push_r64_rex_effect_step_data 0x100001329 0x41 0x57 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x100001329 0x41 0x57 (by decide) (by decide))

theorem pinned1329 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1329 wide).off (op1329 wide).raw := by
  change Slice image 0x1329 [0x41, 0x57]
  exact sectionAt (by decide +kernel)

noncomputable def op132b [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x132b [0x41, 0x56]
    (push_r64_rex_effect_step_data 0x10000132b 0x41 0x56 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x10000132b 0x41 0x56 (by decide) (by decide))

theorem pinned132b [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op132b wide).off (op132b wide).raw := by
  change Slice image 0x132b [0x41, 0x56]
  exact sectionAt (by decide +kernel)

noncomputable def op132d [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x132d [0x41, 0x55]
    (push_r64_rex_effect_step_data 0x10000132d 0x41 0x55 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x10000132d 0x41 0x55 (by decide) (by decide))

theorem pinned132d [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op132d wide).off (op132d wide).raw := by
  change Slice image 0x132d [0x41, 0x55]
  exact sectionAt (by decide +kernel)

noncomputable def op132f [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x132f [0x41, 0x54]
    (push_r64_rex_effect_step_data 0x10000132f 0x41 0x54 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x10000132f 0x41 0x54 (by decide) (by decide))

theorem pinned132f [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op132f wide).off (op132f wide).raw := by
  change Slice image 0x132f [0x41, 0x54]
  exact sectionAt (by decide +kernel)

noncomputable def op1331 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1331 [0x53]
    (push_r64_effect_step_data 0x100001331 0x53 (by decide))
    (push_r64_effect_exact_data 0x100001331 0x53 (by decide))

theorem pinned1331 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1331 wide).off (op1331 wide).raw := by
  change Slice image 0x1331 [0x53]
  exact sectionAt (by decide +kernel)

noncomputable def op1332 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1332 [0x48, 0x83, 0xEC, 0x18]
    (sub_r64_imm8_effect_step 0x100001332 0x48 0xec 0x18 (by decide) (by decide) (by decide))
    (sub_r64_imm8_effect_exact 0x100001332 0x48 0xec 0x18 (by decide) (by decide) (by decide))

theorem pinned1332 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1332 wide).off (op1332 wide).raw := by
  change Slice image 0x1332 [0x48, 0x83, 0xEC, 0x18]
  exact sectionAt (by decide +kernel)

noncomputable def op1336 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1336 [0x49, 0x89, 0xFE]
    (mov_r64_r64_effect_step 0x100001336 0x49 0xfe (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001336 0x49 0xfe (by decide) (by decide))

theorem pinned1336 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1336 wide).off (op1336 wide).raw := by
  change Slice image 0x1336 [0x49, 0x89, 0xFE]
  exact sectionAt (by decide +kernel)

noncomputable def op1339 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1339 [0xE8, 0x26, 0xEE, 0xFF, 0xFF]
    (call_rel32_effect_step_data 0x100001339 0xffffee26 (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x100001339 0xffffee26 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned1339 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1339 wide).off (op1339 wide).raw := by
  change Slice image 0x1339 [0xE8, 0x26, 0xEE, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op133e (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x133e [0x31, 0xDB]
    (xor_r32_r32_effect_step 0x10000133e 0xdb (by decide))
    (xor_r32_r32_effect_exact 0x10000133e 0xdb (by decide))

theorem pinned133e (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op133e wide).off (op133e wide).raw := by
  change Slice image 0x133e [0x31, 0xDB]
  exact sectionAt (by decide +kernel)

noncomputable def op1340 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1340 [0x80, 0x3D, 0xE5, 0xED, 0x05, 0x00, 0x00]
    (cmp_m8_imm8_effect_step_data 0x100001340 (.rip 0x5ede5) (by decide) (by decide) (by decide) 0x0)
    (cmp_m8_imm8_effect_exact_data 0x100001340 (.rip 0x5ede5) (by decide) (by decide) (by decide) 0x0)

theorem pinned1340 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1340 wide).off (op1340 wide).raw := by
  change Slice image 0x1340 [0x80, 0x3D, 0xE5, 0xED, 0x05, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1347 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1347 [0x0F, 0x85, 0xB7, 0x02, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001347)
      (jcc_rel32_effect_step 0x100001347 5 0x2b7) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001347)
      (jcc_rel32_effect_exact 0x100001347 5 0x2b7) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned1347 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1347 wide).off (op1347 wide).raw := by
  change Slice image 0x1347 [0x0F, 0x85, 0xB7, 0x02, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op134d (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x134d [0x49, 0x89, 0xC7]
    (mov_r64_r64_effect_step 0x10000134d 0x49 0xc7 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x10000134d 0x49 0xc7 (by decide) (by decide))

theorem pinned134d (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op134d wide).off (op134d wide).raw := by
  change Slice image 0x134d [0x49, 0x89, 0xC7]
  exact sectionAt (by decide +kernel)

noncomputable def op1350 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1350 [0x48, 0x85, 0xC0]
    (test_r64_r64_effect_step 0x100001350 0x48 0xc0 (by decide) (by decide))
    (test_r64_r64_effect_exact 0x100001350 0x48 0xc0 (by decide) (by decide))

theorem pinned1350 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1350 wide).off (op1350 wide).raw := by
  change Slice image 0x1350 [0x48, 0x85, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op1353 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1353 [0x0F, 0x84, 0xAB, 0x02, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001353)
      (jcc_rel32_effect_step 0x100001353 4 0x2ab) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001353)
      (jcc_rel32_effect_exact 0x100001353 4 0x2ab) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned1353 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1353 wide).off (op1353 wide).raw := by
  change Slice image 0x1353 [0x0F, 0x84, 0xAB, 0x02, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1359 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1359 [0x31, 0xDB]
    (xor_r32_r32_effect_step 0x100001359 0xdb (by decide))
    (xor_r32_r32_effect_exact 0x100001359 0xdb (by decide))

theorem pinned1359 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1359 wide).off (op1359 wide).raw := by
  change Slice image 0x1359 [0x31, 0xDB]
  exact sectionAt (by decide +kernel)

noncomputable def op135b (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x135b [0x31, 0xFF]
    (xor_r32_r32_effect_step 0x10000135b 0xff (by decide))
    (xor_r32_r32_effect_exact 0x10000135b 0xff (by decide))

theorem pinned135b (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op135b wide).off (op135b wide).raw := by
  change Slice image 0x135b [0x31, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op135d [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x135d [0xE8, 0x2C, 0xFC, 0xFF, 0xFF]
    (call_rel32_effect_step_data 0x10000135d 0xfffffc2c (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x10000135d 0xfffffc2c (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned135d [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op135d wide).off (op135d wide).raw := by
  change Slice image 0x135d [0xE8, 0x2C, 0xFC, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op1362 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1362 [0x48, 0x85, 0xC0]
    (test_r64_r64_effect_step 0x100001362 0x48 0xc0 (by decide) (by decide))
    (test_r64_r64_effect_exact 0x100001362 0x48 0xc0 (by decide) (by decide))

theorem pinned1362 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1362 wide).off (op1362 wide).raw := by
  change Slice image 0x1362 [0x48, 0x85, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op1365 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1365 [0x0F, 0x88, 0x99, 0x02, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001365)
      (jcc_rel32_effect_step 0x100001365 8 0x299) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001365)
      (jcc_rel32_effect_exact 0x100001365 8 0x299) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned1365 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1365 wide).off (op1365 wide).raw := by
  change Slice image 0x1365 [0x0F, 0x88, 0x99, 0x02, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op136b (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x136b [0x48, 0xB8, 0xC0, 0x11, 0xCD, 0x03, 0xF9, 0xFF, 0xFF, 0xFF]
    (mov_r64_imm64_effect_step 0x10000136b 0x48 0xb8 (by decide) (by decide) 0xfffffff903cd11c0)
    (mov_r64_imm64_effect_exact 0x10000136b 0x48 0xb8 (by decide) (by decide) 0xfffffff903cd11c0)

theorem pinned136b (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op136b wide).off (op136b wide).raw := by
  change Slice image 0x136b [0x48, 0xB8, 0xC0, 0x11, 0xCD, 0x03, 0xF9, 0xFF, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op1375 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1375 [0x49, 0x39, 0xC7]
    (cmp_r64_r64_effect_step 0x100001375 0x49 0xc7 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x100001375 0x49 0xc7 (by decide) (by decide))

theorem pinned1375 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1375 wide).off (op1375 wide).raw := by
  change Slice image 0x1375 [0x49, 0x39, 0xC7]
  exact sectionAt (by decide +kernel)

noncomputable def op1378 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1378 [0x0F, 0x87, 0x86, 0x02, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001378)
      (jcc_rel32_effect_step 0x100001378 7 0x286) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001378)
      (jcc_rel32_effect_exact 0x100001378 7 0x286) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned1378 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1378 wide).off (op1378 wide).raw := by
  change Slice image 0x1378 [0x0F, 0x87, 0x86, 0x02, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op137e [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x137e [0x48, 0x8B, 0x05, 0x9B, 0xED, 0x05, 0x00]
    (mov_r64_m64_effect_step_data 0x10000137e 0x48 (by decide) 0 (.rip 0x5ed9b) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x10000137e 0x48 (by decide) 0 (.rip 0x5ed9b) (by decide) (by decide) (by decide))

theorem pinned137e [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op137e wide).off (op137e wide).raw := by
  change Slice image 0x137e [0x48, 0x8B, 0x05, 0x9B, 0xED, 0x05, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1385 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1385 [0x48, 0x85, 0xC0]
    (test_r64_r64_effect_step 0x100001385 0x48 0xc0 (by decide) (by decide))
    (test_r64_r64_effect_exact 0x100001385 0x48 0xc0 (by decide) (by decide))

theorem pinned1385 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1385 wide).off (op1385 wide).raw := by
  change Slice image 0x1385 [0x48, 0x85, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op1388 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1388 [0x74, 0x0A]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001388)
      (jcc_rel8_effect_step 0x100001388 4 0xa) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001388)
      (jcc_rel8_effect_exact 0x100001388 4 0xa) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned1388 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1388 wide).off (op1388 wide).raw := by
  change Slice image 0x1388 [0x74, 0x0A]
  exact sectionAt (by decide +kernel)

noncomputable def op138a (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x138a [0x49, 0x39, 0xC7]
    (cmp_r64_r64_effect_step 0x10000138a 0x49 0xc7 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x10000138a 0x49 0xc7 (by decide) (by decide))

theorem pinned138a (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op138a wide).off (op138a wide).raw := by
  change Slice image 0x138a [0x49, 0x39, 0xC7]
  exact sectionAt (by decide +kernel)

noncomputable def op138d [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x138d [0x72, 0x19]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000138d)
      (jcc_rel8_effect_step 0x10000138d 2 0x19) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000138d)
      (jcc_rel8_effect_exact 0x10000138d 2 0x19) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned138d [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op138d wide).off (op138d wide).raw := by
  change Slice image 0x138d [0x72, 0x19]
  exact sectionAt (by decide +kernel)

noncomputable def op138f [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x138f [0xE9, 0x70, 0x02, 0x00, 0x00]
    (jmp_rel32_effect_step_data 0x10000138f 0x270 (Nat.lt_of_lt_of_le (by decide) wide))
    (jmp_rel32_effect_exact_data 0x10000138f 0x270 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned138f [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op138f wide).off (op138f wide).raw := by
  change Slice image 0x138f [0xE9, 0x70, 0x02, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1394 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1394 [0x48, 0xB8, 0x3F, 0x42, 0x0F, 0x00, 0x00, 0x00, 0x00, 0x00]
    (mov_r64_imm64_effect_step 0x100001394 0x48 0xb8 (by decide) (by decide) 0xf423f)
    (mov_r64_imm64_effect_exact 0x100001394 0x48 0xb8 (by decide) (by decide) 0xf423f)

theorem pinned1394 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1394 wide).off (op1394 wide).raw := by
  change Slice image 0x1394 [0x48, 0xB8, 0x3F, 0x42, 0x0F, 0x00, 0x00, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op139e (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x139e [0x48, 0xF7, 0xD0]
    (not_r64_effect_step 0x10000139e 0x48 0xd0 (by decide) (by decide) (by decide))
    (not_r64_effect_exact 0x10000139e 0x48 0xd0 (by decide) (by decide) (by decide))

theorem pinned139e (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op139e wide).off (op139e wide).raw := by
  change Slice image 0x139e [0x48, 0xF7, 0xD0]
  exact sectionAt (by decide +kernel)

noncomputable def op13a1 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x13a1 [0x48, 0x89, 0x05, 0x78, 0xED, 0x05, 0x00]
    (mov_m64_r64_effect_step_data 0x1000013a1 0x48 (by decide) 0 (.rip 0x5ed78) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x1000013a1 0x48 (by decide) 0 (.rip 0x5ed78) (by decide) (by decide) (by decide))

theorem pinned13a1 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op13a1 wide).off (op13a1 wide).raw := by
  change Slice image 0x13a1 [0x48, 0x89, 0x05, 0x78, 0xED, 0x05, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op13a8 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x13a8 [0xC6, 0x05, 0x7D, 0xED, 0x05, 0x00, 0x01]
    (mov_m8_imm8_effect_step_data 0x1000013a8 (.rip 0x5ed7d) (by decide) (by decide) (by decide) 0x1)
    (mov_m8_imm8_effect_exact_data 0x1000013a8 (.rip 0x5ed7d) (by decide) (by decide) (by decide) 0x1)

theorem pinned13a8 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op13a8 wide).off (op13a8 wide).raw := by
  change Slice image 0x13a8 [0xC6, 0x05, 0x7D, 0xED, 0x05, 0x00, 0x01]
  exact sectionAt (by decide +kernel)

noncomputable def op13af (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x13af [0x48, 0xB8, 0x00, 0xAC, 0x23, 0xFC, 0x06, 0x00, 0x00, 0x00]
    (mov_r64_imm64_effect_step 0x1000013af 0x48 0xb8 (by decide) (by decide) 0x6fc23ac00)
    (mov_r64_imm64_effect_exact 0x1000013af 0x48 0xb8 (by decide) (by decide) 0x6fc23ac00)

theorem pinned13af (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op13af wide).off (op13af wide).raw := by
  change Slice image 0x13af [0x48, 0xB8, 0x00, 0xAC, 0x23, 0xFC, 0x06, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op13b9 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x13b9 [0x49, 0x01, 0xC7]
    (add_r64_r64_effect_step 0x1000013b9 0x49 0xc7 (by decide) (by decide))
    (add_r64_r64_effect_exact 0x1000013b9 0x49 0xc7 (by decide) (by decide))

theorem pinned13b9 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op13b9 wide).off (op13b9 wide).raw := by
  change Slice image 0x13b9 [0x49, 0x01, 0xC7]
  exact sectionAt (by decide +kernel)

noncomputable def op13bc [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x13bc [0x4C, 0x89, 0x3D, 0x55, 0xED, 0x05, 0x00]
    (mov_m64_r64_effect_step_data 0x1000013bc 0x4c (by decide) 7 (.rip 0x5ed55) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x1000013bc 0x4c (by decide) 7 (.rip 0x5ed55) (by decide) (by decide) (by decide))

theorem pinned13bc [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op13bc wide).off (op13bc wide).raw := by
  change Slice image 0x13bc [0x4C, 0x89, 0x3D, 0x55, 0xED, 0x05, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op13c3 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x13c3 [0x48, 0x8D, 0x3D, 0x66, 0xED, 0x05, 0x00]
    (lea_r64_effect_step 0x1000013c3 0x48 (by decide) 7 (.rip 0x5ed66) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000013c3 0x48 (by decide) 7 (.rip 0x5ed66) (by decide) (by decide) (by decide))

theorem pinned13c3 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op13c3 wide).off (op13c3 wide).raw := by
  change Slice image 0x13c3 [0x48, 0x8D, 0x3D, 0x66, 0xED, 0x05, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op13ca (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x13ca [0xBE, 0x00, 0x00, 0x10, 0x00]
    (mov_r32_imm32_effect_step 0x1000013ca 0xbe (by decide) 0x100000)
    (mov_r32_imm32_effect_exact 0x1000013ca 0xbe (by decide) 0x100000)

theorem pinned13ca (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op13ca wide).off (op13ca wide).raw := by
  change Slice image 0x13ca [0xBE, 0x00, 0x00, 0x10, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op13cf [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x13cf [0xE8, 0xA7, 0xFB, 0x00, 0x00]
    (call_rel32_effect_step_data 0x1000013cf 0xfba7 (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x1000013cf 0xfba7 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned13cf [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op13cf wide).off (op13cf wide).raw := by
  change Slice image 0x13cf [0xE8, 0xA7, 0xFB, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op13d4 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x13d4 [0x48, 0x8D, 0x3D, 0x55, 0xED, 0x15, 0x00]
    (lea_r64_effect_step 0x1000013d4 0x48 (by decide) 7 (.rip 0x15ed55) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000013d4 0x48 (by decide) 7 (.rip 0x15ed55) (by decide) (by decide) (by decide))

theorem pinned13d4 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op13d4 wide).off (op13d4 wide).raw := by
  change Slice image 0x13d4 [0x48, 0x8D, 0x3D, 0x55, 0xED, 0x15, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op13db [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x13db [0xE8, 0xCA, 0xD7, 0x01, 0x00]
    (call_rel32_effect_step_data 0x1000013db 0x1d7ca (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x1000013db 0x1d7ca (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned13db [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op13db wide).off (op13db wide).raw := by
  change Slice image 0x13db [0xE8, 0xCA, 0xD7, 0x01, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op13e0 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x13e0 [0x48, 0x8D, 0x3D, 0xD9, 0xEE, 0x15, 0x00]
    (lea_r64_effect_step 0x1000013e0 0x48 (by decide) 7 (.rip 0x15eed9) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000013e0 0x48 (by decide) 7 (.rip 0x15eed9) (by decide) (by decide) (by decide))

theorem pinned13e0 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op13e0 wide).off (op13e0 wide).raw := by
  change Slice image 0x13e0 [0x48, 0x8D, 0x3D, 0xD9, 0xEE, 0x15, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op13e7 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x13e7 [0xE8, 0x83, 0xDE, 0x01, 0x00]
    (call_rel32_effect_step_data 0x1000013e7 0x1de83 (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x1000013e7 0x1de83 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned13e7 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op13e7 wide).off (op13e7 wide).raw := by
  change Slice image 0x13e7 [0xE8, 0x83, 0xDE, 0x01, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op13ec (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x13ec [0x48, 0x8D, 0x3D, 0x9D, 0xEF, 0x15, 0x00]
    (lea_r64_effect_step 0x1000013ec 0x48 (by decide) 7 (.rip 0x15ef9d) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000013ec 0x48 (by decide) 7 (.rip 0x15ef9d) (by decide) (by decide) (by decide))

theorem pinned13ec (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op13ec wide).off (op13ec wide).raw := by
  change Slice image 0x13ec [0x48, 0x8D, 0x3D, 0x9D, 0xEF, 0x15, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op13f3 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x13f3 [0xE8, 0xFD, 0x4C, 0x02, 0x00]
    (call_rel32_effect_step_data 0x1000013f3 0x24cfd (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x1000013f3 0x24cfd (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned13f3 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op13f3 wide).off (op13f3 wide).raw := by
  change Slice image 0x13f3 [0xE8, 0xFD, 0x4C, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op13f8 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x13f8 [0xE8, 0xA8, 0x43, 0x01, 0x00]
    (call_rel32_effect_step_data 0x1000013f8 0x143a8 (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x1000013f8 0x143a8 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned13f8 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op13f8 wide).off (op13f8 wide).raw := by
  change Slice image 0x13f8 [0xE8, 0xA8, 0x43, 0x01, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op13fd (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x13fd [0x85, 0xC0]
    (test_r32_r32_effect_step 0x1000013fd 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x1000013fd 0xc0 (by decide))

theorem pinned13fd (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op13fd wide).off (op13fd wide).raw := by
  change Slice image 0x13fd [0x85, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op13ff [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x13ff [0x0F, 0x85, 0xFF, 0x01, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000013ff)
      (jcc_rel32_effect_step 0x1000013ff 5 0x1ff) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000013ff)
      (jcc_rel32_effect_exact 0x1000013ff 5 0x1ff) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned13ff [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op13ff wide).off (op13ff wide).raw := by
  change Slice image 0x13ff [0x0F, 0x85, 0xFF, 0x01, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1405 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1405 [0x48, 0x8D, 0x3D, 0xB4, 0xEE, 0x15, 0x00]
    (lea_r64_effect_step 0x100001405 0x48 (by decide) 7 (.rip 0x15eeb4) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001405 0x48 (by decide) 7 (.rip 0x15eeb4) (by decide) (by decide) (by decide))

theorem pinned1405 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1405 wide).off (op1405 wide).raw := by
  change Slice image 0x1405 [0x48, 0x8D, 0x3D, 0xB4, 0xEE, 0x15, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op140c (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x140c [0x31, 0xDB]
    (xor_r32_r32_effect_step 0x10000140c 0xdb (by decide))
    (xor_r32_r32_effect_exact 0x10000140c 0xdb (by decide))

theorem pinned140c (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op140c wide).off (op140c wide).raw := by
  change Slice image 0x140c [0x31, 0xDB]
  exact sectionAt (by decide +kernel)

noncomputable def op140e (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x140e [0x31, 0xF6]
    (xor_r32_r32_effect_step 0x10000140e 0xf6 (by decide))
    (xor_r32_r32_effect_exact 0x10000140e 0xf6 (by decide))

theorem pinned140e (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op140e wide).off (op140e wide).raw := by
  change Slice image 0x140e [0x31, 0xF6]
  exact sectionAt (by decide +kernel)

noncomputable def op1410 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1410 [0x31, 0xD2]
    (xor_r32_r32_effect_step 0x100001410 0xd2 (by decide))
    (xor_r32_r32_effect_exact 0x100001410 0xd2 (by decide))

theorem pinned1410 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1410 wide).off (op1410 wide).raw := by
  change Slice image 0x1410 [0x31, 0xD2]
  exact sectionAt (by decide +kernel)

noncomputable def op1412 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1412 [0x31, 0xC9]
    (xor_r32_r32_effect_step 0x100001412 0xc9 (by decide))
    (xor_r32_r32_effect_exact 0x100001412 0xc9 (by decide))

theorem pinned1412 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1412 wide).off (op1412 wide).raw := by
  change Slice image 0x1412 [0x31, 0xC9]
  exact sectionAt (by decide +kernel)

noncomputable def op1414 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1414 [0xE8, 0x67, 0xDE, 0x01, 0x00]
    (call_rel32_effect_step_data 0x100001414 0x1de67 (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x100001414 0x1de67 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned1414 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1414 wide).off (op1414 wide).raw := by
  change Slice image 0x1414 [0xE8, 0x67, 0xDE, 0x01, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1419 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1419 [0x85, 0xC0]
    (test_r32_r32_effect_step 0x100001419 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x100001419 0xc0 (by decide))

theorem pinned1419 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1419 wide).off (op1419 wide).raw := by
  change Slice image 0x1419 [0x85, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op141b [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x141b [0x0F, 0x85, 0xE3, 0x01, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000141b)
      (jcc_rel32_effect_step 0x10000141b 5 0x1e3) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000141b)
      (jcc_rel32_effect_exact 0x10000141b 5 0x1e3) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned141b [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op141b wide).off (op141b wide).raw := by
  change Slice image 0x141b [0x0F, 0x85, 0xE3, 0x01, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1421 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1421 [0x41, 0xB4, 0x01]
    (mov_r8_imm8_rex_effect_step 0x100001421 0x41 (by decide) 0xb4 (by decide) 0x1)
    (mov_r8_imm8_rex_effect_exact 0x100001421 0x41 (by decide) 0xb4 (by decide) 0x1)

theorem pinned1421 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1421 wide).off (op1421 wide).raw := by
  change Slice image 0x1421 [0x41, 0xB4, 0x01]
  exact sectionAt (by decide +kernel)

noncomputable def op1424 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1424 [0x31, 0xC0]
    (xor_r32_r32_effect_step 0x100001424 0xc0 (by decide))
    (xor_r32_r32_effect_exact 0x100001424 0xc0 (by decide))

theorem pinned1424 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1424 wide).off (op1424 wide).raw := by
  change Slice image 0x1424 [0x31, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op1426 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1426 [0x4C, 0x8D, 0x2D, 0xE3, 0xCB, 0x02, 0x00]
    (lea_r64_effect_step 0x100001426 0x4c (by decide) 5 (.rip 0x2cbe3) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001426 0x4c (by decide) 5 (.rip 0x2cbe3) (by decide) (by decide) (by decide))

theorem pinned1426 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1426 wide).off (op1426 wide).raw := by
  change Slice image 0x1426 [0x4C, 0x8D, 0x2D, 0xE3, 0xCB, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op142d (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x142d [0x4C, 0x8D, 0x3D, 0x5C, 0xEF, 0x15, 0x00]
    (lea_r64_effect_step 0x10000142d 0x4c (by decide) 7 (.rip 0x15ef5c) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x10000142d 0x4c (by decide) 7 (.rip 0x15ef5c) (by decide) (by decide) (by decide))

theorem pinned142d (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op142d wide).off (op142d wide).raw := by
  change Slice image 0x142d [0x4C, 0x8D, 0x3D, 0x5C, 0xEF, 0x15, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1434 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1434 [0x48, 0xC1, 0xE0, 0x04]
    (shl_r64_imm8_effect_step 0x100001434 0x48 0xe0 0x4 (by decide) (by decide) (by decide))
    (shl_r64_imm8_effect_exact 0x100001434 0x48 0xe0 0x4 (by decide) (by decide) (by decide))

theorem pinned1434 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1434 wide).off (op1434 wide).raw := by
  change Slice image 0x1434 [0x48, 0xC1, 0xE0, 0x04]
  exact sectionAt (by decide +kernel)

noncomputable def op1438 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1438 [0x4A, 0x8B, 0x34, 0x28]
    (mov_r64_m64_effect_step_data 0x100001438 0x4a (by decide) 6 (.sib 0 (some 13) 0 .none) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x100001438 0x4a (by decide) 6 (.sib 0 (some 13) 0 .none) (by decide) (by decide) (by decide))

theorem pinned1438 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1438 wide).off (op1438 wide).raw := by
  change Slice image 0x1438 [0x4A, 0x8B, 0x34, 0x28]
  exact sectionAt (by decide +kernel)

noncomputable def op143c [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x143c [0x4A, 0x8B, 0x54, 0x28, 0x08]
    (mov_r64_m64_effect_step_data 0x10000143c 0x4a (by decide) 2 (.sib 0 (some 13) 0 (.d8 0x8)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x10000143c 0x4a (by decide) 2 (.sib 0 (some 13) 0 (.d8 0x8)) (by decide) (by decide) (by decide))

theorem pinned143c [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op143c wide).off (op143c wide).raw := by
  change Slice image 0x143c [0x4A, 0x8B, 0x54, 0x28, 0x08]
  exact sectionAt (by decide +kernel)

noncomputable def op1441 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1441 [0x4C, 0x89, 0xFF]
    (mov_r64_r64_effect_step 0x100001441 0x4c 0xff (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001441 0x4c 0xff (by decide) (by decide))

theorem pinned1441 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1441 wide).off (op1441 wide).raw := by
  change Slice image 0x1441 [0x4C, 0x89, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op1444 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1444 [0xE8, 0x02, 0x3C, 0x02, 0x00]
    (call_rel32_effect_step_data 0x100001444 0x23c02 (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x100001444 0x23c02 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned1444 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1444 wide).off (op1444 wide).raw := by
  change Slice image 0x1444 [0xE8, 0x02, 0x3C, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1449 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1449 [0x85, 0xC0]
    (test_r32_r32_effect_step 0x100001449 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x100001449 0xc0 (by decide))

theorem pinned1449 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1449 wide).off (op1449 wide).raw := by
  change Slice image 0x1449 [0x85, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op144b [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x144b [0x0F, 0x85, 0xB1, 0x01, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000144b)
      (jcc_rel32_effect_step 0x10000144b 5 0x1b1) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000144b)
      (jcc_rel32_effect_exact 0x10000144b 5 0x1b1) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned144b [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op144b wide).off (op144b wide).raw := by
  change Slice image 0x144b [0x0F, 0x85, 0xB1, 0x01, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1451 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1451 [0xB8, 0x01, 0x00, 0x00, 0x00]
    (mov_r32_imm32_effect_step 0x100001451 0xb8 (by decide) 0x1)
    (mov_r32_imm32_effect_exact 0x100001451 0xb8 (by decide) 0x1)

theorem pinned1451 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1451 wide).off (op1451 wide).raw := by
  change Slice image 0x1451 [0xB8, 0x01, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1456 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1456 [0x31, 0xDB]
    (xor_r32_r32_effect_step 0x100001456 0xdb (by decide))
    (xor_r32_r32_effect_exact 0x100001456 0xdb (by decide))

theorem pinned1456 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1456 wide).off (op1456 wide).raw := by
  change Slice image 0x1456 [0x31, 0xDB]
  exact sectionAt (by decide +kernel)

noncomputable def op1458 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1458 [0x41, 0xF6, 0xC4, 0x01]
    (test_r8_imm8_effect_step 0x100001458 0x41 0xc4 0x1 (by decide) (by decide) (by decide))
    (test_r8_imm8_effect_exact 0x100001458 0x41 0xc4 0x1 (by decide) (by decide) (by decide))

theorem pinned1458 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1458 wide).off (op1458 wide).raw := by
  change Slice image 0x1458 [0x41, 0xF6, 0xC4, 0x01]
  exact sectionAt (by decide +kernel)

noncomputable def op145c (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x145c [0x41, 0xBC, 0x00, 0x00, 0x00, 0x00]
    (mov_r32_imm32_rex_effect_step 0x10000145c 0x41 0xbc (by decide) (by decide) 0x0)
    (mov_r32_imm32_rex_effect_exact 0x10000145c 0x41 0xbc (by decide) (by decide) 0x0)

theorem pinned145c (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op145c wide).off (op145c wide).raw := by
  change Slice image 0x145c [0x41, 0xBC, 0x00, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1462 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1462 [0x75, 0xD0]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001462)
      (jcc_rel8_effect_step 0x100001462 5 0xd0) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001462)
      (jcc_rel8_effect_exact 0x100001462 5 0xd0) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned1462 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1462 wide).off (op1462 wide).raw := by
  change Slice image 0x1462 [0x75, 0xD0]
  exact sectionAt (by decide +kernel)

noncomputable def op1464 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1464 [0x4C, 0x8D, 0x3D, 0x55, 0xEE, 0x15, 0x00]
    (lea_r64_effect_step 0x100001464 0x4c (by decide) 7 (.rip 0x15ee55) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001464 0x4c (by decide) 7 (.rip 0x15ee55) (by decide) (by decide) (by decide))

theorem pinned1464 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1464 wide).off (op1464 wide).raw := by
  change Slice image 0x1464 [0x4C, 0x8D, 0x3D, 0x55, 0xEE, 0x15, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op146b (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x146b [0x48, 0xB8, 0x04, 0x03, 0x00, 0x00, 0x04, 0x03, 0x00, 0x00]
    (mov_r64_imm64_effect_step 0x10000146b 0x48 0xb8 (by decide) (by decide) 0x30400000304)
    (mov_r64_imm64_effect_exact 0x10000146b 0x48 0xb8 (by decide) (by decide) 0x30400000304)

theorem pinned146b (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op146b wide).off (op146b wide).raw := by
  change Slice image 0x146b [0x48, 0xB8, 0x04, 0x03, 0x00, 0x00, 0x04, 0x03, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1475 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1475 [0x48, 0x89, 0x05, 0x44, 0xEE, 0x15, 0x00]
    (mov_m64_r64_effect_step_data 0x100001475 0x48 (by decide) 0 (.rip 0x15ee44) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x100001475 0x48 (by decide) 0 (.rip 0x15ee44) (by decide) (by decide) (by decide))

theorem pinned1475 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1475 wide).off (op1475 wide).raw := by
  change Slice image 0x1475 [0x48, 0x89, 0x05, 0x44, 0xEE, 0x15, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op147c (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x147c [0x4C, 0x89, 0xFF]
    (mov_r64_r64_effect_step 0x10000147c 0x4c 0xff (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x10000147c 0x4c 0xff (by decide) (by decide))

theorem pinned147c (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op147c wide).off (op147c wide).raw := by
  change Slice image 0x147c [0x4C, 0x89, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op147f (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x147f [0xBE, 0x02, 0x00, 0x00, 0x00]
    (mov_r32_imm32_effect_step 0x10000147f 0xbe (by decide) 0x2)
    (mov_r32_imm32_effect_exact 0x10000147f 0xbe (by decide) 0x2)

theorem pinned147f (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op147f wide).off (op147f wide).raw := by
  change Slice image 0x147f [0xBE, 0x02, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1484 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1484 [0xE8, 0x80, 0xD9, 0x01, 0x00]
    (call_rel32_effect_step_data 0x100001484 0x1d980 (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x100001484 0x1d980 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned1484 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1484 wide).off (op1484 wide).raw := by
  change Slice image 0x1484 [0xE8, 0x80, 0xD9, 0x01, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1489 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1489 [0x48, 0x8D, 0x35, 0x00, 0xEF, 0x15, 0x00]
    (lea_r64_effect_step 0x100001489 0x48 (by decide) 6 (.rip 0x15ef00) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001489 0x48 (by decide) 6 (.rip 0x15ef00) (by decide) (by decide) (by decide))

theorem pinned1489 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1489 wide).off (op1489 wide).raw := by
  change Slice image 0x1489 [0x48, 0x8D, 0x35, 0x00, 0xEF, 0x15, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1490 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1490 [0x4C, 0x89, 0xFF]
    (mov_r64_r64_effect_step 0x100001490 0x4c 0xff (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001490 0x4c 0xff (by decide) (by decide))

theorem pinned1490 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1490 wide).off (op1490 wide).raw := by
  change Slice image 0x1490 [0x4C, 0x89, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op1493 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1493 [0x31, 0xD2]
    (xor_r32_r32_effect_step 0x100001493 0xd2 (by decide))
    (xor_r32_r32_effect_exact 0x100001493 0xd2 (by decide))

theorem pinned1493 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1493 wide).off (op1493 wide).raw := by
  change Slice image 0x1493 [0x31, 0xD2]
  exact sectionAt (by decide +kernel)

noncomputable def op1495 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1495 [0xE8, 0x9D, 0xD9, 0x01, 0x00]
    (call_rel32_effect_step_data 0x100001495 0x1d99d (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x100001495 0x1d99d (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned1495 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1495 wide).off (op1495 wide).raw := by
  change Slice image 0x1495 [0xE8, 0x9D, 0xD9, 0x01, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op149a (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x149a [0x48, 0x8D, 0x35, 0x74, 0x01, 0x00, 0x00]
    (lea_r64_effect_step 0x10000149a 0x48 (by decide) 6 (.rip 0x174) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x10000149a 0x48 (by decide) 6 (.rip 0x174) (by decide) (by decide) (by decide))

theorem pinned149a (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op149a wide).off (op149a wide).raw := by
  change Slice image 0x149a [0x48, 0x8D, 0x35, 0x74, 0x01, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op14a1 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x14a1 [0x4C, 0x89, 0xFF]
    (mov_r64_r64_effect_step 0x1000014a1 0x4c 0xff (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000014a1 0x4c 0xff (by decide) (by decide))

theorem pinned14a1 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op14a1 wide).off (op14a1 wide).raw := by
  change Slice image 0x14a1 [0x4C, 0x89, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op14a4 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x14a4 [0x31, 0xD2]
    (xor_r32_r32_effect_step 0x1000014a4 0xd2 (by decide))
    (xor_r32_r32_effect_exact 0x1000014a4 0xd2 (by decide))

theorem pinned14a4 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op14a4 wide).off (op14a4 wide).raw := by
  change Slice image 0x14a4 [0x31, 0xD2]
  exact sectionAt (by decide +kernel)

noncomputable def op14a6 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x14a6 [0xE8, 0x68, 0xD9, 0x01, 0x00]
    (call_rel32_effect_step_data 0x1000014a6 0x1d968 (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x1000014a6 0x1d968 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned14a6 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op14a6 wide).off (op14a6 wide).raw := by
  change Slice image 0x14a6 [0xE8, 0x68, 0xD9, 0x01, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op14ab (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x14ab [0x48, 0x8D, 0x35, 0x7E, 0xCB, 0x02, 0x00]
    (lea_r64_effect_step 0x1000014ab 0x48 (by decide) 6 (.rip 0x2cb7e) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000014ab 0x48 (by decide) 6 (.rip 0x2cb7e) (by decide) (by decide) (by decide))

theorem pinned14ab (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op14ab wide).off (op14ab wide).raw := by
  change Slice image 0x14ab [0x48, 0x8D, 0x35, 0x7E, 0xCB, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op14b2 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x14b2 [0x4C, 0x89, 0xFF]
    (mov_r64_r64_effect_step 0x1000014b2 0x4c 0xff (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000014b2 0x4c 0xff (by decide) (by decide))

theorem pinned14b2 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op14b2 wide).off (op14b2 wide).raw := by
  change Slice image 0x14b2 [0x4C, 0x89, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op14b5 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x14b5 [0xE8, 0x2A, 0xDB, 0x01, 0x00]
    (call_rel32_effect_step_data 0x1000014b5 0x1db2a (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x1000014b5 0x1db2a (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned14b5 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op14b5 wide).off (op14b5 wide).raw := by
  change Slice image 0x14b5 [0xE8, 0x2A, 0xDB, 0x01, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op14ba (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x14ba [0x85, 0xC0]
    (test_r32_r32_effect_step 0x1000014ba 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x1000014ba 0xc0 (by decide))

theorem pinned14ba (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op14ba wide).off (op14ba wide).raw := by
  change Slice image 0x14ba [0x85, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op14bc [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x14bc [0x0F, 0x85, 0x42, 0x01, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000014bc)
      (jcc_rel32_effect_step 0x1000014bc 5 0x142) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000014bc)
      (jcc_rel32_effect_exact 0x1000014bc 5 0x142) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned14bc [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op14bc wide).off (op14bc wide).raw := by
  change Slice image 0x14bc [0x0F, 0x85, 0x42, 0x01, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op14c2 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x14c2 [0x48, 0x8D, 0x3D, 0x67, 0xEC, 0x15, 0x00]
    (lea_r64_effect_step 0x1000014c2 0x48 (by decide) 7 (.rip 0x15ec67) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000014c2 0x48 (by decide) 7 (.rip 0x15ec67) (by decide) (by decide) (by decide))

theorem pinned14c2 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op14c2 wide).off (op14c2 wide).raw := by
  change Slice image 0x14c2 [0x48, 0x8D, 0x3D, 0x67, 0xEC, 0x15, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op14c9 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x14c9 [0x48, 0x8D, 0x35, 0xF0, 0xED, 0x15, 0x00]
    (lea_r64_effect_step 0x1000014c9 0x48 (by decide) 6 (.rip 0x15edf0) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000014c9 0x48 (by decide) 6 (.rip 0x15edf0) (by decide) (by decide) (by decide))

theorem pinned14c9 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op14c9 wide).off (op14c9 wide).raw := by
  change Slice image 0x14c9 [0x48, 0x8D, 0x35, 0xF0, 0xED, 0x15, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op14d0 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x14d0 [0xE8, 0xE6, 0xD6, 0x01, 0x00]
    (call_rel32_effect_step_data 0x1000014d0 0x1d6e6 (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x1000014d0 0x1d6e6 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned14d0 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op14d0 wide).off (op14d0 wide).raw := by
  change Slice image 0x14d0 [0xE8, 0xE6, 0xD6, 0x01, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op14d5 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x14d5 [0x85, 0xC0]
    (test_r32_r32_effect_step 0x1000014d5 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x1000014d5 0xc0 (by decide))

theorem pinned14d5 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op14d5 wide).off (op14d5 wide).raw := by
  change Slice image 0x14d5 [0x85, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op14d7 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x14d7 [0x0F, 0x85, 0x27, 0x01, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000014d7)
      (jcc_rel32_effect_step 0x1000014d7 5 0x127) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000014d7)
      (jcc_rel32_effect_exact 0x1000014d7 5 0x127) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned14d7 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op14d7 wide).off (op14d7 wide).raw := by
  change Slice image 0x14d7 [0x0F, 0x85, 0x27, 0x01, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op14dd (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x14dd [0x48, 0x8D, 0x3D, 0x4C, 0xEC, 0x15, 0x00]
    (lea_r64_effect_step 0x1000014dd 0x48 (by decide) 7 (.rip 0x15ec4c) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000014dd 0x48 (by decide) 7 (.rip 0x15ec4c) (by decide) (by decide) (by decide))

theorem pinned14dd (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op14dd wide).off (op14dd wide).raw := by
  change Slice image 0x14dd [0x48, 0x8D, 0x3D, 0x4C, 0xEC, 0x15, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op14e4 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x14e4 [0x48, 0x8D, 0x35, 0x6B, 0x5C, 0x02, 0x00]
    (lea_r64_effect_step 0x1000014e4 0x48 (by decide) 6 (.rip 0x25c6b) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000014e4 0x48 (by decide) 6 (.rip 0x25c6b) (by decide) (by decide) (by decide))

theorem pinned14e4 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op14e4 wide).off (op14e4 wide).raw := by
  change Slice image 0x14e4 [0x48, 0x8D, 0x35, 0x6B, 0x5C, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op14eb [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x14eb [0xE8, 0x19, 0xDA, 0x01, 0x00]
    (call_rel32_effect_step_data 0x1000014eb 0x1da19 (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x1000014eb 0x1da19 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned14eb [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op14eb wide).off (op14eb wide).raw := by
  change Slice image 0x14eb [0xE8, 0x19, 0xDA, 0x01, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op14f0 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x14f0 [0x85, 0xC0]
    (test_r32_r32_effect_step 0x1000014f0 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x1000014f0 0xc0 (by decide))

theorem pinned14f0 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op14f0 wide).off (op14f0 wide).raw := by
  change Slice image 0x14f0 [0x85, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op14f2 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x14f2 [0x0F, 0x85, 0x0C, 0x01, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000014f2)
      (jcc_rel32_effect_step 0x1000014f2 5 0x10c) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000014f2)
      (jcc_rel32_effect_exact 0x1000014f2 5 0x10c) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned14f2 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op14f2 wide).off (op14f2 wide).raw := by
  change Slice image 0x14f2 [0x0F, 0x85, 0x0C, 0x01, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op14f8 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x14f8 [0x48, 0x8D, 0x3D, 0x31, 0xEC, 0x15, 0x00]
    (lea_r64_effect_step 0x1000014f8 0x48 (by decide) 7 (.rip 0x15ec31) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000014f8 0x48 (by decide) 7 (.rip 0x15ec31) (by decide) (by decide) (by decide))

theorem pinned14f8 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op14f8 wide).off (op14f8 wide).raw := by
  change Slice image 0x14f8 [0x48, 0x8D, 0x3D, 0x31, 0xEC, 0x15, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op14ff (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x14ff [0x48, 0x8D, 0x15, 0x2A, 0x01, 0x00, 0x00]
    (lea_r64_effect_step 0x1000014ff 0x48 (by decide) 2 (.rip 0x12a) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000014ff 0x48 (by decide) 2 (.rip 0x12a) (by decide) (by decide) (by decide))

theorem pinned14ff (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op14ff wide).off (op14ff wide).raw := by
  change Slice image 0x14ff [0x48, 0x8D, 0x15, 0x2A, 0x01, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1506 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1506 [0x48, 0x8D, 0x0D, 0x78, 0x01, 0x00, 0x00]
    (lea_r64_effect_step 0x100001506 0x48 (by decide) 1 (.rip 0x178) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001506 0x48 (by decide) 1 (.rip 0x178) (by decide) (by decide) (by decide))

theorem pinned1506 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1506 wide).off (op1506 wide).raw := by
  change Slice image 0x1506 [0x48, 0x8D, 0x0D, 0x78, 0x01, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op150d (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x150d [0x31, 0xDB]
    (xor_r32_r32_effect_step 0x10000150d 0xdb (by decide))
    (xor_r32_r32_effect_exact 0x10000150d 0xdb (by decide))

theorem pinned150d (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op150d wide).off (op150d wide).raw := by
  change Slice image 0x150d [0x31, 0xDB]
  exact sectionAt (by decide +kernel)

noncomputable def op150f (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x150f [0x31, 0xF6]
    (xor_r32_r32_effect_step 0x10000150f 0xf6 (by decide))
    (xor_r32_r32_effect_exact 0x10000150f 0xf6 (by decide))

theorem pinned150f (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op150f wide).off (op150f wide).raw := by
  change Slice image 0x150f [0x31, 0xF6]
  exact sectionAt (by decide +kernel)

noncomputable def op1511 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1511 [0x45, 0x31, 0xC0]
    (xor_r32_r32_rex_effect_step 0x100001511 0x45 0xc0 (by decide) (by decide))
    (xor_r32_r32_rex_effect_exact 0x100001511 0x45 0xc0 (by decide) (by decide))

theorem pinned1511 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1511 wide).off (op1511 wide).raw := by
  change Slice image 0x1511 [0x45, 0x31, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op1514 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1514 [0xE8, 0x08, 0xD9, 0x01, 0x00]
    (call_rel32_effect_step_data 0x100001514 0x1d908 (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x100001514 0x1d908 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned1514 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1514 wide).off (op1514 wide).raw := by
  change Slice image 0x1514 [0xE8, 0x08, 0xD9, 0x01, 0x00]
  exact sectionAt (by decide +kernel)

variable (noLam : ∀ s : X86.State σ, ReadyToStep s →
  Prelude.ReportsCPUFeature Bindings.processor s CPUID_LAM_Encoding false)

noncomputable def op1519 [DataModel σ] : Instruction σ :=
  certifyAt 0x1519 (0x48 :: 0xa1 :: immBytes 64 0x10002d490)
    (mov_rax_moffs64_effect_step_data 0x100001519 0x48 (by decide) 0x10002d490 noLam)
    (mov_rax_moffs64_effect_exact_data 0x100001519 0x48 (by decide) 0x10002d490 noLam)

theorem pinned1519 [DataModel σ] :
    Slice image (op1519 noLam).off (op1519 noLam).raw :=
  ServiceElf.mov1519

noncomputable def op1523 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1523 [0x4C, 0x8D, 0x7D, 0xC0]
    (lea_r64_effect_step 0x100001523 0x4c (by decide) 7 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001523 0x4c (by decide) 7 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide))

theorem pinned1523 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1523 wide).off (op1523 wide).raw := by
  change Slice image 0x1523 [0x4C, 0x8D, 0x7D, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op1527 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1527 [0x49, 0x89, 0x47, 0x10]
    (mov_m64_r64_effect_step_data 0x100001527 0x49 (by decide) 0 (.base 15 (.d8 0x10)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x100001527 0x49 (by decide) 0 (.base 15 (.d8 0x10)) (by decide) (by decide) (by decide))

theorem pinned1527 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1527 wide).off (op1527 wide).raw := by
  change Slice image 0x1527 [0x49, 0x89, 0x47, 0x10]
  exact sectionAt (by decide +kernel)

noncomputable def op152b [DataModel σ] : Instruction σ :=
  certifyAt 0x152b (0x48 :: 0xa1 :: immBytes 64 0x10002d488)
    (mov_rax_moffs64_effect_step_data 0x10000152b 0x48 (by decide) 0x10002d488 noLam)
    (mov_rax_moffs64_effect_exact_data 0x10000152b 0x48 (by decide) 0x10002d488 noLam)

theorem pinned152b [DataModel σ] :
    Slice image (op152b noLam).off (op152b noLam).raw :=
  ServiceElf.mov152b

noncomputable def op1535 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1535 [0x49, 0x89, 0x47, 0x08]
    (mov_m64_r64_effect_step_data 0x100001535 0x49 (by decide) 0 (.base 15 (.d8 0x8)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x100001535 0x49 (by decide) 0 (.base 15 (.d8 0x8)) (by decide) (by decide) (by decide))

theorem pinned1535 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1535 wide).off (op1535 wide).raw := by
  change Slice image 0x1535 [0x49, 0x89, 0x47, 0x08]
  exact sectionAt (by decide +kernel)

noncomputable def op1539 [DataModel σ] : Instruction σ :=
  certifyAt 0x1539 (0x48 :: 0xa1 :: immBytes 64 0x10002d480)
    (mov_rax_moffs64_effect_step_data 0x100001539 0x48 (by decide) 0x10002d480 noLam)
    (mov_rax_moffs64_effect_exact_data 0x100001539 0x48 (by decide) 0x10002d480 noLam)

theorem pinned1539 [DataModel σ] :
    Slice image (op1539 noLam).off (op1539 noLam).raw :=
  ServiceElf.mov1539

noncomputable def op1543 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1543 [0x49, 0x89, 0x07]
    (mov_m64_r64_effect_step_data 0x100001543 0x49 (by decide) 0 (.base 15 .none) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x100001543 0x49 (by decide) 0 (.base 15 .none) (by decide) (by decide) (by decide))

theorem pinned1543 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1543 wide).off (op1543 wide).raw := by
  change Slice image 0x1543 [0x49, 0x89, 0x07]
  exact sectionAt (by decide +kernel)

noncomputable def op1546 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1546 [0xBA, 0x06, 0x00, 0x00, 0x00]
    (mov_r32_imm32_effect_step 0x100001546 0xba (by decide) 0x6)
    (mov_r32_imm32_effect_exact 0x100001546 0xba (by decide) 0x6)

theorem pinned1546 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1546 wide).off (op1546 wide).raw := by
  change Slice image 0x1546 [0xBA, 0x06, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op154b (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x154b [0x4C, 0x89, 0xFF]
    (mov_r64_r64_effect_step 0x10000154b 0x4c 0xff (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x10000154b 0x4c 0xff (by decide) (by decide))

theorem pinned154b (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op154b wide).off (op154b wide).raw := by
  change Slice image 0x154b [0x4C, 0x89, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op154e (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x154e [0x4C, 0x89, 0xF6]
    (mov_r64_r64_effect_step 0x10000154e 0x4c 0xf6 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x10000154e 0x4c 0xf6 (by decide) (by decide))

theorem pinned154e (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op154e wide).off (op154e wide).raw := by
  change Slice image 0x154e [0x4C, 0x89, 0xF6]
  exact sectionAt (by decide +kernel)

noncomputable def op1551 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1551 [0xE8, 0xC9, 0xEA, 0xFF, 0xFF]
    (call_rel32_effect_step_data 0x100001551 0xffffeac9 (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x100001551 0xffffeac9 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned1551 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1551 wide).off (op1551 wide).raw := by
  change Slice image 0x1551 [0xE8, 0xC9, 0xEA, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op1556 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1556 [0x4C, 0x89, 0xFF]
    (mov_r64_r64_effect_step 0x100001556 0x4c 0xff (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001556 0x4c 0xff (by decide) (by decide))

theorem pinned1556 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1556 wide).off (op1556 wide).raw := by
  change Slice image 0x1556 [0x4C, 0x89, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op1559 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1559 [0xE8, 0x1F, 0xED, 0xFF, 0xFF]
    (call_rel32_effect_step_data 0x100001559 0xffffed1f (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x100001559 0xffffed1f (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned1559 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1559 wide).off (op1559 wide).raw := by
  change Slice image 0x1559 [0xE8, 0x1F, 0xED, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op155e (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x155e [0xBF, 0x10, 0x27, 0x00, 0x00]
    (mov_r32_imm32_effect_step 0x10000155e 0xbf (by decide) 0x2710)
    (mov_r32_imm32_effect_exact 0x10000155e 0xbf (by decide) 0x2710)

theorem pinned155e (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op155e wide).off (op155e wide).raw := by
  change Slice image 0x155e [0xBF, 0x10, 0x27, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1563 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1563 [0xE8, 0x3B, 0xED, 0xFF, 0xFF]
    (call_rel32_effect_step_data 0x100001563 0xffffed3b (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x100001563 0xffffed3b (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned1563 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1563 wide).off (op1563 wide).raw := by
  change Slice image 0x1563 [0xE8, 0x3B, 0xED, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op1568 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1568 [0x85, 0xC0]
    (test_r32_r32_effect_step 0x100001568 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x100001568 0xc0 (by decide))

theorem pinned1568 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1568 wide).off (op1568 wide).raw := by
  change Slice image 0x1568 [0x85, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op156a [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x156a [0x0F, 0x85, 0x94, 0x00, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000156a)
      (jcc_rel32_effect_step 0x10000156a 5 0x94) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000156a)
      (jcc_rel32_effect_exact 0x10000156a 5 0x94) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned156a [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op156a wide).off (op156a wide).raw := by
  change Slice image 0x156a [0x0F, 0x85, 0x94, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1570 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1570 [0xC6, 0x05, 0x01, 0xF1, 0x15, 0x00, 0x01]
    (mov_m8_imm8_effect_step_data 0x100001570 (.rip 0x15f101) (by decide) (by decide) (by decide) 0x1)
    (mov_m8_imm8_effect_exact_data 0x100001570 (.rip 0x15f101) (by decide) (by decide) (by decide) 0x1)

theorem pinned1570 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1570 wide).off (op1570 wide).raw := by
  change Slice image 0x1570 [0xC6, 0x05, 0x01, 0xF1, 0x15, 0x00, 0x01]
  exact sectionAt (by decide +kernel)

noncomputable def op1577 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1577 [0x48, 0x8D, 0x3D, 0xB2, 0xEB, 0x15, 0x00]
    (lea_r64_effect_step 0x100001577 0x48 (by decide) 7 (.rip 0x15ebb2) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001577 0x48 (by decide) 7 (.rip 0x15ebb2) (by decide) (by decide) (by decide))

theorem pinned1577 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1577 wide).off (op1577 wide).raw := by
  change Slice image 0x1577 [0x48, 0x8D, 0x3D, 0xB2, 0xEB, 0x15, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op157e [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x157e [0xE8, 0xD0, 0xDB, 0x01, 0x00]
    (call_rel32_effect_step_data 0x10000157e 0x1dbd0 (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x10000157e 0x1dbd0 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned157e [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op157e wide).off (op157e wide).raw := by
  change Slice image 0x157e [0xE8, 0xD0, 0xDB, 0x01, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1583 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1583 [0x85, 0xC0]
    (test_r32_r32_effect_step 0x100001583 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x100001583 0xc0 (by decide))

theorem pinned1583 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1583 wide).off (op1583 wide).raw := by
  change Slice image 0x1583 [0x85, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op1585 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1585 [0x75, 0x7D]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001585)
      (jcc_rel8_effect_step 0x100001585 5 0x7d) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001585)
      (jcc_rel8_effect_exact 0x100001585 5 0x7d) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned1585 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1585 wide).off (op1585 wide).raw := by
  change Slice image 0x1585 [0x75, 0x7D]
  exact sectionAt (by decide +kernel)

noncomputable def op1587 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1587 [0xE8, 0xD8, 0xEB, 0xFF, 0xFF]
    (call_rel32_effect_step_data 0x100001587 0xffffebd8 (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x100001587 0xffffebd8 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned1587 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1587 wide).off (op1587 wide).raw := by
  change Slice image 0x1587 [0xE8, 0xD8, 0xEB, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op158c (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x158c [0x48, 0x85, 0xC0]
    (test_r64_r64_effect_step 0x10000158c 0x48 0xc0 (by decide) (by decide))
    (test_r64_r64_effect_exact 0x10000158c 0x48 0xc0 (by decide) (by decide))

theorem pinned158c (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op158c wide).off (op158c wide).raw := by
  change Slice image 0x158c [0x48, 0x85, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op158f [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x158f [0x74, 0x73]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000158f)
      (jcc_rel8_effect_step 0x10000158f 4 0x73) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000158f)
      (jcc_rel8_effect_exact 0x10000158f 4 0x73) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned158f [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op158f wide).off (op158f wide).raw := by
  change Slice image 0x158f [0x74, 0x73]
  exact sectionAt (by decide +kernel)

noncomputable def op1591 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1591 [0x48, 0x3B, 0x05, 0x80, 0xEB, 0x05, 0x00]
    (cmp_r64_m64_effect_step_data 0x100001591 0x48 (by decide) 0 (.rip 0x5eb80) (by decide) (by decide) (by decide))
    (cmp_r64_m64_effect_exact_data 0x100001591 0x48 (by decide) 0 (.rip 0x5eb80) (by decide) (by decide) (by decide))

theorem pinned1591 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1591 wide).off (op1591 wide).raw := by
  change Slice image 0x1591 [0x48, 0x3B, 0x05, 0x80, 0xEB, 0x05, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1598 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1598 [0x73, 0x6A]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001598)
      (jcc_rel8_effect_step 0x100001598 3 0x6a) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001598)
      (jcc_rel8_effect_exact 0x100001598 3 0x6a) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned1598 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1598 wide).off (op1598 wide).raw := by
  change Slice image 0x1598 [0x73, 0x6A]
  exact sectionAt (by decide +kernel)

noncomputable def op159a [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x159a [0x48, 0x3B, 0x05, 0x7F, 0xEB, 0x05, 0x00]
    (cmp_r64_m64_effect_step_data 0x10000159a 0x48 (by decide) 0 (.rip 0x5eb7f) (by decide) (by decide) (by decide))
    (cmp_r64_m64_effect_exact_data 0x10000159a 0x48 (by decide) 0 (.rip 0x5eb7f) (by decide) (by decide) (by decide))

theorem pinned159a [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op159a wide).off (op159a wide).raw := by
  change Slice image 0x159a [0x48, 0x3B, 0x05, 0x7F, 0xEB, 0x05, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op15a1 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x15a1 [0x73, 0x61]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000015a1)
      (jcc_rel8_effect_step 0x1000015a1 3 0x61) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000015a1)
      (jcc_rel8_effect_exact 0x1000015a1 3 0x61) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned15a1 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op15a1 wide).off (op15a1 wide).raw := by
  change Slice image 0x15a1 [0x73, 0x61]
  exact sectionAt (by decide +kernel)

noncomputable def op15a3 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x15a3 [0x81, 0x3D, 0x8F, 0xEB, 0x15, 0x00, 0x04, 0x03, 0x00, 0x00]
    (cmp_m32_imm32_effect_step_data 0x1000015a3 (.rip 0x15eb8f) (by decide) (by decide) (by decide) 0x304)
    (cmp_m32_imm32_effect_exact_data 0x1000015a3 (.rip 0x15eb8f) (by decide) (by decide) (by decide) 0x304)

theorem pinned15a3 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op15a3 wide).off (op15a3 wide).raw := by
  change Slice image 0x15a3 [0x81, 0x3D, 0x8F, 0xEB, 0x15, 0x00, 0x04, 0x03, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op15ad [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x15ad [0x75, 0x55]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000015ad)
      (jcc_rel8_effect_step 0x1000015ad 5 0x55) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000015ad)
      (jcc_rel8_effect_exact 0x1000015ad 5 0x55) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned15ad [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op15ad wide).off (op15ad wide).raw := by
  change Slice image 0x15ad [0x75, 0x55]
  exact sectionAt (by decide +kernel)

noncomputable def op15af (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x15af [0x48, 0x8D, 0x3D, 0x7A, 0xEB, 0x15, 0x00]
    (lea_r64_effect_step 0x1000015af 0x48 (by decide) 7 (.rip 0x15eb7a) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000015af 0x48 (by decide) 7 (.rip 0x15eb7a) (by decide) (by decide) (by decide))

theorem pinned15af (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op15af wide).off (op15af wide).raw := by
  change Slice image 0x15af [0x48, 0x8D, 0x3D, 0x7A, 0xEB, 0x15, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op15b6 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x15b6 [0xE8, 0x9D, 0xDA, 0x01, 0x00]
    (call_rel32_effect_step_data 0x1000015b6 0x1da9d (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x1000015b6 0x1da9d (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned15b6 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op15b6 wide).off (op15b6 wide).raw := by
  change Slice image 0x15b6 [0xE8, 0x9D, 0xDA, 0x01, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op15bb (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x15bb [0x85, 0xC0]
    (test_r32_r32_effect_step 0x1000015bb 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x1000015bb 0xc0 (by decide))

theorem pinned15bb (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op15bb wide).off (op15bb wide).raw := by
  change Slice image 0x15bb [0x85, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op15bd [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x15bd [0x75, 0x45]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000015bd)
      (jcc_rel8_effect_step 0x1000015bd 5 0x45) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000015bd)
      (jcc_rel8_effect_exact 0x1000015bd 5 0x45) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned15bd [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op15bd wide).off (op15bd wide).raw := by
  change Slice image 0x15bd [0x75, 0x45]
  exact sectionAt (by decide +kernel)

noncomputable def op15bf (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x15bf [0x48, 0x8D, 0x3D, 0x6A, 0xEB, 0x15, 0x00]
    (lea_r64_effect_step 0x1000015bf 0x48 (by decide) 7 (.rip 0x15eb6a) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000015bf 0x48 (by decide) 7 (.rip 0x15eb6a) (by decide) (by decide) (by decide))

theorem pinned15bf (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op15bf wide).off (op15bf wide).raw := by
  change Slice image 0x15bf [0x48, 0x8D, 0x3D, 0x6A, 0xEB, 0x15, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op15c6 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x15c6 [0xE8, 0xD4, 0xDA, 0x01, 0x00]
    (call_rel32_effect_step_data 0x1000015c6 0x1dad4 (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x1000015c6 0x1dad4 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned15c6 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op15c6 wide).off (op15c6 wide).raw := by
  change Slice image 0x15c6 [0xE8, 0xD4, 0xDA, 0x01, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op15cb (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x15cb [0x48, 0x85, 0xC0]
    (test_r64_r64_effect_step 0x1000015cb 0x48 0xc0 (by decide) (by decide))
    (test_r64_r64_effect_exact 0x1000015cb 0x48 0xc0 (by decide) (by decide))

theorem pinned15cb (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op15cb wide).off (op15cb wide).raw := by
  change Slice image 0x15cb [0x48, 0x85, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op15ce [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x15ce [0x74, 0x34]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000015ce)
      (jcc_rel8_effect_step 0x1000015ce 4 0x34) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000015ce)
      (jcc_rel8_effect_exact 0x1000015ce 4 0x34) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned15ce [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op15ce wide).off (op15ce wide).raw := by
  change Slice image 0x15ce [0x74, 0x34]
  exact sectionAt (by decide +kernel)

noncomputable def op15d0 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x15d0 [0x48, 0x8D, 0x3D, 0x59, 0xEB, 0x15, 0x00]
    (lea_r64_effect_step 0x1000015d0 0x48 (by decide) 7 (.rip 0x15eb59) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000015d0 0x48 (by decide) 7 (.rip 0x15eb59) (by decide) (by decide) (by decide))

theorem pinned15d0 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op15d0 wide).off (op15d0 wide).raw := by
  change Slice image 0x15d0 [0x48, 0x8D, 0x3D, 0x59, 0xEB, 0x15, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op15d7 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x15d7 [0xE8, 0x6F, 0xDA, 0x01, 0x00]
    (call_rel32_effect_step_data 0x1000015d7 0x1da6f (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x1000015d7 0x1da6f (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned15d7 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op15d7 wide).off (op15d7 wide).raw := by
  change Slice image 0x15d7 [0xE8, 0x6F, 0xDA, 0x01, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op15dc (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x15dc [0x48, 0x85, 0xC0]
    (test_r64_r64_effect_step 0x1000015dc 0x48 0xc0 (by decide) (by decide))
    (test_r64_r64_effect_exact 0x1000015dc 0x48 0xc0 (by decide) (by decide))

theorem pinned15dc (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op15dc wide).off (op15dc wide).raw := by
  change Slice image 0x15dc [0x48, 0x85, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op15df [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x15df [0x74, 0x23]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000015df)
      (jcc_rel8_effect_step 0x1000015df 4 0x23) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000015df)
      (jcc_rel8_effect_exact 0x1000015df 4 0x23) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned15df [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op15df wide).off (op15df wide).raw := by
  change Slice image 0x15df [0x74, 0x23]
  exact sectionAt (by decide +kernel)

noncomputable def op15e1 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x15e1 [0x48, 0x8D, 0x35, 0x02, 0x5C, 0x02, 0x00]
    (lea_r64_effect_step 0x1000015e1 0x48 (by decide) 6 (.rip 0x25c02) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000015e1 0x48 (by decide) 6 (.rip 0x25c02) (by decide) (by decide) (by decide))

theorem pinned15e1 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op15e1 wide).off (op15e1 wide).raw := by
  change Slice image 0x15e1 [0x48, 0x8D, 0x35, 0x02, 0x5C, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op15e8 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x15e8 [0x48, 0x89, 0xC7]
    (mov_r64_r64_effect_step 0x1000015e8 0x48 0xc7 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000015e8 0x48 0xc7 (by decide) (by decide))

theorem pinned15e8 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op15e8 wide).off (op15e8 wide).raw := by
  change Slice image 0x15e8 [0x48, 0x89, 0xC7]
  exact sectionAt (by decide +kernel)

noncomputable def op15eb [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x15eb [0xE8, 0xF0, 0xEA, 0xFF, 0xFF]
    (call_rel32_effect_step_data 0x1000015eb 0xffffeaf0 (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x1000015eb 0xffffeaf0 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned15eb [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op15eb wide).off (op15eb wide).raw := by
  change Slice image 0x15eb [0xE8, 0xF0, 0xEA, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op15f0 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x15f0 [0x85, 0xC0]
    (test_r32_r32_effect_step 0x1000015f0 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x1000015f0 0xc0 (by decide))

theorem pinned15f0 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op15f0 wide).off (op15f0 wide).raw := by
  change Slice image 0x15f0 [0x85, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op15f2 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x15f2 [0x75, 0x10]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000015f2)
      (jcc_rel8_effect_step 0x1000015f2 5 0x10) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000015f2)
      (jcc_rel8_effect_exact 0x1000015f2 5 0x10) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned15f2 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op15f2 wide).off (op15f2 wide).raw := by
  change Slice image 0x15f2 [0x75, 0x10]
  exact sectionAt (by decide +kernel)

noncomputable def op15f4 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x15f4 [0xC6, 0x05, 0x2D, 0xEB, 0x05, 0x00, 0x01]
    (mov_m8_imm8_effect_step_data 0x1000015f4 (.rip 0x5eb2d) (by decide) (by decide) (by decide) 0x1)
    (mov_m8_imm8_effect_exact_data 0x1000015f4 (.rip 0x5eb2d) (by decide) (by decide) (by decide) 0x1)

theorem pinned15f4 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op15f4 wide).off (op15f4 wide).raw := by
  change Slice image 0x15f4 [0xC6, 0x05, 0x2D, 0xEB, 0x05, 0x00, 0x01]
  exact sectionAt (by decide +kernel)

noncomputable def op15fb (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x15fb [0xBB, 0x01, 0x00, 0x00, 0x00]
    (mov_r32_imm32_effect_step 0x1000015fb 0xbb (by decide) 0x1)
    (mov_r32_imm32_effect_exact 0x1000015fb 0xbb (by decide) 0x1)

theorem pinned15fb (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op15fb wide).off (op15fb wide).raw := by
  change Slice image 0x15fb [0xBB, 0x01, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1600 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1600 [0xEB, 0x02]
    (jmp_rel8_effect_step_data 0x100001600 0x2 (Nat.lt_of_lt_of_le (by decide) wide))
    (jmp_rel8_effect_exact_data 0x100001600 0x2 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned1600 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1600 wide).off (op1600 wide).raw := by
  change Slice image 0x1600 [0xEB, 0x02]
  exact sectionAt (by decide +kernel)

noncomputable def op1602 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1602 [0x31, 0xDB]
    (xor_r32_r32_effect_step 0x100001602 0xdb (by decide))
    (xor_r32_r32_effect_exact 0x100001602 0xdb (by decide))

theorem pinned1602 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1602 wide).off (op1602 wide).raw := by
  change Slice image 0x1602 [0x31, 0xDB]
  exact sectionAt (by decide +kernel)

noncomputable def op1604 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1604 [0x89, 0xD8]
    (mov_r32_r32_effect_step 0x100001604 0xd8 (by decide))
    (mov_r32_r32_effect_exact 0x100001604 0xd8 (by decide))

theorem pinned1604 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1604 wide).off (op1604 wide).raw := by
  change Slice image 0x1604 [0x89, 0xD8]
  exact sectionAt (by decide +kernel)

noncomputable def op1606 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1606 [0x48, 0x83, 0xC4, 0x18]
    (add_r64_imm8_effect_step 0x100001606 0x48 0xc4 0x18 (by decide) (by decide) (by decide))
    (add_r64_imm8_effect_exact 0x100001606 0x48 0xc4 0x18 (by decide) (by decide) (by decide))

theorem pinned1606 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1606 wide).off (op1606 wide).raw := by
  change Slice image 0x1606 [0x48, 0x83, 0xC4, 0x18]
  exact sectionAt (by decide +kernel)

noncomputable def op160a [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x160a [0x5B]
    (pop_r64_effect_step_data 0x10000160a 0x5b (by decide) (by decide))
    (pop_r64_effect_exact_data 0x10000160a 0x5b (by decide))

theorem pinned160a [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op160a wide).off (op160a wide).raw := by
  change Slice image 0x160a [0x5B]
  exact sectionAt (by decide +kernel)

noncomputable def op160b [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x160b [0x41, 0x5C]
    (pop_r64_rex_effect_step_data 0x10000160b 0x41 0x5c (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x10000160b 0x41 0x5c (by decide) (by decide))

theorem pinned160b [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op160b wide).off (op160b wide).raw := by
  change Slice image 0x160b [0x41, 0x5C]
  exact sectionAt (by decide +kernel)

noncomputable def op160d [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x160d [0x41, 0x5D]
    (pop_r64_rex_effect_step_data 0x10000160d 0x41 0x5d (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x10000160d 0x41 0x5d (by decide) (by decide))

theorem pinned160d [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op160d wide).off (op160d wide).raw := by
  change Slice image 0x160d [0x41, 0x5D]
  exact sectionAt (by decide +kernel)

noncomputable def op160f [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x160f [0x41, 0x5E]
    (pop_r64_rex_effect_step_data 0x10000160f 0x41 0x5e (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x10000160f 0x41 0x5e (by decide) (by decide))

theorem pinned160f [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op160f wide).off (op160f wide).raw := by
  change Slice image 0x160f [0x41, 0x5E]
  exact sectionAt (by decide +kernel)

noncomputable def op1611 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1611 [0x41, 0x5F]
    (pop_r64_rex_effect_step_data 0x100001611 0x41 0x5f (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x100001611 0x41 0x5f (by decide) (by decide))

theorem pinned1611 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1611 wide).off (op1611 wide).raw := by
  change Slice image 0x1611 [0x41, 0x5F]
  exact sectionAt (by decide +kernel)

noncomputable def op1613 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1613 [0x5D]
    (pop_r64_effect_step_data 0x100001613 0x5d (by decide) (by decide))
    (pop_r64_effect_exact_data 0x100001613 0x5d (by decide))

theorem pinned1613 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1613 wide).off (op1613 wide).raw := by
  change Slice image 0x1613 [0x5D]
  exact sectionAt (by decide +kernel)

noncomputable def op1614 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1614 [0xC3]
    (ret_effect_step_data 0x100001614)
    (ret_effect_exact_data 0x100001614)

theorem pinned1614 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1614 wide).off (op1614 wide).raw := by
  change Slice image 0x1614 [0xC3]
  exact sectionAt (by decide +kernel)

noncomputable def op1615 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1615 [0x55]
    (push_r64_effect_step_data 0x100001615 0x55 (by decide))
    (push_r64_effect_exact_data 0x100001615 0x55 (by decide))

theorem pinned1615 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1615 wide).off (op1615 wide).raw := by
  change Slice image 0x1615 [0x55]
  exact sectionAt (by decide +kernel)

noncomputable def op1616 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1616 [0x48, 0x89, 0xE5]
    (mov_r64_r64_effect_step 0x100001616 0x48 0xe5 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001616 0x48 0xe5 (by decide) (by decide))

theorem pinned1616 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1616 wide).off (op1616 wide).raw := by
  change Slice image 0x1616 [0x48, 0x89, 0xE5]
  exact sectionAt (by decide +kernel)

noncomputable def op1619 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1619 [0x48, 0x89, 0xF7]
    (mov_r64_r64_effect_step 0x100001619 0x48 0xf7 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001619 0x48 0xf7 (by decide) (by decide))

theorem pinned1619 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1619 wide).off (op1619 wide).raw := by
  change Slice image 0x1619 [0x48, 0x89, 0xF7]
  exact sectionAt (by decide +kernel)

noncomputable def op161c (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x161c [0x48, 0x89, 0xD6]
    (mov_r64_r64_effect_step 0x10000161c 0x48 0xd6 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x10000161c 0x48 0xd6 (by decide) (by decide))

theorem pinned161c (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op161c wide).off (op161c wide).raw := by
  change Slice image 0x161c [0x48, 0x89, 0xD6]
  exact sectionAt (by decide +kernel)

noncomputable def op161f [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x161f [0xE8, 0xDB, 0x3D, 0x01, 0x00]
    (call_rel32_effect_step_data 0x10000161f 0x13ddb (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x10000161f 0x13ddb (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned161f [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op161f wide).off (op161f wide).raw := by
  change Slice image 0x161f [0xE8, 0xDB, 0x3D, 0x01, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1624 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1624 [0x85, 0xC0]
    (test_r32_r32_effect_step 0x100001624 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x100001624 0xc0 (by decide))

theorem pinned1624 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1624 wide).off (op1624 wide).raw := by
  change Slice image 0x1624 [0x85, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op1626 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1626 [0xB9, 0x00, 0x8C, 0xFF, 0xFF]
    (mov_r32_imm32_effect_step 0x100001626 0xb9 (by decide) 0xffff8c00)
    (mov_r32_imm32_effect_exact 0x100001626 0xb9 (by decide) 0xffff8c00)

theorem pinned1626 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1626 wide).off (op1626 wide).raw := by
  change Slice image 0x1626 [0xB9, 0x00, 0x8C, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op162b (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x162b [0x0F, 0x45, 0xC1]
    (StepEffect.atFlags fun c => (cmov_r32_r32_effect_step 0x10000162b 5 0xc1 (by decide) c))
    (StepExact.atFlags fun c => (cmov_r32_r32_effect_exact 0x10000162b 5 0xc1 (by decide) c))

theorem pinned162b (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op162b wide).off (op162b wide).raw := by
  change Slice image 0x162b [0x0F, 0x45, 0xC1]
  exact sectionAt (by decide +kernel)

noncomputable def op162e [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x162e [0x5D]
    (pop_r64_effect_step_data 0x10000162e 0x5d (by decide) (by decide))
    (pop_r64_effect_exact_data 0x10000162e 0x5d (by decide))

theorem pinned162e [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op162e wide).off (op162e wide).raw := by
  change Slice image 0x162e [0x5D]
  exact sectionAt (by decide +kernel)

noncomputable def op162f [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x162f [0xC3]
    (ret_effect_step_data 0x10000162f)
    (ret_effect_exact_data 0x10000162f)

theorem pinned162f [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op162f wide).off (op162f wide).raw := by
  change Slice image 0x162f [0xC3]
  exact sectionAt (by decide +kernel)

noncomputable def op1630 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1630 [0x55]
    (push_r64_effect_step_data 0x100001630 0x55 (by decide))
    (push_r64_effect_exact_data 0x100001630 0x55 (by decide))

theorem pinned1630 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1630 wide).off (op1630 wide).raw := by
  change Slice image 0x1630 [0x55]
  exact sectionAt (by decide +kernel)

noncomputable def op1631 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1631 [0x48, 0x89, 0xE5]
    (mov_r64_r64_effect_step 0x100001631 0x48 0xe5 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001631 0x48 0xe5 (by decide) (by decide))

theorem pinned1631 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1631 wide).off (op1631 wide).raw := by
  change Slice image 0x1631 [0x48, 0x89, 0xE5]
  exact sectionAt (by decide +kernel)

noncomputable def op1634 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1634 [0x41, 0x56]
    (push_r64_rex_effect_step_data 0x100001634 0x41 0x56 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x100001634 0x41 0x56 (by decide) (by decide))

theorem pinned1634 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1634 wide).off (op1634 wide).raw := by
  change Slice image 0x1634 [0x41, 0x56]
  exact sectionAt (by decide +kernel)

noncomputable def op1636 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1636 [0x53]
    (push_r64_effect_step_data 0x100001636 0x53 (by decide))
    (push_r64_effect_exact_data 0x100001636 0x53 (by decide))

theorem pinned1636 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1636 wide).off (op1636 wide).raw := by
  change Slice image 0x1636 [0x53]
  exact sectionAt (by decide +kernel)

noncomputable def op1637 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1637 [0x48, 0x89, 0xD3]
    (mov_r64_r64_effect_step 0x100001637 0x48 0xd3 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001637 0x48 0xd3 (by decide) (by decide))

theorem pinned1637 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1637 wide).off (op1637 wide).raw := by
  change Slice image 0x1637 [0x48, 0x89, 0xD3]
  exact sectionAt (by decide +kernel)

noncomputable def op163a (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x163a [0x49, 0x89, 0xF6]
    (mov_r64_r64_effect_step 0x10000163a 0x49 0xf6 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x10000163a 0x49 0xf6 (by decide) (by decide))

theorem pinned163a (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op163a wide).off (op163a wide).raw := by
  change Slice image 0x163a [0x49, 0x89, 0xF6]
  exact sectionAt (by decide +kernel)

noncomputable def op163d [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x163d [0xE8, 0x22, 0xEB, 0xFF, 0xFF]
    (call_rel32_effect_step_data 0x10000163d 0xffffeb22 (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x10000163d 0xffffeb22 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned163d [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op163d wide).off (op163d wide).raw := by
  change Slice image 0x163d [0xE8, 0x22, 0xEB, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op1642 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1642 [0x48, 0x89, 0xC1]
    (mov_r64_r64_effect_step 0x100001642 0x48 0xc1 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001642 0x48 0xc1 (by decide) (by decide))

theorem pinned1642 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1642 wide).off (op1642 wide).raw := by
  change Slice image 0x1642 [0x48, 0x89, 0xC1]
  exact sectionAt (by decide +kernel)

noncomputable def op1645 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1645 [0xB8, 0x00, 0x98, 0xFF, 0xFF]
    (mov_r32_imm32_effect_step 0x100001645 0xb8 (by decide) 0xffff9800)
    (mov_r32_imm32_effect_exact 0x100001645 0xb8 (by decide) 0xffff9800)

theorem pinned1645 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1645 wide).off (op1645 wide).raw := by
  change Slice image 0x1645 [0xB8, 0x00, 0x98, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op164a (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x164a [0x48, 0x85, 0xC9]
    (test_r64_r64_effect_step 0x10000164a 0x48 0xc9 (by decide) (by decide))
    (test_r64_r64_effect_exact 0x10000164a 0x48 0xc9 (by decide) (by decide))

theorem pinned164a (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op164a wide).off (op164a wide).raw := by
  change Slice image 0x164a [0x48, 0x85, 0xC9]
  exact sectionAt (by decide +kernel)

noncomputable def op164d [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x164d [0x74, 0x31]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000164d)
      (jcc_rel8_effect_step 0x10000164d 4 0x31) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000164d)
      (jcc_rel8_effect_exact 0x10000164d 4 0x31) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned164d [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op164d wide).off (op164d wide).raw := by
  change Slice image 0x164d [0x74, 0x31]
  exact sectionAt (by decide +kernel)

noncomputable def op164f [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x164f [0x48, 0x3B, 0x0D, 0xC2, 0xEA, 0x05, 0x00]
    (cmp_r64_m64_effect_step_data 0x10000164f 0x48 (by decide) 1 (.rip 0x5eac2) (by decide) (by decide) (by decide))
    (cmp_r64_m64_effect_exact_data 0x10000164f 0x48 (by decide) 1 (.rip 0x5eac2) (by decide) (by decide) (by decide))

theorem pinned164f [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op164f wide).off (op164f wide).raw := by
  change Slice image 0x164f [0x48, 0x3B, 0x0D, 0xC2, 0xEA, 0x05, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1656 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1656 [0x73, 0x28]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001656)
      (jcc_rel8_effect_step 0x100001656 3 0x28) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001656)
      (jcc_rel8_effect_exact 0x100001656 3 0x28) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned1656 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1656 wide).off (op1656 wide).raw := by
  change Slice image 0x1656 [0x73, 0x28]
  exact sectionAt (by decide +kernel)

noncomputable def op1658 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1658 [0x48, 0x3B, 0x0D, 0xC1, 0xEA, 0x05, 0x00]
    (cmp_r64_m64_effect_step_data 0x100001658 0x48 (by decide) 1 (.rip 0x5eac1) (by decide) (by decide) (by decide))
    (cmp_r64_m64_effect_exact_data 0x100001658 0x48 (by decide) 1 (.rip 0x5eac1) (by decide) (by decide) (by decide))

theorem pinned1658 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1658 wide).off (op1658 wide).raw := by
  change Slice image 0x1658 [0x48, 0x3B, 0x0D, 0xC1, 0xEA, 0x05, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op165f [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x165f [0x73, 0x1F]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000165f)
      (jcc_rel8_effect_step 0x10000165f 3 0x1f) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000165f)
      (jcc_rel8_effect_exact 0x10000165f 3 0x1f) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned165f [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op165f wide).off (op165f wide).raw := by
  change Slice image 0x165f [0x73, 0x1F]
  exact sectionAt (by decide +kernel)

noncomputable def op1661 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1661 [0x4C, 0x89, 0xF7]
    (mov_r64_r64_effect_step 0x100001661 0x4c 0xf7 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001661 0x4c 0xf7 (by decide) (by decide))

theorem pinned1661 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1661 wide).off (op1661 wide).raw := by
  change Slice image 0x1661 [0x4C, 0x89, 0xF7]
  exact sectionAt (by decide +kernel)

noncomputable def op1664 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1664 [0x48, 0x89, 0xDE]
    (mov_r64_r64_effect_step 0x100001664 0x48 0xde (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001664 0x48 0xde (by decide) (by decide))

theorem pinned1664 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1664 wide).off (op1664 wide).raw := by
  change Slice image 0x1664 [0x48, 0x89, 0xDE]
  exact sectionAt (by decide +kernel)

noncomputable def op1667 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1667 [0xE8, 0xB6, 0xF5, 0xFF, 0xFF]
    (call_rel32_effect_step_data 0x100001667 0xfffff5b6 (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x100001667 0xfffff5b6 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned1667 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1667 wide).off (op1667 wide).raw := by
  change Slice image 0x1667 [0xE8, 0xB6, 0xF5, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op166c (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x166c [0x48, 0x89, 0xC1]
    (mov_r64_r64_effect_step 0x10000166c 0x48 0xc1 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x10000166c 0x48 0xc1 (by decide) (by decide))

theorem pinned166c (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op166c wide).off (op166c wide).raw := by
  change Slice image 0x166c [0x48, 0x89, 0xC1]
  exact sectionAt (by decide +kernel)

noncomputable def op166f (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x166f [0x48, 0x39, 0xD8]
    (cmp_r64_r64_effect_step 0x10000166f 0x48 0xd8 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x10000166f 0x48 0xd8 (by decide) (by decide))

theorem pinned166f (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op166f wide).off (op166f wide).raw := by
  change Slice image 0x166f [0x48, 0x39, 0xD8]
  exact sectionAt (by decide +kernel)

noncomputable def op1672 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1672 [0xBA, 0x00, 0x94, 0xFF, 0xFF]
    (mov_r32_imm32_effect_step 0x100001672 0xba (by decide) 0xffff9400)
    (mov_r32_imm32_effect_exact 0x100001672 0xba (by decide) 0xffff9400)

theorem pinned1672 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1672 wide).off (op1672 wide).raw := by
  change Slice image 0x1672 [0xBA, 0x00, 0x94, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op1677 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1677 [0x0F, 0x47, 0xC2]
    (StepEffect.atFlags fun c => (cmov_r32_r32_effect_step 0x100001677 7 0xc2 (by decide) c))
    (StepExact.atFlags fun c => (cmov_r32_r32_effect_exact 0x100001677 7 0xc2 (by decide) c))

theorem pinned1677 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1677 wide).off (op1677 wide).raw := by
  change Slice image 0x1677 [0x0F, 0x47, 0xC2]
  exact sectionAt (by decide +kernel)

noncomputable def op167a (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x167a [0x48, 0x85, 0xC9]
    (test_r64_r64_effect_step 0x10000167a 0x48 0xc9 (by decide) (by decide))
    (test_r64_r64_effect_exact 0x10000167a 0x48 0xc9 (by decide) (by decide))

theorem pinned167a (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op167a wide).off (op167a wide).raw := by
  change Slice image 0x167a [0x48, 0x85, 0xC9]
  exact sectionAt (by decide +kernel)

noncomputable def op167d (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x167d [0x0F, 0x4E, 0xC2]
    (StepEffect.atFlags fun c => (cmov_r32_r32_effect_step 0x10000167d 14 0xc2 (by decide) c))
    (StepExact.atFlags fun c => (cmov_r32_r32_effect_exact 0x10000167d 14 0xc2 (by decide) c))

theorem pinned167d (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op167d wide).off (op167d wide).raw := by
  change Slice image 0x167d [0x0F, 0x4E, 0xC2]
  exact sectionAt (by decide +kernel)

noncomputable def op1680 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1680 [0x5B]
    (pop_r64_effect_step_data 0x100001680 0x5b (by decide) (by decide))
    (pop_r64_effect_exact_data 0x100001680 0x5b (by decide))

theorem pinned1680 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1680 wide).off (op1680 wide).raw := by
  change Slice image 0x1680 [0x5B]
  exact sectionAt (by decide +kernel)

noncomputable def op1681 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1681 [0x41, 0x5E]
    (pop_r64_rex_effect_step_data 0x100001681 0x41 0x5e (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x100001681 0x41 0x5e (by decide) (by decide))

theorem pinned1681 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1681 wide).off (op1681 wide).raw := by
  change Slice image 0x1681 [0x41, 0x5E]
  exact sectionAt (by decide +kernel)

noncomputable def op1683 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1683 [0x5D]
    (pop_r64_effect_step_data 0x100001683 0x5d (by decide) (by decide))
    (pop_r64_effect_exact_data 0x100001683 0x5d (by decide))

theorem pinned1683 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1683 wide).off (op1683 wide).raw := by
  change Slice image 0x1683 [0x5D]
  exact sectionAt (by decide +kernel)

noncomputable def op1684 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1684 [0xC3]
    (ret_effect_step_data 0x100001684)
    (ret_effect_exact_data 0x100001684)

theorem pinned1684 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1684 wide).off (op1684 wide).raw := by
  change Slice image 0x1684 [0xC3]
  exact sectionAt (by decide +kernel)

noncomputable def op1685 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1685 [0x55]
    (push_r64_effect_step_data 0x100001685 0x55 (by decide))
    (push_r64_effect_exact_data 0x100001685 0x55 (by decide))

theorem pinned1685 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1685 wide).off (op1685 wide).raw := by
  change Slice image 0x1685 [0x55]
  exact sectionAt (by decide +kernel)

noncomputable def op1686 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1686 [0x48, 0x89, 0xE5]
    (mov_r64_r64_effect_step 0x100001686 0x48 0xe5 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001686 0x48 0xe5 (by decide) (by decide))

theorem pinned1686 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1686 wide).off (op1686 wide).raw := by
  change Slice image 0x1686 [0x48, 0x89, 0xE5]
  exact sectionAt (by decide +kernel)

noncomputable def op1689 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1689 [0x41, 0x56]
    (push_r64_rex_effect_step_data 0x100001689 0x41 0x56 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x100001689 0x41 0x56 (by decide) (by decide))

theorem pinned1689 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1689 wide).off (op1689 wide).raw := by
  change Slice image 0x1689 [0x41, 0x56]
  exact sectionAt (by decide +kernel)

noncomputable def op168b [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x168b [0x53]
    (push_r64_effect_step_data 0x10000168b 0x53 (by decide))
    (push_r64_effect_exact_data 0x10000168b 0x53 (by decide))

theorem pinned168b [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op168b wide).off (op168b wide).raw := by
  change Slice image 0x168b [0x53]
  exact sectionAt (by decide +kernel)

noncomputable def op168c (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x168c [0x48, 0x89, 0xD3]
    (mov_r64_r64_effect_step 0x10000168c 0x48 0xd3 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x10000168c 0x48 0xd3 (by decide) (by decide))

theorem pinned168c (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op168c wide).off (op168c wide).raw := by
  change Slice image 0x168c [0x48, 0x89, 0xD3]
  exact sectionAt (by decide +kernel)

noncomputable def op168f (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x168f [0x49, 0x89, 0xF6]
    (mov_r64_r64_effect_step 0x10000168f 0x49 0xf6 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x10000168f 0x49 0xf6 (by decide) (by decide))

theorem pinned168f (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op168f wide).off (op168f wide).raw := by
  change Slice image 0x168f [0x49, 0x89, 0xF6]
  exact sectionAt (by decide +kernel)

noncomputable def op1692 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1692 [0xE8, 0xCD, 0xEA, 0xFF, 0xFF]
    (call_rel32_effect_step_data 0x100001692 0xffffeacd (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x100001692 0xffffeacd (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned1692 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1692 wide).off (op1692 wide).raw := by
  change Slice image 0x1692 [0xE8, 0xCD, 0xEA, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op1697 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1697 [0x48, 0x89, 0xC2]
    (mov_r64_r64_effect_step 0x100001697 0x48 0xc2 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001697 0x48 0xc2 (by decide) (by decide))

theorem pinned1697 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1697 wide).off (op1697 wide).raw := by
  change Slice image 0x1697 [0x48, 0x89, 0xC2]
  exact sectionAt (by decide +kernel)

noncomputable def op169a [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x169a [0x48, 0x8B, 0x05, 0x77, 0xEA, 0x05, 0x00]
    (mov_r64_m64_effect_step_data 0x10000169a 0x48 (by decide) 0 (.rip 0x5ea77) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x10000169a 0x48 (by decide) 0 (.rip 0x5ea77) (by decide) (by decide) (by decide))

theorem pinned169a [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op169a wide).off (op169a wide).raw := by
  change Slice image 0x169a [0x48, 0x8B, 0x05, 0x77, 0xEA, 0x05, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op16a1 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x16a1 [0x48, 0x8B, 0x0D, 0x78, 0xEA, 0x05, 0x00]
    (mov_r64_m64_effect_step_data 0x1000016a1 0x48 (by decide) 1 (.rip 0x5ea78) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x1000016a1 0x48 (by decide) 1 (.rip 0x5ea78) (by decide) (by decide) (by decide))

theorem pinned16a1 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op16a1 wide).off (op16a1 wide).raw := by
  change Slice image 0x16a1 [0x48, 0x8B, 0x0D, 0x78, 0xEA, 0x05, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op16a8 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x16a8 [0x48, 0x39, 0xC8]
    (cmp_r64_r64_effect_step 0x1000016a8 0x48 0xc8 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x1000016a8 0x48 0xc8 (by decide) (by decide))

theorem pinned16a8 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op16a8 wide).off (op16a8 wide).raw := by
  change Slice image 0x16a8 [0x48, 0x39, 0xC8]
  exact sectionAt (by decide +kernel)

noncomputable def op16ab (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x16ab [0x48, 0x0F, 0x42, 0xC8]
    (StepEffect.atFlags fun c => (cmov_r64_r64_effect_step 0x1000016ab 2 0x48 (by decide) 0xc8 (by decide) c))
    (StepExact.atFlags fun c => (cmov_r64_r64_effect_exact 0x1000016ab 2 0x48 (by decide) 0xc8 (by decide) c))

theorem pinned16ab (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op16ab wide).off (op16ab wide).raw := by
  change Slice image 0x16ab [0x48, 0x0F, 0x42, 0xC8]
  exact sectionAt (by decide +kernel)

noncomputable def op16af (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x16af [0xB8, 0x00, 0x98, 0xFF, 0xFF]
    (mov_r32_imm32_effect_step 0x1000016af 0xb8 (by decide) 0xffff9800)
    (mov_r32_imm32_effect_exact 0x1000016af 0xb8 (by decide) 0xffff9800)

theorem pinned16af (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op16af wide).off (op16af wide).raw := by
  change Slice image 0x16af [0xB8, 0x00, 0x98, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op16b4 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x16b4 [0x48, 0x85, 0xD2]
    (test_r64_r64_effect_step 0x1000016b4 0x48 0xd2 (by decide) (by decide))
    (test_r64_r64_effect_exact 0x1000016b4 0x48 0xd2 (by decide) (by decide))

theorem pinned16b4 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op16b4 wide).off (op16b4 wide).raw := by
  change Slice image 0x16b4 [0x48, 0x85, 0xD2]
  exact sectionAt (by decide +kernel)

noncomputable def op16b7 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x16b7 [0x74, 0x3F]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000016b7)
      (jcc_rel8_effect_step 0x1000016b7 4 0x3f) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000016b7)
      (jcc_rel8_effect_exact 0x1000016b7 4 0x3f) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned16b7 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op16b7 wide).off (op16b7 wide).raw := by
  change Slice image 0x16b7 [0x74, 0x3F]
  exact sectionAt (by decide +kernel)

noncomputable def op16b9 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x16b9 [0x48, 0x29, 0xD1]
    (sub_r64_r64_effect_step 0x1000016b9 0x48 0xd1 (by decide) (by decide))
    (sub_r64_r64_effect_exact 0x1000016b9 0x48 0xd1 (by decide) (by decide))

theorem pinned16b9 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op16b9 wide).off (op16b9 wide).raw := by
  change Slice image 0x16b9 [0x48, 0x29, 0xD1]
  exact sectionAt (by decide +kernel)

noncomputable def op16bc [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x16bc [0x76, 0x3A]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000016bc)
      (jcc_rel8_effect_step 0x1000016bc 6 0x3a) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000016bc)
      (jcc_rel8_effect_exact 0x1000016bc 6 0x3a) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned16bc [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op16bc wide).off (op16bc wide).raw := by
  change Slice image 0x16bc [0x76, 0x3A]
  exact sectionAt (by decide +kernel)

noncomputable def op16be (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x16be [0x48, 0x81, 0xC1, 0x3F, 0x42, 0x0F, 0x00]
    (add_r64_imm32_effect_step 0x1000016be 0x48 0xc1 0xf423f (by decide) (by decide) (by decide))
    (add_r64_imm32_effect_exact 0x1000016be 0x48 0xc1 0xf423f (by decide) (by decide) (by decide))

theorem pinned16be (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op16be wide).off (op16be wide).raw := by
  change Slice image 0x16be [0x48, 0x81, 0xC1, 0x3F, 0x42, 0x0F, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op16c5 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x16c5 [0x48, 0xBA, 0xDB, 0x34, 0xB6, 0xD7, 0x82, 0xDE, 0x1B, 0x43]
    (mov_r64_imm64_effect_step 0x1000016c5 0x48 0xba (by decide) (by decide) 0x431bde82d7b634db)
    (mov_r64_imm64_effect_exact 0x1000016c5 0x48 0xba (by decide) (by decide) 0x431bde82d7b634db)

theorem pinned16c5 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op16c5 wide).off (op16c5 wide).raw := by
  change Slice image 0x16c5 [0x48, 0xBA, 0xDB, 0x34, 0xB6, 0xD7, 0x82, 0xDE, 0x1B, 0x43]
  exact sectionAt (by decide +kernel)

noncomputable def op16cf (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x16cf [0x48, 0x89, 0xC8]
    (mov_r64_r64_effect_step 0x1000016cf 0x48 0xc8 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000016cf 0x48 0xc8 (by decide) (by decide))

theorem pinned16cf (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op16cf wide).off (op16cf wide).raw := by
  change Slice image 0x16cf [0x48, 0x89, 0xC8]
  exact sectionAt (by decide +kernel)

noncomputable def op16d2 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x16d2 [0x48, 0xF7, 0xE2]
    (mul_r64_effect_step 0x1000016d2 0x48 0xe2 (by decide) (by decide) (by decide))
    (mul_r64_effect_exact 0x1000016d2 0x48 0xe2 (by decide) (by decide) (by decide))

theorem pinned16d2 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op16d2 wide).off (op16d2 wide).raw := by
  change Slice image 0x16d2 [0x48, 0xF7, 0xE2]
  exact sectionAt (by decide +kernel)

noncomputable def op16d5 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x16d5 [0x48, 0xC1, 0xEA, 0x12]
    (shr_r64_imm8_effect_step 0x1000016d5 0x48 0xea 0x12 (by decide) (by decide) (by decide))
    (shr_r64_imm8_effect_exact 0x1000016d5 0x48 0xea 0x12 (by decide) (by decide) (by decide))

theorem pinned16d5 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op16d5 wide).off (op16d5 wide).raw := by
  change Slice image 0x16d5 [0x48, 0xC1, 0xEA, 0x12]
  exact sectionAt (by decide +kernel)

noncomputable def op16d9 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x16d9 [0x4C, 0x89, 0xF7]
    (mov_r64_r64_effect_step 0x1000016d9 0x4c 0xf7 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000016d9 0x4c 0xf7 (by decide) (by decide))

theorem pinned16d9 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op16d9 wide).off (op16d9 wide).raw := by
  change Slice image 0x16d9 [0x4C, 0x89, 0xF7]
  exact sectionAt (by decide +kernel)

noncomputable def op16dc (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x16dc [0x48, 0x89, 0xDE]
    (mov_r64_r64_effect_step 0x1000016dc 0x48 0xde (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000016dc 0x48 0xde (by decide) (by decide))

theorem pinned16dc (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op16dc wide).off (op16dc wide).raw := by
  change Slice image 0x16dc [0x48, 0x89, 0xDE]
  exact sectionAt (by decide +kernel)

noncomputable def op16df [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x16df [0xE8, 0xF8, 0xF6, 0xFF, 0xFF]
    (call_rel32_effect_step_data 0x1000016df 0xfffff6f8 (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x1000016df 0xfffff6f8 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned16df [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op16df wide).off (op16df wide).raw := by
  change Slice image 0x16df [0xE8, 0xF8, 0xF6, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op16e4 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x16e4 [0x48, 0x89, 0xC1]
    (mov_r64_r64_effect_step 0x1000016e4 0x48 0xc1 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000016e4 0x48 0xc1 (by decide) (by decide))

theorem pinned16e4 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op16e4 wide).off (op16e4 wide).raw := by
  change Slice image 0x16e4 [0x48, 0x89, 0xC1]
  exact sectionAt (by decide +kernel)

noncomputable def op16e7 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x16e7 [0x48, 0x39, 0xD8]
    (cmp_r64_r64_effect_step 0x1000016e7 0x48 0xd8 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x1000016e7 0x48 0xd8 (by decide) (by decide))

theorem pinned16e7 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op16e7 wide).off (op16e7 wide).raw := by
  change Slice image 0x16e7 [0x48, 0x39, 0xD8]
  exact sectionAt (by decide +kernel)

noncomputable def op16ea (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x16ea [0xBA, 0x00, 0x98, 0xFF, 0xFF]
    (mov_r32_imm32_effect_step 0x1000016ea 0xba (by decide) 0xffff9800)
    (mov_r32_imm32_effect_exact 0x1000016ea 0xba (by decide) 0xffff9800)

theorem pinned16ea (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op16ea wide).off (op16ea wide).raw := by
  change Slice image 0x16ea [0xBA, 0x00, 0x98, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op16ef (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x16ef [0x0F, 0x47, 0xC2]
    (StepEffect.atFlags fun c => (cmov_r32_r32_effect_step 0x1000016ef 7 0xc2 (by decide) c))
    (StepExact.atFlags fun c => (cmov_r32_r32_effect_exact 0x1000016ef 7 0xc2 (by decide) c))

theorem pinned16ef (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op16ef wide).off (op16ef wide).raw := by
  change Slice image 0x16ef [0x0F, 0x47, 0xC2]
  exact sectionAt (by decide +kernel)

noncomputable def op16f2 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x16f2 [0x48, 0x85, 0xC9]
    (test_r64_r64_effect_step 0x1000016f2 0x48 0xc9 (by decide) (by decide))
    (test_r64_r64_effect_exact 0x1000016f2 0x48 0xc9 (by decide) (by decide))

theorem pinned16f2 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op16f2 wide).off (op16f2 wide).raw := by
  change Slice image 0x16f2 [0x48, 0x85, 0xC9]
  exact sectionAt (by decide +kernel)

noncomputable def op16f5 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x16f5 [0x0F, 0x48, 0xC2]
    (StepEffect.atFlags fun c => (cmov_r32_r32_effect_step 0x1000016f5 8 0xc2 (by decide) c))
    (StepExact.atFlags fun c => (cmov_r32_r32_effect_exact 0x1000016f5 8 0xc2 (by decide) c))

theorem pinned16f5 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op16f5 wide).off (op16f5 wide).raw := by
  change Slice image 0x16f5 [0x0F, 0x48, 0xC2]
  exact sectionAt (by decide +kernel)

noncomputable def op16f8 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x16f8 [0x5B]
    (pop_r64_effect_step_data 0x1000016f8 0x5b (by decide) (by decide))
    (pop_r64_effect_exact_data 0x1000016f8 0x5b (by decide))

theorem pinned16f8 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op16f8 wide).off (op16f8 wide).raw := by
  change Slice image 0x16f8 [0x5B]
  exact sectionAt (by decide +kernel)

noncomputable def op16f9 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x16f9 [0x41, 0x5E]
    (pop_r64_rex_effect_step_data 0x1000016f9 0x41 0x5e (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x1000016f9 0x41 0x5e (by decide) (by decide))

theorem pinned16f9 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op16f9 wide).off (op16f9 wide).raw := by
  change Slice image 0x16f9 [0x41, 0x5E]
  exact sectionAt (by decide +kernel)

noncomputable def op16fb [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x16fb [0x5D]
    (pop_r64_effect_step_data 0x1000016fb 0x5d (by decide) (by decide))
    (pop_r64_effect_exact_data 0x1000016fb 0x5d (by decide))

theorem pinned16fb [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op16fb wide).off (op16fb wide).raw := by
  change Slice image 0x16fb [0x5D]
  exact sectionAt (by decide +kernel)

noncomputable def op16fc [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x16fc [0xC3]
    (ret_effect_step_data 0x1000016fc)
    (ret_effect_exact_data 0x1000016fc)

theorem pinned16fc [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op16fc wide).off (op16fc wide).raw := by
  change Slice image 0x16fc [0xC3]
  exact sectionAt (by decide +kernel)

noncomputable def op16fd [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x16fd [0x55]
    (push_r64_effect_step_data 0x1000016fd 0x55 (by decide))
    (push_r64_effect_exact_data 0x1000016fd 0x55 (by decide))

theorem pinned16fd [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op16fd wide).off (op16fd wide).raw := by
  change Slice image 0x16fd [0x55]
  exact sectionAt (by decide +kernel)

noncomputable def op16fe (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x16fe [0x48, 0x89, 0xE5]
    (mov_r64_r64_effect_step 0x1000016fe 0x48 0xe5 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000016fe 0x48 0xe5 (by decide) (by decide))

theorem pinned16fe (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op16fe wide).off (op16fe wide).raw := by
  change Slice image 0x16fe [0x48, 0x89, 0xE5]
  exact sectionAt (by decide +kernel)

noncomputable def op1701 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1701 [0x41, 0x57]
    (push_r64_rex_effect_step_data 0x100001701 0x41 0x57 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x100001701 0x41 0x57 (by decide) (by decide))

theorem pinned1701 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1701 wide).off (op1701 wide).raw := by
  change Slice image 0x1701 [0x41, 0x57]
  exact sectionAt (by decide +kernel)

noncomputable def op1703 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1703 [0x41, 0x56]
    (push_r64_rex_effect_step_data 0x100001703 0x41 0x56 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x100001703 0x41 0x56 (by decide) (by decide))

theorem pinned1703 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1703 wide).off (op1703 wide).raw := by
  change Slice image 0x1703 [0x41, 0x56]
  exact sectionAt (by decide +kernel)

noncomputable def op1705 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1705 [0x41, 0x55]
    (push_r64_rex_effect_step_data 0x100001705 0x41 0x55 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x100001705 0x41 0x55 (by decide) (by decide))

theorem pinned1705 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1705 wide).off (op1705 wide).raw := by
  change Slice image 0x1705 [0x41, 0x55]
  exact sectionAt (by decide +kernel)

noncomputable def op1707 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1707 [0x41, 0x54]
    (push_r64_rex_effect_step_data 0x100001707 0x41 0x54 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x100001707 0x41 0x54 (by decide) (by decide))

theorem pinned1707 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1707 wide).off (op1707 wide).raw := by
  change Slice image 0x1707 [0x41, 0x54]
  exact sectionAt (by decide +kernel)

noncomputable def op1709 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1709 [0x53]
    (push_r64_effect_step_data 0x100001709 0x53 (by decide))
    (push_r64_effect_exact_data 0x100001709 0x53 (by decide))

theorem pinned1709 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1709 wide).off (op1709 wide).raw := by
  change Slice image 0x1709 [0x53]
  exact sectionAt (by decide +kernel)

noncomputable def op170a [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x170a [0x50]
    (push_r64_effect_step_data 0x10000170a 0x50 (by decide))
    (push_r64_effect_exact_data 0x10000170a 0x50 (by decide))

theorem pinned170a [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op170a wide).off (op170a wide).raw := by
  change Slice image 0x170a [0x50]
  exact sectionAt (by decide +kernel)

noncomputable def op170b (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x170b [0x31, 0xDB]
    (xor_r32_r32_effect_step 0x10000170b 0xdb (by decide))
    (xor_r32_r32_effect_exact 0x10000170b 0xdb (by decide))

theorem pinned170b (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op170b wide).off (op170b wide).raw := by
  change Slice image 0x170b [0x31, 0xDB]
  exact sectionAt (by decide +kernel)

noncomputable def op170d [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x170d [0x80, 0x3D, 0x14, 0xEA, 0x05, 0x00, 0x01]
    (cmp_m8_imm8_effect_step_data 0x10000170d (.rip 0x5ea14) (by decide) (by decide) (by decide) 0x1)
    (cmp_m8_imm8_effect_exact_data 0x10000170d (.rip 0x5ea14) (by decide) (by decide) (by decide) 0x1)

theorem pinned170d [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op170d wide).off (op170d wide).raw := by
  change Slice image 0x170d [0x80, 0x3D, 0x14, 0xEA, 0x05, 0x00, 0x01]
  exact sectionAt (by decide +kernel)

noncomputable def op1714 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1714 [0x75, 0x66]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001714)
      (jcc_rel8_effect_step 0x100001714 5 0x66) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001714)
      (jcc_rel8_effect_exact 0x100001714 5 0x66) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned1714 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1714 wide).off (op1714 wide).raw := by
  change Slice image 0x1714 [0x75, 0x66]
  exact sectionAt (by decide +kernel)

noncomputable def op1716 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1716 [0x49, 0x89, 0xF6]
    (mov_r64_r64_effect_step 0x100001716 0x49 0xf6 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001716 0x49 0xf6 (by decide) (by decide))

theorem pinned1716 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1716 wide).off (op1716 wide).raw := by
  change Slice image 0x1716 [0x49, 0x89, 0xF6]
  exact sectionAt (by decide +kernel)

noncomputable def op1719 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1719 [0x48, 0x85, 0xF6]
    (test_r64_r64_effect_step 0x100001719 0x48 0xf6 (by decide) (by decide))
    (test_r64_r64_effect_exact 0x100001719 0x48 0xf6 (by decide) (by decide))

theorem pinned1719 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1719 wide).off (op1719 wide).raw := by
  change Slice image 0x1719 [0x48, 0x85, 0xF6]
  exact sectionAt (by decide +kernel)

noncomputable def op171c [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x171c [0x74, 0x59]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000171c)
      (jcc_rel8_effect_step 0x10000171c 4 0x59) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000171c)
      (jcc_rel8_effect_exact 0x10000171c 4 0x59) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned171c [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op171c wide).off (op171c wide).raw := by
  change Slice image 0x171c [0x74, 0x59]
  exact sectionAt (by decide +kernel)

noncomputable def op171e (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x171e [0x49, 0x89, 0xFF]
    (mov_r64_r64_effect_step 0x10000171e 0x49 0xff (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x10000171e 0x49 0xff (by decide) (by decide))

theorem pinned171e (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op171e wide).off (op171e wide).raw := by
  change Slice image 0x171e [0x49, 0x89, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op1721 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1721 [0x4C, 0x8D, 0x25, 0x08, 0xEA, 0x15, 0x00]
    (lea_r64_effect_step 0x100001721 0x4c (by decide) 4 (.rip 0x15ea08) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001721 0x4c (by decide) 4 (.rip 0x15ea08) (by decide) (by decide) (by decide))

theorem pinned1721 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1721 wide).off (op1721 wide).raw := by
  change Slice image 0x1721 [0x4C, 0x8D, 0x25, 0x08, 0xEA, 0x15, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1728 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1728 [0xE8, 0x37, 0xEA, 0xFF, 0xFF]
    (call_rel32_effect_step_data 0x100001728 0xffffea37 (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x100001728 0xffffea37 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned1728 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1728 wide).off (op1728 wide).raw := by
  change Slice image 0x1728 [0xE8, 0x37, 0xEA, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op172d (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x172d [0x48, 0x85, 0xC0]
    (test_r64_r64_effect_step 0x10000172d 0x48 0xc0 (by decide) (by decide))
    (test_r64_r64_effect_exact 0x10000172d 0x48 0xc0 (by decide) (by decide))

theorem pinned172d (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op172d wide).off (op172d wide).raw := by
  change Slice image 0x172d [0x48, 0x85, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op1730 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1730 [0x74, 0x4A]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001730)
      (jcc_rel8_effect_step 0x100001730 4 0x4a) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001730)
      (jcc_rel8_effect_exact 0x100001730 4 0x4a) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned1730 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1730 wide).off (op1730 wide).raw := by
  change Slice image 0x1730 [0x74, 0x4A]
  exact sectionAt (by decide +kernel)

noncomputable def op1732 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1732 [0x48, 0x3B, 0x05, 0xDF, 0xE9, 0x05, 0x00]
    (cmp_r64_m64_effect_step_data 0x100001732 0x48 (by decide) 0 (.rip 0x5e9df) (by decide) (by decide) (by decide))
    (cmp_r64_m64_effect_exact_data 0x100001732 0x48 (by decide) 0 (.rip 0x5e9df) (by decide) (by decide) (by decide))

theorem pinned1732 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1732 wide).off (op1732 wide).raw := by
  change Slice image 0x1732 [0x48, 0x3B, 0x05, 0xDF, 0xE9, 0x05, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1739 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1739 [0x73, 0x41]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001739)
      (jcc_rel8_effect_step 0x100001739 3 0x41) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001739)
      (jcc_rel8_effect_exact 0x100001739 3 0x41) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned1739 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1739 wide).off (op1739 wide).raw := by
  change Slice image 0x1739 [0x73, 0x41]
  exact sectionAt (by decide +kernel)

noncomputable def op173b [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x173b [0x48, 0x3B, 0x05, 0xDE, 0xE9, 0x05, 0x00]
    (cmp_r64_m64_effect_step_data 0x10000173b 0x48 (by decide) 0 (.rip 0x5e9de) (by decide) (by decide) (by decide))
    (cmp_r64_m64_effect_exact_data 0x10000173b 0x48 (by decide) 0 (.rip 0x5e9de) (by decide) (by decide) (by decide))

theorem pinned173b [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op173b wide).off (op173b wide).raw := by
  change Slice image 0x173b [0x48, 0x3B, 0x05, 0xDE, 0xE9, 0x05, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1742 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1742 [0x73, 0x38]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001742)
      (jcc_rel8_effect_step 0x100001742 3 0x38) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001742)
      (jcc_rel8_effect_exact 0x100001742 3 0x38) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned1742 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1742 wide).off (op1742 wide).raw := by
  change Slice image 0x1742 [0x73, 0x38]
  exact sectionAt (by decide +kernel)

noncomputable def op1744 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1744 [0xB8, 0x00, 0x40, 0x00, 0x00]
    (mov_r32_imm32_effect_step 0x100001744 0xb8 (by decide) 0x4000)
    (mov_r32_imm32_effect_exact 0x100001744 0xb8 (by decide) 0x4000)

theorem pinned1744 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1744 wide).off (op1744 wide).raw := by
  change Slice image 0x1744 [0xB8, 0x00, 0x40, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1749 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1749 [0x49, 0x39, 0xC6]
    (cmp_r64_r64_effect_step 0x100001749 0x49 0xc6 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x100001749 0x49 0xc6 (by decide) (by decide))

theorem pinned1749 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1749 wide).off (op1749 wide).raw := by
  change Slice image 0x1749 [0x49, 0x39, 0xC6]
  exact sectionAt (by decide +kernel)

noncomputable def op174c (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x174c [0x41, 0xBD, 0x00, 0x40, 0x00, 0x00]
    (mov_r32_imm32_rex_effect_step 0x10000174c 0x41 0xbd (by decide) (by decide) 0x4000)
    (mov_r32_imm32_rex_effect_exact 0x10000174c 0x41 0xbd (by decide) (by decide) 0x4000)

theorem pinned174c (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op174c wide).off (op174c wide).raw := by
  change Slice image 0x174c [0x41, 0xBD, 0x00, 0x40, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1752 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1752 [0x4D, 0x0F, 0x42, 0xEE]
    (StepEffect.atFlags fun c => (cmov_r64_r64_effect_step 0x100001752 2 0x4d (by decide) 0xee (by decide) c))
    (StepExact.atFlags fun c => (cmov_r64_r64_effect_exact 0x100001752 2 0x4d (by decide) 0xee (by decide) c))

theorem pinned1752 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1752 wide).off (op1752 wide).raw := by
  change Slice image 0x1752 [0x4D, 0x0F, 0x42, 0xEE]
  exact sectionAt (by decide +kernel)

noncomputable def op1756 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1756 [0x4C, 0x89, 0xE7]
    (mov_r64_r64_effect_step 0x100001756 0x4c 0xe7 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001756 0x4c 0xe7 (by decide) (by decide))

theorem pinned1756 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1756 wide).off (op1756 wide).raw := by
  change Slice image 0x1756 [0x4C, 0x89, 0xE7]
  exact sectionAt (by decide +kernel)

noncomputable def op1759 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1759 [0x4C, 0x89, 0xFE]
    (mov_r64_r64_effect_step 0x100001759 0x4c 0xfe (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001759 0x4c 0xfe (by decide) (by decide))

theorem pinned1759 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1759 wide).off (op1759 wide).raw := by
  change Slice image 0x1759 [0x4C, 0x89, 0xFE]
  exact sectionAt (by decide +kernel)

noncomputable def op175c (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x175c [0x4C, 0x89, 0xEA]
    (mov_r64_r64_effect_step 0x10000175c 0x4c 0xea (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x10000175c 0x4c 0xea (by decide) (by decide))

theorem pinned175c (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op175c wide).off (op175c wide).raw := by
  change Slice image 0x175c [0x4C, 0x89, 0xEA]
  exact sectionAt (by decide +kernel)

noncomputable def op175f [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x175f [0xE8, 0xA5, 0xCB, 0x01, 0x00]
    (call_rel32_effect_step_data 0x10000175f 0x1cba5 (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x10000175f 0x1cba5 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned175f [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op175f wide).off (op175f wide).raw := by
  change Slice image 0x175f [0xE8, 0xA5, 0xCB, 0x01, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1764 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1764 [0x85, 0xC0]
    (test_r32_r32_effect_step 0x100001764 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x100001764 0xc0 (by decide))

theorem pinned1764 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1764 wide).off (op1764 wide).raw := by
  change Slice image 0x1764 [0x85, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op1766 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1766 [0x7E, 0x14]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001766)
      (jcc_rel8_effect_step 0x100001766 14 0x14) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001766)
      (jcc_rel8_effect_exact 0x100001766 14 0x14) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned1766 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1766 wide).off (op1766 wide).raw := by
  change Slice image 0x1766 [0x7E, 0x14]
  exact sectionAt (by decide +kernel)

noncomputable def op1768 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1768 [0x89, 0xC0]
    (mov_r32_r32_effect_step 0x100001768 0xc0 (by decide))
    (mov_r32_r32_effect_exact 0x100001768 0xc0 (by decide))

theorem pinned1768 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1768 wide).off (op1768 wide).raw := by
  change Slice image 0x1768 [0x89, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op176a (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x176a [0x49, 0x39, 0xC5]
    (cmp_r64_r64_effect_step 0x10000176a 0x49 0xc5 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x10000176a 0x49 0xc5 (by decide) (by decide))

theorem pinned176a (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op176a wide).off (op176a wide).raw := by
  change Slice image 0x176a [0x49, 0x39, 0xC5]
  exact sectionAt (by decide +kernel)

noncomputable def op176d [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x176d [0x72, 0x0D]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000176d)
      (jcc_rel8_effect_step 0x10000176d 2 0xd) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000176d)
      (jcc_rel8_effect_exact 0x10000176d 2 0xd) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned176d [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op176d wide).off (op176d wide).raw := by
  change Slice image 0x176d [0x72, 0x0D]
  exact sectionAt (by decide +kernel)

noncomputable def op176f (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x176f [0x49, 0x01, 0xC7]
    (add_r64_r64_effect_step 0x10000176f 0x49 0xc7 (by decide) (by decide))
    (add_r64_r64_effect_exact 0x10000176f 0x49 0xc7 (by decide) (by decide))

theorem pinned176f (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op176f wide).off (op176f wide).raw := by
  change Slice image 0x176f [0x49, 0x01, 0xC7]
  exact sectionAt (by decide +kernel)

noncomputable def op1772 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1772 [0x49, 0x29, 0xC6]
    (sub_r64_r64_effect_step 0x100001772 0x49 0xc6 (by decide) (by decide))
    (sub_r64_r64_effect_exact 0x100001772 0x49 0xc6 (by decide) (by decide))

theorem pinned1772 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1772 wide).off (op1772 wide).raw := by
  change Slice image 0x1772 [0x49, 0x29, 0xC6]
  exact sectionAt (by decide +kernel)

noncomputable def op1775 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1775 [0x75, 0xB1]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001775)
      (jcc_rel8_effect_step 0x100001775 5 0xb1) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001775)
      (jcc_rel8_effect_exact 0x100001775 5 0xb1) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned1775 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1775 wide).off (op1775 wide).raw := by
  change Slice image 0x1775 [0x75, 0xB1]
  exact sectionAt (by decide +kernel)

noncomputable def op1777 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1777 [0xBB, 0x01, 0x00, 0x00, 0x00]
    (mov_r32_imm32_effect_step 0x100001777 0xbb (by decide) 0x1)
    (mov_r32_imm32_effect_exact 0x100001777 0xbb (by decide) 0x1)

theorem pinned1777 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1777 wide).off (op1777 wide).raw := by
  change Slice image 0x1777 [0xBB, 0x01, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op177c (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x177c [0x89, 0xD8]
    (mov_r32_r32_effect_step 0x10000177c 0xd8 (by decide))
    (mov_r32_r32_effect_exact 0x10000177c 0xd8 (by decide))

theorem pinned177c (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op177c wide).off (op177c wide).raw := by
  change Slice image 0x177c [0x89, 0xD8]
  exact sectionAt (by decide +kernel)

noncomputable def op177e (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x177e [0x48, 0x83, 0xC4, 0x08]
    (add_r64_imm8_effect_step 0x10000177e 0x48 0xc4 0x8 (by decide) (by decide) (by decide))
    (add_r64_imm8_effect_exact 0x10000177e 0x48 0xc4 0x8 (by decide) (by decide) (by decide))

theorem pinned177e (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op177e wide).off (op177e wide).raw := by
  change Slice image 0x177e [0x48, 0x83, 0xC4, 0x08]
  exact sectionAt (by decide +kernel)

noncomputable def op1782 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1782 [0x5B]
    (pop_r64_effect_step_data 0x100001782 0x5b (by decide) (by decide))
    (pop_r64_effect_exact_data 0x100001782 0x5b (by decide))

theorem pinned1782 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1782 wide).off (op1782 wide).raw := by
  change Slice image 0x1782 [0x5B]
  exact sectionAt (by decide +kernel)

noncomputable def op1783 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1783 [0x41, 0x5C]
    (pop_r64_rex_effect_step_data 0x100001783 0x41 0x5c (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x100001783 0x41 0x5c (by decide) (by decide))

theorem pinned1783 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1783 wide).off (op1783 wide).raw := by
  change Slice image 0x1783 [0x41, 0x5C]
  exact sectionAt (by decide +kernel)

noncomputable def op1785 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1785 [0x41, 0x5D]
    (pop_r64_rex_effect_step_data 0x100001785 0x41 0x5d (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x100001785 0x41 0x5d (by decide) (by decide))

theorem pinned1785 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1785 wide).off (op1785 wide).raw := by
  change Slice image 0x1785 [0x41, 0x5D]
  exact sectionAt (by decide +kernel)

noncomputable def op1787 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1787 [0x41, 0x5E]
    (pop_r64_rex_effect_step_data 0x100001787 0x41 0x5e (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x100001787 0x41 0x5e (by decide) (by decide))

theorem pinned1787 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1787 wide).off (op1787 wide).raw := by
  change Slice image 0x1787 [0x41, 0x5E]
  exact sectionAt (by decide +kernel)

noncomputable def op1789 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1789 [0x41, 0x5F]
    (pop_r64_rex_effect_step_data 0x100001789 0x41 0x5f (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x100001789 0x41 0x5f (by decide) (by decide))

theorem pinned1789 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1789 wide).off (op1789 wide).raw := by
  change Slice image 0x1789 [0x41, 0x5F]
  exact sectionAt (by decide +kernel)

noncomputable def op178b [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x178b [0x5D]
    (pop_r64_effect_step_data 0x10000178b 0x5d (by decide) (by decide))
    (pop_r64_effect_exact_data 0x10000178b 0x5d (by decide))

theorem pinned178b [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op178b wide).off (op178b wide).raw := by
  change Slice image 0x178b [0x5D]
  exact sectionAt (by decide +kernel)

noncomputable def op178c [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x178c [0xC3]
    (ret_effect_step_data 0x10000178c)
    (ret_effect_exact_data 0x10000178c)

theorem pinned178c [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op178c wide).off (op178c wide).raw := by
  change Slice image 0x178c [0xC3]
  exact sectionAt (by decide +kernel)

noncomputable def op178d [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x178d [0x55]
    (push_r64_effect_step_data 0x10000178d 0x55 (by decide))
    (push_r64_effect_exact_data 0x10000178d 0x55 (by decide))

theorem pinned178d [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op178d wide).off (op178d wide).raw := by
  change Slice image 0x178d [0x55]
  exact sectionAt (by decide +kernel)

noncomputable def op178e (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x178e [0x48, 0x89, 0xE5]
    (mov_r64_r64_effect_step 0x10000178e 0x48 0xe5 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x10000178e 0x48 0xe5 (by decide) (by decide))

theorem pinned178e (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op178e wide).off (op178e wide).raw := by
  change Slice image 0x178e [0x48, 0x89, 0xE5]
  exact sectionAt (by decide +kernel)

noncomputable def op1791 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1791 [0x41, 0x57]
    (push_r64_rex_effect_step_data 0x100001791 0x41 0x57 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x100001791 0x41 0x57 (by decide) (by decide))

theorem pinned1791 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1791 wide).off (op1791 wide).raw := by
  change Slice image 0x1791 [0x41, 0x57]
  exact sectionAt (by decide +kernel)

noncomputable def op1793 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1793 [0x41, 0x56]
    (push_r64_rex_effect_step_data 0x100001793 0x41 0x56 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x100001793 0x41 0x56 (by decide) (by decide))

theorem pinned1793 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1793 wide).off (op1793 wide).raw := by
  change Slice image 0x1793 [0x41, 0x56]
  exact sectionAt (by decide +kernel)

noncomputable def op1795 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1795 [0x53]
    (push_r64_effect_step_data 0x100001795 0x53 (by decide))
    (push_r64_effect_exact_data 0x100001795 0x53 (by decide))

theorem pinned1795 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1795 wide).off (op1795 wide).raw := by
  change Slice image 0x1795 [0x53]
  exact sectionAt (by decide +kernel)

noncomputable def op1796 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1796 [0x50]
    (push_r64_effect_step_data 0x100001796 0x50 (by decide))
    (push_r64_effect_exact_data 0x100001796 0x50 (by decide))

theorem pinned1796 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1796 wide).off (op1796 wide).raw := by
  change Slice image 0x1796 [0x50]
  exact sectionAt (by decide +kernel)

noncomputable def op1797 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1797 [0xBB, 0xFF, 0xFF, 0xFF, 0xFF]
    (mov_r32_imm32_effect_step 0x100001797 0xbb (by decide) 0xffffffff)
    (mov_r32_imm32_effect_exact 0x100001797 0xbb (by decide) 0xffffffff)

theorem pinned1797 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1797 wide).off (op1797 wide).raw := by
  change Slice image 0x1797 [0xBB, 0xFF, 0xFF, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op179c [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x179c [0x80, 0x3D, 0x85, 0xE9, 0x05, 0x00, 0x01]
    (cmp_m8_imm8_effect_step_data 0x10000179c (.rip 0x5e985) (by decide) (by decide) (by decide) 0x1)
    (cmp_m8_imm8_effect_exact_data 0x10000179c (.rip 0x5e985) (by decide) (by decide) (by decide) 0x1)

theorem pinned179c [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op179c wide).off (op179c wide).raw := by
  change Slice image 0x179c [0x80, 0x3D, 0x85, 0xE9, 0x05, 0x00, 0x01]
  exact sectionAt (by decide +kernel)

noncomputable def op17a3 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x17a3 [0x75, 0x6D]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000017a3)
      (jcc_rel8_effect_step 0x1000017a3 5 0x6d) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000017a3)
      (jcc_rel8_effect_exact 0x1000017a3 5 0x6d) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned17a3 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op17a3 wide).off (op17a3 wide).raw := by
  change Slice image 0x17a3 [0x75, 0x6D]
  exact sectionAt (by decide +kernel)

noncomputable def op17a5 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x17a5 [0x49, 0x89, 0xF6]
    (mov_r64_r64_effect_step 0x1000017a5 0x49 0xf6 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000017a5 0x49 0xf6 (by decide) (by decide))

theorem pinned17a5 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op17a5 wide).off (op17a5 wide).raw := by
  change Slice image 0x17a5 [0x49, 0x89, 0xF6]
  exact sectionAt (by decide +kernel)

noncomputable def op17a8 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x17a8 [0x49, 0x89, 0xFF]
    (mov_r64_r64_effect_step 0x1000017a8 0x49 0xff (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000017a8 0x49 0xff (by decide) (by decide))

theorem pinned17a8 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op17a8 wide).off (op17a8 wide).raw := by
  change Slice image 0x17a8 [0x49, 0x89, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op17ab [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x17ab [0xE8, 0xB4, 0xE9, 0xFF, 0xFF]
    (call_rel32_effect_step_data 0x1000017ab 0xffffe9b4 (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x1000017ab 0xffffe9b4 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned17ab [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op17ab wide).off (op17ab wide).raw := by
  change Slice image 0x17ab [0xE8, 0xB4, 0xE9, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op17b0 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x17b0 [0x48, 0x85, 0xC0]
    (test_r64_r64_effect_step 0x1000017b0 0x48 0xc0 (by decide) (by decide))
    (test_r64_r64_effect_exact 0x1000017b0 0x48 0xc0 (by decide) (by decide))

theorem pinned17b0 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op17b0 wide).off (op17b0 wide).raw := by
  change Slice image 0x17b0 [0x48, 0x85, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op17b3 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x17b3 [0x74, 0x5D]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000017b3)
      (jcc_rel8_effect_step 0x1000017b3 4 0x5d) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000017b3)
      (jcc_rel8_effect_exact 0x1000017b3 4 0x5d) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned17b3 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op17b3 wide).off (op17b3 wide).raw := by
  change Slice image 0x17b3 [0x74, 0x5D]
  exact sectionAt (by decide +kernel)

noncomputable def op17b5 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x17b5 [0x48, 0x3B, 0x05, 0x5C, 0xE9, 0x05, 0x00]
    (cmp_r64_m64_effect_step_data 0x1000017b5 0x48 (by decide) 0 (.rip 0x5e95c) (by decide) (by decide) (by decide))
    (cmp_r64_m64_effect_exact_data 0x1000017b5 0x48 (by decide) 0 (.rip 0x5e95c) (by decide) (by decide) (by decide))

theorem pinned17b5 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op17b5 wide).off (op17b5 wide).raw := by
  change Slice image 0x17b5 [0x48, 0x3B, 0x05, 0x5C, 0xE9, 0x05, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op17bc [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x17bc [0x73, 0x54]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000017bc)
      (jcc_rel8_effect_step 0x1000017bc 3 0x54) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000017bc)
      (jcc_rel8_effect_exact 0x1000017bc 3 0x54) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned17bc [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op17bc wide).off (op17bc wide).raw := by
  change Slice image 0x17bc [0x73, 0x54]
  exact sectionAt (by decide +kernel)

noncomputable def op17be [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x17be [0x48, 0x3B, 0x05, 0x5B, 0xE9, 0x05, 0x00]
    (cmp_r64_m64_effect_step_data 0x1000017be 0x48 (by decide) 0 (.rip 0x5e95b) (by decide) (by decide) (by decide))
    (cmp_r64_m64_effect_exact_data 0x1000017be 0x48 (by decide) 0 (.rip 0x5e95b) (by decide) (by decide) (by decide))

theorem pinned17be [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op17be wide).off (op17be wide).raw := by
  change Slice image 0x17be [0x48, 0x3B, 0x05, 0x5B, 0xE9, 0x05, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op17c5 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x17c5 [0x73, 0x4B]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000017c5)
      (jcc_rel8_effect_step 0x1000017c5 3 0x4b) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000017c5)
      (jcc_rel8_effect_exact 0x1000017c5 3 0x4b) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned17c5 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op17c5 wide).off (op17c5 wide).raw := by
  change Slice image 0x17c5 [0x73, 0x4B]
  exact sectionAt (by decide +kernel)

noncomputable def op17c7 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x17c7 [0x48, 0x8D, 0x3D, 0x62, 0xE9, 0x15, 0x00]
    (lea_r64_effect_step 0x1000017c7 0x48 (by decide) 7 (.rip 0x15e962) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000017c7 0x48 (by decide) 7 (.rip 0x15e962) (by decide) (by decide) (by decide))

theorem pinned17c7 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op17c7 wide).off (op17c7 wide).raw := by
  change Slice image 0x17c7 [0x48, 0x8D, 0x3D, 0x62, 0xE9, 0x15, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op17ce (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x17ce [0x4C, 0x89, 0xFE]
    (mov_r64_r64_effect_step 0x1000017ce 0x4c 0xfe (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000017ce 0x4c 0xfe (by decide) (by decide))

theorem pinned17ce (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op17ce wide).off (op17ce wide).raw := by
  change Slice image 0x17ce [0x4C, 0x89, 0xFE]
  exact sectionAt (by decide +kernel)

noncomputable def op17d1 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x17d1 [0x4C, 0x89, 0xF2]
    (mov_r64_r64_effect_step 0x1000017d1 0x4c 0xf2 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000017d1 0x4c 0xf2 (by decide) (by decide))

theorem pinned17d1 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op17d1 wide).off (op17d1 wide).raw := by
  change Slice image 0x17d1 [0x4C, 0x89, 0xF2]
  exact sectionAt (by decide +kernel)

noncomputable def op17d4 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x17d4 [0xE8, 0x2C, 0xC9, 0x01, 0x00]
    (call_rel32_effect_step_data 0x1000017d4 0x1c92c (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x1000017d4 0x1c92c (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned17d4 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op17d4 wide).off (op17d4 wide).raw := by
  change Slice image 0x17d4 [0xE8, 0x2C, 0xC9, 0x01, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op17d9 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x17d9 [0x85, 0xC0]
    (test_r32_r32_effect_step 0x1000017d9 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x1000017d9 0xc0 (by decide))

theorem pinned17d9 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op17d9 wide).off (op17d9 wide).raw := by
  change Slice image 0x17d9 [0x85, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op17db [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x17db [0x7E, 0x35]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000017db)
      (jcc_rel8_effect_step 0x1000017db 14 0x35) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000017db)
      (jcc_rel8_effect_exact 0x1000017db 14 0x35) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned17db [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op17db wide).off (op17db wide).raw := by
  change Slice image 0x17db [0x7E, 0x35]
  exact sectionAt (by decide +kernel)

noncomputable def op17dd (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x17dd [0x41, 0x89, 0xC7]
    (mov_r32_r32_rex_effect_step 0x1000017dd 0x41 0xc7 (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x1000017dd 0x41 0xc7 (by decide) (by decide))

theorem pinned17dd (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op17dd wide).off (op17dd wide).raw := by
  change Slice image 0x17dd [0x41, 0x89, 0xC7]
  exact sectionAt (by decide +kernel)

noncomputable def op17e0 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x17e0 [0x89, 0xC0]
    (mov_r32_r32_effect_step 0x1000017e0 0xc0 (by decide))
    (mov_r32_r32_effect_exact 0x1000017e0 0xc0 (by decide))

theorem pinned17e0 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op17e0 wide).off (op17e0 wide).raw := by
  change Slice image 0x17e0 [0x89, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op17e2 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x17e2 [0x4C, 0x39, 0xF0]
    (cmp_r64_r64_effect_step 0x1000017e2 0x4c 0xf0 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x1000017e2 0x4c 0xf0 (by decide) (by decide))

theorem pinned17e2 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op17e2 wide).off (op17e2 wide).raw := by
  change Slice image 0x17e2 [0x4C, 0x39, 0xF0]
  exact sectionAt (by decide +kernel)

noncomputable def op17e5 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x17e5 [0x77, 0x2B]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000017e5)
      (jcc_rel8_effect_step 0x1000017e5 7 0x2b) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000017e5)
      (jcc_rel8_effect_exact 0x1000017e5 7 0x2b) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned17e5 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op17e5 wide).off (op17e5 wide).raw := by
  change Slice image 0x17e5 [0x77, 0x2B]
  exact sectionAt (by decide +kernel)

noncomputable def op17e7 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x17e7 [0xE8, 0x78, 0xE9, 0xFF, 0xFF]
    (call_rel32_effect_step_data 0x1000017e7 0xffffe978 (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x1000017e7 0xffffe978 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned17e7 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op17e7 wide).off (op17e7 wide).raw := by
  change Slice image 0x17e7 [0xE8, 0x78, 0xE9, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op17ec [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x17ec [0x48, 0x3B, 0x05, 0x2D, 0xE9, 0x05, 0x00]
    (cmp_r64_m64_effect_step_data 0x1000017ec 0x48 (by decide) 0 (.rip 0x5e92d) (by decide) (by decide) (by decide))
    (cmp_r64_m64_effect_exact_data 0x1000017ec 0x48 (by decide) 0 (.rip 0x5e92d) (by decide) (by decide) (by decide))

theorem pinned17ec [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op17ec wide).off (op17ec wide).raw := by
  change Slice image 0x17ec [0x48, 0x3B, 0x05, 0x2D, 0xE9, 0x05, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op17f3 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x17f3 [0xB9, 0xFF, 0xFF, 0xFF, 0xFF]
    (mov_r32_imm32_effect_step 0x1000017f3 0xb9 (by decide) 0xffffffff)
    (mov_r32_imm32_effect_exact 0x1000017f3 0xb9 (by decide) 0xffffffff)

theorem pinned17f3 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op17f3 wide).off (op17f3 wide).raw := by
  change Slice image 0x17f3 [0xB9, 0xFF, 0xFF, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op17f8 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x17f8 [0x44, 0x0F, 0x43, 0xF9]
    (StepEffect.atFlags fun c => (cmov_r32_r32_rex_effect_step 0x1000017f8 3 0x44 (by decide) 0xf9 (by decide) c))
    (StepExact.atFlags fun c => (cmov_r32_r32_rex_effect_exact 0x1000017f8 3 0x44 (by decide) 0xf9 (by decide) c))

theorem pinned17f8 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op17f8 wide).off (op17f8 wide).raw := by
  change Slice image 0x17f8 [0x44, 0x0F, 0x43, 0xF9]
  exact sectionAt (by decide +kernel)

noncomputable def op17fc [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x17fc [0x48, 0x3B, 0x05, 0x15, 0xE9, 0x05, 0x00]
    (cmp_r64_m64_effect_step_data 0x1000017fc 0x48 (by decide) 0 (.rip 0x5e915) (by decide) (by decide) (by decide))
    (cmp_r64_m64_effect_exact_data 0x1000017fc 0x48 (by decide) 0 (.rip 0x5e915) (by decide) (by decide) (by decide))

theorem pinned17fc [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op17fc wide).off (op17fc wide).raw := by
  change Slice image 0x17fc [0x48, 0x3B, 0x05, 0x15, 0xE9, 0x05, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1803 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1803 [0x44, 0x0F, 0x43, 0xF9]
    (StepEffect.atFlags fun c => (cmov_r32_r32_rex_effect_step 0x100001803 3 0x44 (by decide) 0xf9 (by decide) c))
    (StepExact.atFlags fun c => (cmov_r32_r32_rex_effect_exact 0x100001803 3 0x44 (by decide) 0xf9 (by decide) c))

theorem pinned1803 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1803 wide).off (op1803 wide).raw := by
  change Slice image 0x1803 [0x44, 0x0F, 0x43, 0xF9]
  exact sectionAt (by decide +kernel)

noncomputable def op1807 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1807 [0x31, 0xDB]
    (xor_r32_r32_effect_step 0x100001807 0xdb (by decide))
    (xor_r32_r32_effect_exact 0x100001807 0xdb (by decide))

theorem pinned1807 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1807 wide).off (op1807 wide).raw := by
  change Slice image 0x1807 [0x31, 0xDB]
  exact sectionAt (by decide +kernel)

noncomputable def op1809 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1809 [0x48, 0x83, 0xF8, 0x01]
    (cmp_r64_imm8_effect_step 0x100001809 0x48 0xf8 0x1 (by decide) (by decide) (by decide))
    (cmp_r64_imm8_effect_exact 0x100001809 0x48 0xf8 0x1 (by decide) (by decide) (by decide))

theorem pinned1809 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1809 wide).off (op1809 wide).raw := by
  change Slice image 0x1809 [0x48, 0x83, 0xF8, 0x01]
  exact sectionAt (by decide +kernel)

noncomputable def op180d (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x180d [0x19, 0xDB]
    (StepEffect.atFlags fun c => (sbb_r32_r32_effect_step 0x10000180d 0xdb c (by decide)))
    (StepExact.atFlags fun c => (sbb_r32_r32_effect_exact 0x10000180d 0xdb c (by decide)))

theorem pinned180d (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op180d wide).off (op180d wide).raw := by
  change Slice image 0x180d [0x19, 0xDB]
  exact sectionAt (by decide +kernel)

noncomputable def op180f (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x180f [0x44, 0x09, 0xFB]
    (or_r32_r32_rex_effect_step 0x10000180f 0x44 0xfb (by decide) (by decide))
    (or_r32_r32_rex_effect_exact 0x10000180f 0x44 0xfb (by decide) (by decide))

theorem pinned180f (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op180f wide).off (op180f wide).raw := by
  change Slice image 0x180f [0x44, 0x09, 0xFB]
  exact sectionAt (by decide +kernel)

noncomputable def op1812 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1812 [0x89, 0xD8]
    (mov_r32_r32_effect_step 0x100001812 0xd8 (by decide))
    (mov_r32_r32_effect_exact 0x100001812 0xd8 (by decide))

theorem pinned1812 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1812 wide).off (op1812 wide).raw := by
  change Slice image 0x1812 [0x89, 0xD8]
  exact sectionAt (by decide +kernel)

noncomputable def op1814 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1814 [0x48, 0x83, 0xC4, 0x08]
    (add_r64_imm8_effect_step 0x100001814 0x48 0xc4 0x8 (by decide) (by decide) (by decide))
    (add_r64_imm8_effect_exact 0x100001814 0x48 0xc4 0x8 (by decide) (by decide) (by decide))

theorem pinned1814 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1814 wide).off (op1814 wide).raw := by
  change Slice image 0x1814 [0x48, 0x83, 0xC4, 0x08]
  exact sectionAt (by decide +kernel)

noncomputable def op1818 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1818 [0x5B]
    (pop_r64_effect_step_data 0x100001818 0x5b (by decide) (by decide))
    (pop_r64_effect_exact_data 0x100001818 0x5b (by decide))

theorem pinned1818 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1818 wide).off (op1818 wide).raw := by
  change Slice image 0x1818 [0x5B]
  exact sectionAt (by decide +kernel)

noncomputable def op1819 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1819 [0x41, 0x5E]
    (pop_r64_rex_effect_step_data 0x100001819 0x41 0x5e (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x100001819 0x41 0x5e (by decide) (by decide))

theorem pinned1819 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1819 wide).off (op1819 wide).raw := by
  change Slice image 0x1819 [0x41, 0x5E]
  exact sectionAt (by decide +kernel)

noncomputable def op181b [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x181b [0x41, 0x5F]
    (pop_r64_rex_effect_step_data 0x10000181b 0x41 0x5f (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x10000181b 0x41 0x5f (by decide) (by decide))

theorem pinned181b [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op181b wide).off (op181b wide).raw := by
  change Slice image 0x181b [0x41, 0x5F]
  exact sectionAt (by decide +kernel)

noncomputable def op181d [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x181d [0x5D]
    (pop_r64_effect_step_data 0x10000181d 0x5d (by decide) (by decide))
    (pop_r64_effect_exact_data 0x10000181d 0x5d (by decide))

theorem pinned181d [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op181d wide).off (op181d wide).raw := by
  change Slice image 0x181d [0x5D]
  exact sectionAt (by decide +kernel)

noncomputable def op181e [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x181e [0xC3]
    (ret_effect_step_data 0x10000181e)
    (ret_effect_exact_data 0x10000181e)

theorem pinned181e [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op181e wide).off (op181e wide).raw := by
  change Slice image 0x181e [0xC3]
  exact sectionAt (by decide +kernel)

noncomputable def op181f [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x181f [0x80, 0x3D, 0x06, 0xE9, 0x05, 0x00, 0x01]
    (cmp_m8_imm8_effect_step_data 0x10000181f (.rip 0x5e906) (by decide) (by decide) (by decide) 0x1)
    (cmp_m8_imm8_effect_exact_data 0x10000181f (.rip 0x5e906) (by decide) (by decide) (by decide) 0x1)

theorem pinned181f [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op181f wide).off (op181f wide).raw := by
  change Slice image 0x181f [0x80, 0x3D, 0x06, 0xE9, 0x05, 0x00, 0x01]
  exact sectionAt (by decide +kernel)

noncomputable def op1826 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1826 [0x0F, 0x85, 0x9F, 0x00, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001826)
      (jcc_rel32_effect_step 0x100001826 5 0x9f) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001826)
      (jcc_rel32_effect_exact 0x100001826 5 0x9f) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned1826 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1826 wide).off (op1826 wide).raw := by
  change Slice image 0x1826 [0x0F, 0x85, 0x9F, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op182c [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x182c [0x55]
    (push_r64_effect_step_data 0x10000182c 0x55 (by decide))
    (push_r64_effect_exact_data 0x10000182c 0x55 (by decide))

theorem pinned182c [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op182c wide).off (op182c wide).raw := by
  change Slice image 0x182c [0x55]
  exact sectionAt (by decide +kernel)

noncomputable def op182d (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x182d [0x48, 0x89, 0xE5]
    (mov_r64_r64_effect_step 0x10000182d 0x48 0xe5 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x10000182d 0x48 0xe5 (by decide) (by decide))

theorem pinned182d (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op182d wide).off (op182d wide).raw := by
  change Slice image 0x182d [0x48, 0x89, 0xE5]
  exact sectionAt (by decide +kernel)

noncomputable def op1830 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1830 [0x53]
    (push_r64_effect_step_data 0x100001830 0x53 (by decide))
    (push_r64_effect_exact_data 0x100001830 0x53 (by decide))

theorem pinned1830 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1830 wide).off (op1830 wide).raw := by
  change Slice image 0x1830 [0x53]
  exact sectionAt (by decide +kernel)

noncomputable def op1831 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1831 [0x50]
    (push_r64_effect_step_data 0x100001831 0x50 (by decide))
    (push_r64_effect_exact_data 0x100001831 0x50 (by decide))

theorem pinned1831 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1831 wide).off (op1831 wide).raw := by
  change Slice image 0x1831 [0x50]
  exact sectionAt (by decide +kernel)

noncomputable def op1832 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1832 [0x80, 0x3D, 0xEF, 0xE8, 0x05, 0x00, 0x01]
    (cmp_m8_imm8_effect_step_data 0x100001832 (.rip 0x5e8ef) (by decide) (by decide) (by decide) 0x1)
    (cmp_m8_imm8_effect_exact_data 0x100001832 (.rip 0x5e8ef) (by decide) (by decide) (by decide) 0x1)

theorem pinned1832 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1832 wide).off (op1832 wide).raw := by
  change Slice image 0x1832 [0x80, 0x3D, 0xEF, 0xE8, 0x05, 0x00, 0x01]
  exact sectionAt (by decide +kernel)

noncomputable def op1839 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1839 [0x75, 0x28]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001839)
      (jcc_rel8_effect_step 0x100001839 5 0x28) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001839)
      (jcc_rel8_effect_exact 0x100001839 5 0x28) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned1839 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1839 wide).off (op1839 wide).raw := by
  change Slice image 0x1839 [0x75, 0x28]
  exact sectionAt (by decide +kernel)

noncomputable def op183b [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x183b [0xE8, 0x24, 0xE9, 0xFF, 0xFF]
    (call_rel32_effect_step_data 0x10000183b 0xffffe924 (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x10000183b 0xffffe924 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned183b [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op183b wide).off (op183b wide).raw := by
  change Slice image 0x183b [0xE8, 0x24, 0xE9, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op1840 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1840 [0x48, 0x85, 0xC0]
    (test_r64_r64_effect_step 0x100001840 0x48 0xc0 (by decide) (by decide))
    (test_r64_r64_effect_exact 0x100001840 0x48 0xc0 (by decide) (by decide))

theorem pinned1840 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1840 wide).off (op1840 wide).raw := by
  change Slice image 0x1840 [0x48, 0x85, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op1843 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1843 [0x74, 0x1E]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001843)
      (jcc_rel8_effect_step 0x100001843 4 0x1e) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001843)
      (jcc_rel8_effect_exact 0x100001843 4 0x1e) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned1843 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1843 wide).off (op1843 wide).raw := by
  change Slice image 0x1843 [0x74, 0x1E]
  exact sectionAt (by decide +kernel)

noncomputable def op1845 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1845 [0x48, 0x3B, 0x05, 0xCC, 0xE8, 0x05, 0x00]
    (cmp_r64_m64_effect_step_data 0x100001845 0x48 (by decide) 0 (.rip 0x5e8cc) (by decide) (by decide) (by decide))
    (cmp_r64_m64_effect_exact_data 0x100001845 0x48 (by decide) 0 (.rip 0x5e8cc) (by decide) (by decide) (by decide))

theorem pinned1845 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1845 wide).off (op1845 wide).raw := by
  change Slice image 0x1845 [0x48, 0x3B, 0x05, 0xCC, 0xE8, 0x05, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op184c [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x184c [0x73, 0x15]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000184c)
      (jcc_rel8_effect_step 0x10000184c 3 0x15) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000184c)
      (jcc_rel8_effect_exact 0x10000184c 3 0x15) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned184c [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op184c wide).off (op184c wide).raw := by
  change Slice image 0x184c [0x73, 0x15]
  exact sectionAt (by decide +kernel)

noncomputable def op184e [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x184e [0x48, 0x3B, 0x05, 0xCB, 0xE8, 0x05, 0x00]
    (cmp_r64_m64_effect_step_data 0x10000184e 0x48 (by decide) 0 (.rip 0x5e8cb) (by decide) (by decide) (by decide))
    (cmp_r64_m64_effect_exact_data 0x10000184e 0x48 (by decide) 0 (.rip 0x5e8cb) (by decide) (by decide) (by decide))

theorem pinned184e [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op184e wide).off (op184e wide).raw := by
  change Slice image 0x184e [0x48, 0x3B, 0x05, 0xCB, 0xE8, 0x05, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1855 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1855 [0x73, 0x0C]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001855)
      (jcc_rel8_effect_step 0x100001855 3 0xc) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001855)
      (jcc_rel8_effect_exact 0x100001855 3 0xc) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned1855 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1855 wide).off (op1855 wide).raw := by
  change Slice image 0x1855 [0x73, 0x0C]
  exact sectionAt (by decide +kernel)

noncomputable def op1857 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1857 [0x48, 0x8D, 0x3D, 0xD2, 0xE8, 0x15, 0x00]
    (lea_r64_effect_step 0x100001857 0x48 (by decide) 7 (.rip 0x15e8d2) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001857 0x48 (by decide) 7 (.rip 0x15e8d2) (by decide) (by decide) (by decide))

theorem pinned1857 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1857 wide).off (op1857 wide).raw := by
  change Slice image 0x1857 [0x48, 0x8D, 0x3D, 0xD2, 0xE8, 0x15, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op185e [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x185e [0xE8, 0x50, 0xCB, 0x01, 0x00]
    (call_rel32_effect_step_data 0x10000185e 0x1cb50 (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x10000185e 0x1cb50 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned185e [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op185e wide).off (op185e wide).raw := by
  change Slice image 0x185e [0xE8, 0x50, 0xCB, 0x01, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1863 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1863 [0xC6, 0x05, 0xBE, 0xE8, 0x05, 0x00, 0x00]
    (mov_m8_imm8_effect_step_data 0x100001863 (.rip 0x5e8be) (by decide) (by decide) (by decide) 0x0)
    (mov_m8_imm8_effect_exact_data 0x100001863 (.rip 0x5e8be) (by decide) (by decide) (by decide) 0x0)

theorem pinned1863 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1863 wide).off (op1863 wide).raw := by
  change Slice image 0x1863 [0xC6, 0x05, 0xBE, 0xE8, 0x05, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op186a [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x186a [0x80, 0x3D, 0x07, 0xEE, 0x15, 0x00, 0x01]
    (cmp_m8_imm8_effect_step_data 0x10000186a (.rip 0x15ee07) (by decide) (by decide) (by decide) 0x1)
    (cmp_m8_imm8_effect_exact_data 0x10000186a (.rip 0x15ee07) (by decide) (by decide) (by decide) 0x1)

theorem pinned186a [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op186a wide).off (op186a wide).raw := by
  change Slice image 0x186a [0x80, 0x3D, 0x07, 0xEE, 0x15, 0x00, 0x01]
  exact sectionAt (by decide +kernel)

noncomputable def op1871 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1871 [0x75, 0x05]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001871)
      (jcc_rel8_effect_step 0x100001871 5 0x5) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001871)
      (jcc_rel8_effect_exact 0x100001871 5 0x5) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned1871 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1871 wide).off (op1871 wide).raw := by
  change Slice image 0x1871 [0x75, 0x05]
  exact sectionAt (by decide +kernel)

noncomputable def op1873 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1873 [0xE8, 0x2E, 0xF3, 0xFF, 0xFF]
    (call_rel32_effect_step_data 0x100001873 0xfffff32e (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x100001873 0xfffff32e (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned1873 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1873 wide).off (op1873 wide).raw := by
  change Slice image 0x1873 [0xE8, 0x2E, 0xF3, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op1878 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1878 [0x31, 0xDB]
    (xor_r32_r32_effect_step 0x100001878 0xdb (by decide))
    (xor_r32_r32_effect_exact 0x100001878 0xdb (by decide))

theorem pinned1878 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1878 wide).off (op1878 wide).raw := by
  change Slice image 0x1878 [0x31, 0xDB]
  exact sectionAt (by decide +kernel)

noncomputable def op187a [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x187a [0x88, 0x1D, 0xF8, 0xED, 0x15, 0x00]
    (mov_m8_r8_effect_step_data 0x10000187a 3 (by decide) (.rip 0x15edf8) (by decide) (by decide) (by decide))
    (mov_m8_r8_effect_exact_data 0x10000187a 3 (by decide) (.rip 0x15edf8) (by decide) (by decide) (by decide))

theorem pinned187a [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op187a wide).off (op187a wide).raw := by
  change Slice image 0x187a [0x88, 0x1D, 0xF8, 0xED, 0x15, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1880 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1880 [0x48, 0x8D, 0x3D, 0xA9, 0xE8, 0x15, 0x00]
    (lea_r64_effect_step 0x100001880 0x48 (by decide) 7 (.rip 0x15e8a9) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001880 0x48 (by decide) 7 (.rip 0x15e8a9) (by decide) (by decide) (by decide))

theorem pinned1880 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1880 wide).off (op1880 wide).raw := by
  change Slice image 0x1880 [0x48, 0x8D, 0x3D, 0xA9, 0xE8, 0x15, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1887 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1887 [0xE8, 0xFD, 0xD8, 0x01, 0x00]
    (call_rel32_effect_step_data 0x100001887 0x1d8fd (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x100001887 0x1d8fd (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned1887 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1887 wide).off (op1887 wide).raw := by
  change Slice image 0x1887 [0xE8, 0xFD, 0xD8, 0x01, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op188c (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x188c [0x48, 0x8D, 0x3D, 0x2D, 0xEA, 0x15, 0x00]
    (lea_r64_effect_step 0x10000188c 0x48 (by decide) 7 (.rip 0x15ea2d) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x10000188c 0x48 (by decide) 7 (.rip 0x15ea2d) (by decide) (by decide) (by decide))

theorem pinned188c (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op188c wide).off (op188c wide).raw := by
  change Slice image 0x188c [0x48, 0x8D, 0x3D, 0x2D, 0xEA, 0x15, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1893 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1893 [0xE8, 0x8C, 0xDA, 0x01, 0x00]
    (call_rel32_effect_step_data 0x100001893 0x1da8c (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x100001893 0x1da8c (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned1893 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1893 wide).off (op1893 wide).raw := by
  change Slice image 0x1893 [0xE8, 0x8C, 0xDA, 0x01, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op1898 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x1898 [0x48, 0x8D, 0x3D, 0xF1, 0xEA, 0x15, 0x00]
    (lea_r64_effect_step 0x100001898 0x48 (by decide) 7 (.rip 0x15eaf1) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001898 0x48 (by decide) 7 (.rip 0x15eaf1) (by decide) (by decide) (by decide))

theorem pinned1898 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op1898 wide).off (op1898 wide).raw := by
  change Slice image 0x1898 [0x48, 0x8D, 0x3D, 0xF1, 0xEA, 0x15, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op189f [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x189f [0xE8, 0x62, 0x48, 0x02, 0x00]
    (call_rel32_effect_step_data 0x10000189f 0x24862 (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x10000189f 0x24862 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned189f [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op189f wide).off (op189f wide).raw := by
  change Slice image 0x189f [0xE8, 0x62, 0x48, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op18a4 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x18a4 [0xE8, 0x8E, 0x3E, 0x01, 0x00]
    (call_rel32_effect_step_data 0x1000018a4 0x13e8e (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x1000018a4 0x13e8e (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned18a4 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op18a4 wide).off (op18a4 wide).raw := by
  change Slice image 0x18a4 [0xE8, 0x8E, 0x3E, 0x01, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op18a9 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x18a9 [0xE8, 0xE2, 0xFA, 0x00, 0x00]
    (call_rel32_effect_step_data 0x1000018a9 0xfae2 (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x1000018a9 0xfae2 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned18a9 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op18a9 wide).off (op18a9 wide).raw := by
  change Slice image 0x18a9 [0xE8, 0xE2, 0xFA, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op18ae (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x18ae [0x48, 0x8D, 0x3D, 0x7B, 0xE8, 0x05, 0x00]
    (lea_r64_effect_step 0x1000018ae 0x48 (by decide) 7 (.rip 0x5e87b) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000018ae 0x48 (by decide) 7 (.rip 0x5e87b) (by decide) (by decide) (by decide))

theorem pinned18ae (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op18ae wide).off (op18ae wide).raw := by
  change Slice image 0x18ae [0x48, 0x8D, 0x3D, 0x7B, 0xE8, 0x05, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op18b5 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x18b5 [0xBE, 0x00, 0x00, 0x10, 0x00]
    (mov_r32_imm32_effect_step 0x1000018b5 0xbe (by decide) 0x100000)
    (mov_r32_imm32_effect_exact 0x1000018b5 0xbe (by decide) 0x100000)

theorem pinned18b5 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op18b5 wide).off (op18b5 wide).raw := by
  change Slice image 0x18b5 [0xBE, 0x00, 0x00, 0x10, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op18ba [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x18ba [0xE8, 0x05, 0x0A, 0x01, 0x00]
    (call_rel32_effect_step_data 0x1000018ba 0x10a05 (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x1000018ba 0x10a05 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned18ba [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op18ba wide).off (op18ba wide).raw := by
  change Slice image 0x18ba [0xE8, 0x05, 0x0A, 0x01, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op18bf [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x18bf [0x88, 0x1D, 0x67, 0xE8, 0x05, 0x00]
    (mov_m8_r8_effect_step_data 0x1000018bf 3 (by decide) (.rip 0x5e867) (by decide) (by decide) (by decide))
    (mov_m8_r8_effect_exact_data 0x1000018bf 3 (by decide) (.rip 0x5e867) (by decide) (by decide) (by decide))

theorem pinned18bf [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op18bf wide).off (op18bf wide).raw := by
  change Slice image 0x18bf [0x88, 0x1D, 0x67, 0xE8, 0x05, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op18c5 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x18c5 [0x48, 0x83, 0xC4, 0x08]
    (add_r64_imm8_effect_step 0x1000018c5 0x48 0xc4 0x8 (by decide) (by decide) (by decide))
    (add_r64_imm8_effect_exact 0x1000018c5 0x48 0xc4 0x8 (by decide) (by decide) (by decide))

theorem pinned18c5 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op18c5 wide).off (op18c5 wide).raw := by
  change Slice image 0x18c5 [0x48, 0x83, 0xC4, 0x08]
  exact sectionAt (by decide +kernel)

noncomputable def op18c9 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x18c9 [0x5B]
    (pop_r64_effect_step_data 0x1000018c9 0x5b (by decide) (by decide))
    (pop_r64_effect_exact_data 0x1000018c9 0x5b (by decide))

theorem pinned18c9 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op18c9 wide).off (op18c9 wide).raw := by
  change Slice image 0x18c9 [0x5B]
  exact sectionAt (by decide +kernel)

noncomputable def op18ca [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x18ca [0x5D]
    (pop_r64_effect_step_data 0x1000018ca 0x5d (by decide) (by decide))
    (pop_r64_effect_exact_data 0x1000018ca 0x5d (by decide))

theorem pinned18ca [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op18ca wide).off (op18ca wide).raw := by
  change Slice image 0x18ca [0x5D]
  exact sectionAt (by decide +kernel)

noncomputable def op18cb [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x18cb [0xC3]
    (ret_effect_step_data 0x1000018cb)
    (ret_effect_exact_data 0x1000018cb)

theorem pinned18cb [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op18cb wide).off (op18cb wide).raw := by
  change Slice image 0x18cb [0xC3]
  exact sectionAt (by decide +kernel)

end JobChannel.HTTPS.Agent.ServiceElf.Ops
