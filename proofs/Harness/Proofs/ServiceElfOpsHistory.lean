import Harness.Proofs.ServiceElfSteps
import X86Proofs.Instructions.Add.Generated.AccImm32.Triple
import X86Proofs.Instructions.Add.Generated.Imm8.Triple
import X86Proofs.Instructions.Add.Generated.MR.Triple
import X86Proofs.Instructions.Add.Generated.R8Imm8.Triple
import X86Proofs.Instructions.Add.Generated.RM.Triple
import X86Proofs.Instructions.Add.Generated.RR.Triple
import X86Proofs.Instructions.And.Generated.Imm8.Triple
import X86Proofs.Instructions.And.Generated.R8Imm8.Triple
import X86Proofs.Instructions.Branch.Triple
import X86Proofs.Instructions.Call.Triple
import X86Proofs.Instructions.Cmov.Generated.RR.Triple
import X86Proofs.Instructions.Cmp.Generated.AccImm32.Triple
import X86Proofs.Instructions.Cmp.Generated.AccImm8.Triple
import X86Proofs.Instructions.Cmp.Generated.Imm32.Triple
import X86Proofs.Instructions.Cmp.Generated.Imm8.Triple
import X86Proofs.Instructions.Cmp.Generated.M8Imm8.Triple
import X86Proofs.Instructions.Cmp.Generated.M8R8.Triple
import X86Proofs.Instructions.Cmp.Generated.MImm8.Triple
import X86Proofs.Instructions.Cmp.Generated.MR.Triple
import X86Proofs.Instructions.Cmp.Generated.R8Imm8.Triple
import X86Proofs.Instructions.Cmp.Generated.RR.Triple
import X86Proofs.Instructions.Dec.Generated.R.Triple
import X86Proofs.Instructions.Inc.Generated.M.Triple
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
import X86Proofs.Instructions.Movzx.Generated.RM8.Triple
import X86Proofs.Instructions.Movzx.Generated.RR8.Triple
import X86Proofs.Instructions.Or.Generated.RR.Triple
import X86Proofs.Instructions.Pop.Triple
import X86Proofs.Instructions.Push.Triple
import X86Proofs.Instructions.Sbb.Generated.Imm8.Triple
import X86Proofs.Instructions.Setcc.Generated.R8.Triple
import X86Proofs.Instructions.Shl.Generated.Cl.Triple
import X86Proofs.Instructions.Shl.Generated.R.Triple
import X86Proofs.Instructions.Shr.Generated.R.Triple
import X86Proofs.Instructions.Sub.Generated.Imm8.Triple
import X86Proofs.Instructions.Sub.Generated.MR.Triple
import X86Proofs.Instructions.Sub.Generated.RR.Triple
import X86Proofs.Instructions.Test.Generated.Imm32.Triple
import X86Proofs.Instructions.Test.Generated.R8.Triple
import X86Proofs.Instructions.Test.Generated.RR.Triple
import X86Proofs.Instructions.Xor.Generated.Imm32.Triple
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

noncomputable def op23aa [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x23aa [0x55]
    (push_r64_effect_step_data 0x1000023aa 0x55 (by decide))
    (push_r64_effect_exact_data 0x1000023aa 0x55 (by decide))

theorem pinned23aa [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op23aa wide).off (op23aa wide).raw := by
  change Slice image 0x23aa [0x55]
  exact sectionAt (by decide +kernel)

noncomputable def op23ab (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x23ab [0x48, 0x89, 0xE5]
    (mov_r64_r64_effect_step 0x1000023ab 0x48 0xe5 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000023ab 0x48 0xe5 (by decide) (by decide))

theorem pinned23ab (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op23ab wide).off (op23ab wide).raw := by
  change Slice image 0x23ab [0x48, 0x89, 0xE5]
  exact sectionAt (by decide +kernel)

noncomputable def op23ae [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x23ae [0x41, 0x57]
    (push_r64_rex_effect_step_data 0x1000023ae 0x41 0x57 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x1000023ae 0x41 0x57 (by decide) (by decide))

theorem pinned23ae [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op23ae wide).off (op23ae wide).raw := by
  change Slice image 0x23ae [0x41, 0x57]
  exact sectionAt (by decide +kernel)

noncomputable def op23b0 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x23b0 [0x41, 0x56]
    (push_r64_rex_effect_step_data 0x1000023b0 0x41 0x56 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x1000023b0 0x41 0x56 (by decide) (by decide))

theorem pinned23b0 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op23b0 wide).off (op23b0 wide).raw := by
  change Slice image 0x23b0 [0x41, 0x56]
  exact sectionAt (by decide +kernel)

noncomputable def op23b2 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x23b2 [0x41, 0x55]
    (push_r64_rex_effect_step_data 0x1000023b2 0x41 0x55 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x1000023b2 0x41 0x55 (by decide) (by decide))

theorem pinned23b2 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op23b2 wide).off (op23b2 wide).raw := by
  change Slice image 0x23b2 [0x41, 0x55]
  exact sectionAt (by decide +kernel)

noncomputable def op23b4 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x23b4 [0x41, 0x54]
    (push_r64_rex_effect_step_data 0x1000023b4 0x41 0x54 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x1000023b4 0x41 0x54 (by decide) (by decide))

theorem pinned23b4 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op23b4 wide).off (op23b4 wide).raw := by
  change Slice image 0x23b4 [0x41, 0x54]
  exact sectionAt (by decide +kernel)

noncomputable def op23b6 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x23b6 [0x53]
    (push_r64_effect_step_data 0x1000023b6 0x53 (by decide))
    (push_r64_effect_exact_data 0x1000023b6 0x53 (by decide))

theorem pinned23b6 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op23b6 wide).off (op23b6 wide).raw := by
  change Slice image 0x23b6 [0x53]
  exact sectionAt (by decide +kernel)

noncomputable def op23b7 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x23b7 [0x48, 0x83, 0xEC, 0x48]
    (sub_r64_imm8_effect_step 0x1000023b7 0x48 0xec 0x48 (by decide) (by decide) (by decide))
    (sub_r64_imm8_effect_exact 0x1000023b7 0x48 0xec 0x48 (by decide) (by decide) (by decide))

theorem pinned23b7 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op23b7 wide).off (op23b7 wide).raw := by
  change Slice image 0x23b7 [0x48, 0x83, 0xEC, 0x48]
  exact sectionAt (by decide +kernel)

noncomputable def op23bb (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x23bb [0x41, 0x89, 0xF6]
    (mov_r32_r32_rex_effect_step 0x1000023bb 0x41 0xf6 (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x1000023bb 0x41 0xf6 (by decide) (by decide))

theorem pinned23bb (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op23bb wide).off (op23bb wide).raw := by
  change Slice image 0x23bb [0x41, 0x89, 0xF6]
  exact sectionAt (by decide +kernel)

noncomputable def op23be [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x23be [0x8B, 0x1D, 0xD0, 0x42, 0x16, 0x00]
    (mov_r32_m32_low_effect_step_data 0x1000023be 3 (.rip 0x1642d0) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x1000023be 3 (.rip 0x1642d0) (by decide) (by decide) (by decide))

theorem pinned23be [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op23be wide).off (op23be wide).raw := by
  change Slice image 0x23be [0x8B, 0x1D, 0xD0, 0x42, 0x16, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op23c4 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x23c4 [0xF7, 0xC3, 0xFD, 0xFF, 0xFF, 0xFF]
    (test_r32_imm32_effect_step 0x1000023c4 0xc3 0xfffffffd (by decide) (by decide))
    (test_r32_imm32_effect_exact 0x1000023c4 0xc3 0xfffffffd (by decide) (by decide))

theorem pinned23c4 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op23c4 wide).off (op23c4 wide).raw := by
  change Slice image 0x23c4 [0xF7, 0xC3, 0xFD, 0xFF, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op23ca (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x23ca [0x0F, 0x94, 0xC0]
    (StepEffect.atFlags fun c => (setcc_r8_effect_step 0x1000023ca 4 0xc0 (by decide) (by decide) c))
    (StepExact.atFlags fun c => (setcc_r8_effect_exact 0x1000023ca 4 0xc0 (by decide) (by decide) c))

theorem pinned23ca (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op23ca wide).off (op23ca wide).raw := by
  change Slice image 0x23ca [0x0F, 0x94, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op23cd [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x23cd [0xC7, 0x05, 0xBD, 0x42, 0x16, 0x00, 0x04, 0x00, 0x00, 0x00]
    (mov_m32_imm32_effect_step_data 0x1000023cd (.rip 0x1642bd) (by decide) (by decide) (by decide) 0x4)
    (mov_m32_imm32_effect_exact_data 0x1000023cd (.rip 0x1642bd) (by decide) (by decide) (by decide) 0x4)

theorem pinned23cd [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op23cd wide).off (op23cd wide).raw := by
  change Slice image 0x23cd [0xC7, 0x05, 0xBD, 0x42, 0x16, 0x00, 0x04, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op23d7 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x23d7 [0x41, 0x8D, 0x4E, 0xFF]
    (lea_r32_rex_effect_step 0x1000023d7 0x41 (by decide) 1 (.base 14 (.d8 0xff)) (by decide) (by decide) (by decide))
    (lea_r32_rex_effect_exact 0x1000023d7 0x41 (by decide) 1 (.base 14 (.d8 0xff)) (by decide) (by decide) (by decide))

theorem pinned23d7 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op23d7 wide).off (op23d7 wide).raw := by
  change Slice image 0x23d7 [0x41, 0x8D, 0x4E, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op23db (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x23db [0x31, 0xD2]
    (xor_r32_r32_effect_step 0x1000023db 0xd2 (by decide))
    (xor_r32_r32_effect_exact 0x1000023db 0xd2 (by decide))

theorem pinned23db (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op23db wide).off (op23db wide).raw := by
  change Slice image 0x23db [0x31, 0xD2]
  exact sectionAt (by decide +kernel)

noncomputable def op23dd (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x23dd [0x41, 0xBD, 0x00, 0x00, 0x00, 0x00]
    (mov_r32_imm32_rex_effect_step 0x1000023dd 0x41 0xbd (by decide) (by decide) 0x0)
    (mov_r32_imm32_rex_effect_exact 0x1000023dd 0x41 0xbd (by decide) (by decide) 0x0)

theorem pinned23dd (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op23dd wide).off (op23dd wide).raw := by
  change Slice image 0x23dd [0x41, 0xBD, 0x00, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op23e3 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x23e3 [0x81, 0xF9, 0xFF, 0xFF, 0x1F, 0x00]
    (cmp_r32_imm32_effect_step 0x1000023e3 0xf9 0x1fffff (by decide) (by decide))
    (cmp_r32_imm32_effect_exact 0x1000023e3 0xf9 0x1fffff (by decide) (by decide))

theorem pinned23e3 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op23e3 wide).off (op23e3 wide).raw := by
  change Slice image 0x23e3 [0x81, 0xF9, 0xFF, 0xFF, 0x1F, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op23e9 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x23e9 [0x0F, 0x87, 0x8D, 0x04, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000023e9)
      (jcc_rel32_effect_step 0x1000023e9 7 0x48d) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000023e9)
      (jcc_rel32_effect_exact 0x1000023e9 7 0x48d) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned23e9 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op23e9 wide).off (op23e9 wide).raw := by
  change Slice image 0x23e9 [0x0F, 0x87, 0x8D, 0x04, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op23ef (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x23ef [0x84, 0xC0]
    (test_r8_r8_effect_step 0x1000023ef 0xc0 (by decide) (by decide) (by decide))
    (test_r8_r8_effect_exact 0x1000023ef 0xc0 (by decide) (by decide) (by decide))

theorem pinned23ef (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op23ef wide).off (op23ef wide).raw := by
  change Slice image 0x23ef [0x84, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op23f1 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x23f1 [0x0F, 0x84, 0x85, 0x04, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000023f1)
      (jcc_rel32_effect_step 0x1000023f1 4 0x485) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000023f1)
      (jcc_rel32_effect_exact 0x1000023f1 4 0x485) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned23f1 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op23f1 wide).off (op23f1 wide).raw := by
  change Slice image 0x23f1 [0x0F, 0x84, 0x85, 0x04, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op23f7 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x23f7 [0x49, 0x89, 0xFC]
    (mov_r64_r64_effect_step 0x1000023f7 0x49 0xfc (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000023f7 0x49 0xfc (by decide) (by decide))

theorem pinned23f7 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op23f7 wide).off (op23f7 wide).raw := by
  change Slice image 0x23f7 [0x49, 0x89, 0xFC]
  exact sectionAt (by decide +kernel)

noncomputable def op23fa (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x23fa [0x44, 0x89, 0xF6]
    (mov_r32_r32_rex_effect_step 0x1000023fa 0x44 0xf6 (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x1000023fa 0x44 0xf6 (by decide) (by decide))

theorem pinned23fa (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op23fa wide).off (op23fa wide).raw := by
  change Slice image 0x23fa [0x44, 0x89, 0xF6]
  exact sectionAt (by decide +kernel)

noncomputable def op23fd [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x23fd [0xE8, 0x5E, 0x05, 0x00, 0x00]
    (call_rel32_effect_step_data 0x1000023fd 0x55e (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x1000023fd 0x55e (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned23fd [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op23fd wide).off (op23fd wide).raw := by
  change Slice image 0x23fd [0xE8, 0x5E, 0x05, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2402 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2402 [0x85, 0xC0]
    (test_r32_r32_effect_step 0x100002402 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x100002402 0xc0 (by decide))

theorem pinned2402 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2402 wide).off (op2402 wide).raw := by
  change Slice image 0x2402 [0x85, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op2404 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2404 [0x0F, 0x84, 0x6D, 0x04, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100002404)
      (jcc_rel32_effect_step 0x100002404 4 0x46d) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100002404)
      (jcc_rel32_effect_exact 0x100002404 4 0x46d) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned2404 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2404 wide).off (op2404 wide).raw := by
  change Slice image 0x2404 [0x0F, 0x84, 0x6D, 0x04, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op240a (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x240a [0x85, 0xDB]
    (test_r32_r32_effect_step 0x10000240a 0xdb (by decide))
    (test_r32_r32_effect_exact 0x10000240a 0xdb (by decide))

theorem pinned240a (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op240a wide).off (op240a wide).raw := by
  change Slice image 0x240a [0x85, 0xDB]
  exact sectionAt (by decide +kernel)

noncomputable def op240c [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x240c [0x0F, 0x84, 0xCE, 0x03, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000240c)
      (jcc_rel32_effect_step 0x10000240c 4 0x3ce) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000240c)
      (jcc_rel32_effect_exact 0x10000240c 4 0x3ce) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned240c [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op240c wide).off (op240c wide).raw := by
  change Slice image 0x240c [0x0F, 0x84, 0xCE, 0x03, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2412 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2412 [0x44, 0x8B, 0x2D, 0x87, 0x42, 0x36, 0x00]
    (mov_r32_m32_effect_step_data 0x100002412 0x44 (by decide) 5 (.rip 0x364287) (by decide) (by decide) (by decide))
    (mov_r32_m32_effect_exact_data 0x100002412 0x44 (by decide) 5 (.rip 0x364287) (by decide) (by decide) (by decide))

theorem pinned2412 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2412 wide).off (op2412 wide).raw := by
  change Slice image 0x2412 [0x44, 0x8B, 0x2D, 0x87, 0x42, 0x36, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2419 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2419 [0x45, 0x39, 0xEE]
    (cmp_r32_r32_rex_effect_step 0x100002419 0x45 0xee (by decide) (by decide))
    (cmp_r32_r32_rex_effect_exact 0x100002419 0x45 0xee (by decide) (by decide))

theorem pinned2419 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2419 wide).off (op2419 wide).raw := by
  change Slice image 0x2419 [0x45, 0x39, 0xEE]
  exact sectionAt (by decide +kernel)

noncomputable def op241c [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x241c [0x0F, 0x82, 0x55, 0x04, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000241c)
      (jcc_rel32_effect_step 0x10000241c 2 0x455) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000241c)
      (jcc_rel32_effect_exact 0x10000241c 2 0x455) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned241c [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op241c wide).off (op241c wide).raw := by
  change Slice image 0x241c [0x0F, 0x82, 0x55, 0x04, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2422 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2422 [0x48, 0x8D, 0x35, 0x77, 0x42, 0x16, 0x00]
    (lea_r64_effect_step 0x100002422 0x48 (by decide) 6 (.rip 0x164277) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100002422 0x48 (by decide) 6 (.rip 0x164277) (by decide) (by decide) (by decide))

theorem pinned2422 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2422 wide).off (op2422 wide).raw := by
  change Slice image 0x2422 [0x48, 0x8D, 0x35, 0x77, 0x42, 0x16, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2429 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2429 [0x4C, 0x89, 0xE7]
    (mov_r64_r64_effect_step 0x100002429 0x4c 0xe7 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100002429 0x4c 0xe7 (by decide) (by decide))

theorem pinned2429 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2429 wide).off (op2429 wide).raw := by
  change Slice image 0x2429 [0x4C, 0x89, 0xE7]
  exact sectionAt (by decide +kernel)

noncomputable def op242c (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x242c [0x4C, 0x89, 0xEA]
    (mov_r64_r64_effect_step 0x10000242c 0x4c 0xea (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x10000242c 0x4c 0xea (by decide) (by decide))

theorem pinned242c (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op242c wide).off (op242c wide).raw := by
  change Slice image 0x242c [0x4C, 0x89, 0xEA]
  exact sectionAt (by decide +kernel)

noncomputable def op242f [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x242f [0xE8, 0x6A, 0xDC, 0xFF, 0xFF]
    (call_rel32_effect_step_data 0x10000242f 0xffffdc6a (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x10000242f 0xffffdc6a (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned242f [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op242f wide).off (op242f wide).raw := by
  change Slice image 0x242f [0xE8, 0x6A, 0xDC, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op2434 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2434 [0x85, 0xC0]
    (test_r32_r32_effect_step 0x100002434 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x100002434 0xc0 (by decide))

theorem pinned2434 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2434 wide).off (op2434 wide).raw := by
  change Slice image 0x2434 [0x85, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op2436 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2436 [0x0F, 0x85, 0x3B, 0x04, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100002436)
      (jcc_rel32_effect_step 0x100002436 5 0x43b) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100002436)
      (jcc_rel32_effect_exact 0x100002436 5 0x43b) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned2436 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2436 wide).off (op2436 wide).raw := by
  change Slice image 0x2436 [0x0F, 0x85, 0x3B, 0x04, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op243c (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x243c [0x44, 0x89, 0xE8]
    (mov_r32_r32_rex_effect_step 0x10000243c 0x44 0xe8 (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x10000243c 0x44 0xe8 (by decide) (by decide))

theorem pinned243c (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op243c wide).off (op243c wide).raw := by
  change Slice image 0x243c [0x44, 0x89, 0xE8]
  exact sectionAt (by decide +kernel)

noncomputable def op243f (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x243f [0x4D, 0x01, 0xE5]
    (add_r64_r64_effect_step 0x10000243f 0x4d 0xe5 (by decide) (by decide))
    (add_r64_r64_effect_exact 0x10000243f 0x4d 0xe5 (by decide) (by decide))

theorem pinned243f (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op243f wide).off (op243f wide).raw := by
  change Slice image 0x243f [0x4D, 0x01, 0xE5]
  exact sectionAt (by decide +kernel)

noncomputable def op2442 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2442 [0x45, 0x89, 0xF7]
    (mov_r32_r32_rex_effect_step 0x100002442 0x45 0xf7 (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x100002442 0x45 0xf7 (by decide) (by decide))

theorem pinned2442 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2442 wide).off (op2442 wide).raw := by
  change Slice image 0x2442 [0x45, 0x89, 0xF7]
  exact sectionAt (by decide +kernel)

noncomputable def op2445 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2445 [0x41, 0x29, 0xC7]
    (sub_r32_r32_rex_effect_step 0x100002445 0x41 0xc7 (by decide) (by decide))
    (sub_r32_r32_rex_effect_exact 0x100002445 0x41 0xc7 (by decide) (by decide))

theorem pinned2445 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2445 wide).off (op2445 wide).raw := by
  change Slice image 0x2445 [0x41, 0x29, 0xC7]
  exact sectionAt (by decide +kernel)

noncomputable def op2448 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2448 [0x80, 0x3D, 0x61, 0x42, 0x36, 0x00, 0x00]
    (cmp_m8_imm8_effect_step_data 0x100002448 (.rip 0x364261) (by decide) (by decide) (by decide) 0x0)
    (cmp_m8_imm8_effect_exact_data 0x100002448 (.rip 0x364261) (by decide) (by decide) (by decide) 0x0)

theorem pinned2448 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2448 wide).off (op2448 wide).raw := by
  change Slice image 0x2448 [0x80, 0x3D, 0x61, 0x42, 0x36, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op244f [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x244f [0x0F, 0x84, 0x0F, 0x04, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000244f)
      (jcc_rel32_effect_step 0x10000244f 4 0x40f) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000244f)
      (jcc_rel32_effect_exact 0x10000244f 4 0x40f) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned244f [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op244f wide).off (op244f wide).raw := by
  change Slice image 0x244f [0x0F, 0x84, 0x0F, 0x04, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2455 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2455 [0x48, 0x8D, 0x0D, 0x60, 0x42, 0x46, 0x00]
    (lea_r64_effect_step 0x100002455 0x48 (by decide) 1 (.rip 0x464260) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100002455 0x48 (by decide) 1 (.rip 0x464260) (by decide) (by decide) (by decide))

theorem pinned2455 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2455 wide).off (op2455 wide).raw := by
  change Slice image 0x2455 [0x48, 0x8D, 0x0D, 0x60, 0x42, 0x46, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op245c (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x245c [0x31, 0xD2]
    (xor_r32_r32_effect_step 0x10000245c 0xd2 (by decide))
    (xor_r32_r32_effect_exact 0x10000245c 0xd2 (by decide))

theorem pinned245c (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op245c wide).off (op245c wide).raw := by
  change Slice image 0x245c [0x31, 0xD2]
  exact sectionAt (by decide +kernel)

noncomputable def op245e [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x245e [0x4C, 0x89, 0x65, 0xA8]
    (mov_m64_r64_effect_step_data 0x10000245e 0x4c (by decide) 4 (.base 5 (.d8 0xa8)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x10000245e 0x4c (by decide) 4 (.base 5 (.d8 0xa8)) (by decide) (by decide) (by decide))

theorem pinned245e [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op245e wide).off (op245e wide).raw := by
  change Slice image 0x245e [0x4C, 0x89, 0x65, 0xA8]
  exact sectionAt (by decide +kernel)

noncomputable def op2462 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2462 [0x8B, 0x41, 0xF4]
    (mov_r32_m32_low_effect_step_data 0x100002462 0 (.base 1 (.d8 0xf4)) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x100002462 0 (.base 1 (.d8 0xf4)) (by decide) (by decide) (by decide))

theorem pinned2462 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2462 wide).off (op2462 wide).raw := by
  change Slice image 0x2462 [0x8B, 0x41, 0xF4]
  exact sectionAt (by decide +kernel)

noncomputable def op2465 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2465 [0x8B, 0x79, 0xFC]
    (mov_r32_m32_low_effect_step_data 0x100002465 7 (.base 1 (.d8 0xfc)) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x100002465 7 (.base 1 (.d8 0xfc)) (by decide) (by decide) (by decide))

theorem pinned2465 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2465 wide).off (op2465 wide).raw := by
  change Slice image 0x2465 [0x8B, 0x79, 0xFC]
  exact sectionAt (by decide +kernel)

noncomputable def op2468 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2468 [0x48, 0x8D, 0x35, 0x41, 0x42, 0x36, 0x00]
    (lea_r64_effect_step 0x100002468 0x48 (by decide) 6 (.rip 0x364241) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100002468 0x48 (by decide) 6 (.rip 0x364241) (by decide) (by decide) (by decide))

theorem pinned2468 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2468 wide).off (op2468 wide).raw := by
  change Slice image 0x2468 [0x48, 0x8D, 0x35, 0x41, 0x42, 0x36, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op246f (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x246f [0x48, 0x01, 0xF7]
    (add_r64_r64_effect_step 0x10000246f 0x48 0xf7 (by decide) (by decide))
    (add_r64_r64_effect_exact 0x10000246f 0x48 0xf7 (by decide) (by decide))

theorem pinned246f (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op246f wide).off (op246f wide).raw := by
  change Slice image 0x246f [0x48, 0x01, 0xF7]
  exact sectionAt (by decide +kernel)

noncomputable def op2472 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2472 [0x48, 0x83, 0xF8, 0x07]
    (cmp_r64_imm8_effect_step 0x100002472 0x48 0xf8 0x7 (by decide) (by decide) (by decide))
    (cmp_r64_imm8_effect_exact 0x100002472 0x48 0xf8 0x7 (by decide) (by decide) (by decide))

theorem pinned2472 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2472 wide).off (op2472 wide).raw := by
  change Slice image 0x2472 [0x48, 0x83, 0xF8, 0x07]
  exact sectionAt (by decide +kernel)

noncomputable def op2476 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2476 [0x48, 0x89, 0x4D, 0xB8]
    (mov_m64_r64_effect_step_data 0x100002476 0x48 (by decide) 1 (.base 5 (.d8 0xb8)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x100002476 0x48 (by decide) 1 (.base 5 (.d8 0xb8)) (by decide) (by decide) (by decide))

theorem pinned2476 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2476 wide).off (op2476 wide).raw := by
  change Slice image 0x2476 [0x48, 0x89, 0x4D, 0xB8]
  exact sectionAt (by decide +kernel)

noncomputable def op247a [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x247a [0x48, 0x89, 0x55, 0xB0]
    (mov_m64_r64_effect_step_data 0x10000247a 0x48 (by decide) 2 (.base 5 (.d8 0xb0)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x10000247a 0x48 (by decide) 2 (.base 5 (.d8 0xb0)) (by decide) (by decide) (by decide))

theorem pinned247a [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op247a wide).off (op247a wide).raw := by
  change Slice image 0x247a [0x48, 0x89, 0x55, 0xB0]
  exact sectionAt (by decide +kernel)

noncomputable def op247e [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x247e [0x48, 0x89, 0x7D, 0xC0]
    (mov_m64_r64_effect_step_data 0x10000247e 0x48 (by decide) 7 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x10000247e 0x48 (by decide) 7 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide))

theorem pinned247e [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op247e wide).off (op247e wide).raw := by
  change Slice image 0x247e [0x48, 0x89, 0x7D, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op2482 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2482 [0x0F, 0x85, 0x9C, 0x00, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100002482)
      (jcc_rel32_effect_step 0x100002482 5 0x9c) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100002482)
      (jcc_rel32_effect_exact 0x100002482 5 0x9c) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned2482 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2482 wide).off (op2482 wide).raw := by
  change Slice image 0x2482 [0x0F, 0x85, 0x9C, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2488 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2488 [0x41, 0x83, 0xFF, 0x4E]
    (cmp_r32_imm8_rex_effect_step 0x100002488 0x41 0xff 0x4e (by decide) (by decide) (by decide))
    (cmp_r32_imm8_rex_effect_exact 0x100002488 0x41 0xff 0x4e (by decide) (by decide) (by decide))

theorem pinned2488 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2488 wide).off (op2488 wide).raw := by
  change Slice image 0x2488 [0x41, 0x83, 0xFF, 0x4E]
  exact sectionAt (by decide +kernel)

noncomputable def op248c [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x248c [0x0F, 0x82, 0xE5, 0x03, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000248c)
      (jcc_rel32_effect_step 0x10000248c 2 0x3e5) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000248c)
      (jcc_rel32_effect_exact 0x10000248c 2 0x3e5) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned248c [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op248c wide).off (op248c wide).raw := by
  change Slice image 0x248c [0x0F, 0x82, 0xE5, 0x03, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2492 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2492 [0xBA, 0x4E, 0x00, 0x00, 0x00]
    (mov_r32_imm32_effect_step 0x100002492 0xba (by decide) 0x4e)
    (mov_r32_imm32_effect_exact 0x100002492 0xba (by decide) 0x4e)

theorem pinned2492 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2492 wide).off (op2492 wide).raw := by
  change Slice image 0x2492 [0xBA, 0x4E, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2497 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2497 [0x4C, 0x89, 0xEF]
    (mov_r64_r64_effect_step 0x100002497 0x4c 0xef (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100002497 0x4c 0xef (by decide) (by decide))

theorem pinned2497 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2497 wide).off (op2497 wide).raw := by
  change Slice image 0x2497 [0x4C, 0x89, 0xEF]
  exact sectionAt (by decide +kernel)

noncomputable def op249a (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x249a [0x48, 0x8D, 0x35, 0x90, 0x4D, 0x02, 0x00]
    (lea_r64_effect_step 0x10000249a 0x48 (by decide) 6 (.rip 0x24d90) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x10000249a 0x48 (by decide) 6 (.rip 0x24d90) (by decide) (by decide) (by decide))

theorem pinned249a (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op249a wide).off (op249a wide).raw := by
  change Slice image 0x249a [0x48, 0x8D, 0x35, 0x90, 0x4D, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op24a1 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x24a1 [0xE8, 0xF8, 0xDB, 0xFF, 0xFF]
    (call_rel32_effect_step_data 0x1000024a1 0xffffdbf8 (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x1000024a1 0xffffdbf8 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned24a1 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op24a1 wide).off (op24a1 wide).raw := by
  change Slice image 0x24a1 [0xE8, 0xF8, 0xDB, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op24a6 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x24a6 [0x85, 0xC0]
    (test_r32_r32_effect_step 0x1000024a6 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x1000024a6 0xc0 (by decide))

theorem pinned24a6 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op24a6 wide).off (op24a6 wide).raw := by
  change Slice image 0x24a6 [0x85, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op24a8 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x24a8 [0x0F, 0x85, 0xC9, 0x03, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000024a8)
      (jcc_rel32_effect_step 0x1000024a8 5 0x3c9) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000024a8)
      (jcc_rel32_effect_exact 0x1000024a8 5 0x3c9) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned24a8 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op24a8 wide).off (op24a8 wide).raw := by
  change Slice image 0x24a8 [0x0F, 0x85, 0xC9, 0x03, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op24ae (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x24ae [0x49, 0x83, 0xC5, 0x4E]
    (add_r64_imm8_effect_step 0x1000024ae 0x49 0xc5 0x4e (by decide) (by decide) (by decide))
    (add_r64_imm8_effect_exact 0x1000024ae 0x49 0xc5 0x4e (by decide) (by decide) (by decide))

theorem pinned24ae (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op24ae wide).off (op24ae wide).raw := by
  change Slice image 0x24ae [0x49, 0x83, 0xC5, 0x4E]
  exact sectionAt (by decide +kernel)

noncomputable def op24b2 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x24b2 [0x4C, 0x89, 0x6D, 0xC8]
    (mov_m64_r64_effect_step_data 0x1000024b2 0x4c (by decide) 5 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x1000024b2 0x4c (by decide) 5 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))

theorem pinned24b2 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op24b2 wide).off (op24b2 wide).raw := by
  change Slice image 0x24b2 [0x4C, 0x89, 0x6D, 0xC8]
  exact sectionAt (by decide +kernel)

noncomputable def op24b6 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x24b6 [0x41, 0x83, 0xC7, 0xB2]
    (add_r32_imm8_rex_effect_step 0x1000024b6 0x41 0xc7 0xb2 (by decide) (by decide) (by decide))
    (add_r32_imm8_rex_effect_exact 0x1000024b6 0x41 0xc7 0xb2 (by decide) (by decide) (by decide))

theorem pinned24b6 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op24b6 wide).off (op24b6 wide).raw := by
  change Slice image 0x24b6 [0x41, 0x83, 0xC7, 0xB2]
  exact sectionAt (by decide +kernel)

noncomputable def op24ba [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x24ba [0x44, 0x89, 0x7D, 0xD0]
    (mov_m32_r32_effect_step_data 0x1000024ba 0x44 (by decide) 7 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
    (mov_m32_r32_effect_exact_data 0x1000024ba 0x44 (by decide) 7 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))

theorem pinned24ba [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op24ba wide).off (op24ba wide).raw := by
  change Slice image 0x24ba [0x44, 0x89, 0x7D, 0xD0]
  exact sectionAt (by decide +kernel)

noncomputable def op24be [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x24be [0x48, 0x8B, 0x45, 0xB8]
    (mov_r64_m64_effect_step_data 0x1000024be 0x48 (by decide) 0 (.base 5 (.d8 0xb8)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x1000024be 0x48 (by decide) 0 (.base 5 (.d8 0xb8)) (by decide) (by decide) (by decide))

theorem pinned24be [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op24be wide).off (op24be wide).raw := by
  change Slice image 0x24be [0x48, 0x8B, 0x45, 0xB8]
  exact sectionAt (by decide +kernel)

noncomputable def op24c2 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x24c2 [0x8B, 0x10]
    (mov_r32_m32_low_effect_step_data 0x1000024c2 2 (.base 0 .none) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x1000024c2 2 (.base 0 .none) (by decide) (by decide) (by decide))

theorem pinned24c2 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op24c2 wide).off (op24c2 wide).raw := by
  change Slice image 0x24c2 [0x8B, 0x10]
  exact sectionAt (by decide +kernel)

noncomputable def op24c4 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x24c4 [0x48, 0x8D, 0x7D, 0xC8]
    (lea_r64_effect_step 0x1000024c4 0x48 (by decide) 7 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000024c4 0x48 (by decide) 7 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))

theorem pinned24c4 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op24c4 wide).off (op24c4 wide).raw := by
  change Slice image 0x24c4 [0x48, 0x8D, 0x7D, 0xC8]
  exact sectionAt (by decide +kernel)

noncomputable def op24c8 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x24c8 [0x48, 0x8B, 0x75, 0xC0]
    (mov_r64_m64_effect_step_data 0x1000024c8 0x48 (by decide) 6 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x1000024c8 0x48 (by decide) 6 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide))

theorem pinned24c8 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op24c8 wide).off (op24c8 wide).raw := by
  change Slice image 0x24c8 [0x48, 0x8B, 0x75, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op24cc [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x24cc [0xE8, 0x89, 0x0A, 0x00, 0x00]
    (call_rel32_effect_step_data 0x1000024cc 0xa89 (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x1000024cc 0xa89 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned24cc [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op24cc wide).off (op24cc wide).raw := by
  change Slice image 0x24cc [0xE8, 0x89, 0x0A, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op24d1 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x24d1 [0x45, 0x31, 0xED]
    (xor_r32_r32_rex_effect_step 0x1000024d1 0x45 0xed (by decide) (by decide))
    (xor_r32_r32_rex_effect_exact 0x1000024d1 0x45 0xed (by decide) (by decide))

theorem pinned24d1 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op24d1 wide).off (op24d1 wide).raw := by
  change Slice image 0x24d1 [0x45, 0x31, 0xED]
  exact sectionAt (by decide +kernel)

noncomputable def op24d4 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x24d4 [0x85, 0xC0]
    (test_r32_r32_effect_step 0x1000024d4 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x1000024d4 0xc0 (by decide))

theorem pinned24d4 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op24d4 wide).off (op24d4 wide).raw := by
  change Slice image 0x24d4 [0x85, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op24d6 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x24d6 [0x0F, 0x84, 0x9E, 0x03, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000024d6)
      (jcc_rel32_effect_step 0x1000024d6 4 0x39e) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000024d6)
      (jcc_rel32_effect_exact 0x1000024d6 4 0x39e) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned24d6 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op24d6 wide).off (op24d6 wide).raw := by
  change Slice image 0x24d6 [0x0F, 0x84, 0x9E, 0x03, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op24dc [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x24dc [0x44, 0x8B, 0x7D, 0xD0]
    (mov_r32_m32_effect_step_data 0x1000024dc 0x44 (by decide) 7 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
    (mov_r32_m32_effect_exact_data 0x1000024dc 0x44 (by decide) 7 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))

theorem pinned24dc [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op24dc wide).off (op24dc wide).raw := by
  change Slice image 0x24dc [0x44, 0x8B, 0x7D, 0xD0]
  exact sectionAt (by decide +kernel)

noncomputable def op24e0 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x24e0 [0xBA, 0x00, 0x00, 0x00, 0x00]
    (mov_r32_imm32_effect_step 0x1000024e0 0xba (by decide) 0x0)
    (mov_r32_imm32_effect_exact 0x1000024e0 0xba (by decide) 0x0)

theorem pinned24e0 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op24e0 wide).off (op24e0 wide).raw := by
  change Slice image 0x24e0 [0xBA, 0x00, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op24e5 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x24e5 [0x41, 0x83, 0xFF, 0x03]
    (cmp_r32_imm8_rex_effect_step 0x1000024e5 0x41 0xff 0x3 (by decide) (by decide) (by decide))
    (cmp_r32_imm8_rex_effect_exact 0x1000024e5 0x41 0xff 0x3 (by decide) (by decide) (by decide))

theorem pinned24e5 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op24e5 wide).off (op24e5 wide).raw := by
  change Slice image 0x24e5 [0x41, 0x83, 0xFF, 0x03]
  exact sectionAt (by decide +kernel)

noncomputable def op24e9 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x24e9 [0x0F, 0x82, 0x8D, 0x03, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000024e9)
      (jcc_rel32_effect_step 0x1000024e9 2 0x38d) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000024e9)
      (jcc_rel32_effect_exact 0x1000024e9 2 0x38d) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned24e9 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op24e9 wide).off (op24e9 wide).raw := by
  change Slice image 0x24e9 [0x0F, 0x82, 0x8D, 0x03, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op24ef [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x24ef [0x4C, 0x8B, 0x6D, 0xC8]
    (mov_r64_m64_effect_step_data 0x1000024ef 0x4c (by decide) 5 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x1000024ef 0x4c (by decide) 5 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))

theorem pinned24ef [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op24ef wide).off (op24ef wide).raw := by
  change Slice image 0x24ef [0x4C, 0x8B, 0x6D, 0xC8]
  exact sectionAt (by decide +kernel)

noncomputable def op24f3 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x24f3 [0xBA, 0x03, 0x00, 0x00, 0x00]
    (mov_r32_imm32_effect_step 0x1000024f3 0xba (by decide) 0x3)
    (mov_r32_imm32_effect_exact 0x1000024f3 0xba (by decide) 0x3)

theorem pinned24f3 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op24f3 wide).off (op24f3 wide).raw := by
  change Slice image 0x24f3 [0xBA, 0x03, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op24f8 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x24f8 [0x4C, 0x89, 0xEF]
    (mov_r64_r64_effect_step 0x1000024f8 0x4c 0xef (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000024f8 0x4c 0xef (by decide) (by decide))

theorem pinned24f8 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op24f8 wide).off (op24f8 wide).raw := by
  change Slice image 0x24f8 [0x4C, 0x89, 0xEF]
  exact sectionAt (by decide +kernel)

noncomputable def op24fb (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x24fb [0x48, 0x8D, 0x35, 0x0A, 0x4D, 0x02, 0x00]
    (lea_r64_effect_step 0x1000024fb 0x48 (by decide) 6 (.rip 0x24d0a) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000024fb 0x48 (by decide) 6 (.rip 0x24d0a) (by decide) (by decide) (by decide))

theorem pinned24fb (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op24fb wide).off (op24fb wide).raw := by
  change Slice image 0x24fb [0x48, 0x8D, 0x35, 0x0A, 0x4D, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2502 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2502 [0xE8, 0x97, 0xDB, 0xFF, 0xFF]
    (call_rel32_effect_step_data 0x100002502 0xffffdb97 (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x100002502 0xffffdb97 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned2502 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2502 wide).off (op2502 wide).raw := by
  change Slice image 0x2502 [0xE8, 0x97, 0xDB, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op2507 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2507 [0x85, 0xC0]
    (test_r32_r32_effect_step 0x100002507 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x100002507 0xc0 (by decide))

theorem pinned2507 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2507 wide).off (op2507 wide).raw := by
  change Slice image 0x2507 [0x85, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op2509 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2509 [0x0F, 0x85, 0x68, 0x03, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100002509)
      (jcc_rel32_effect_step 0x100002509 5 0x368) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100002509)
      (jcc_rel32_effect_exact 0x100002509 5 0x368) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned2509 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2509 wide).off (op2509 wide).raw := by
  change Slice image 0x2509 [0x0F, 0x85, 0x68, 0x03, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op250f (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x250f [0x49, 0x83, 0xC5, 0x03]
    (add_r64_imm8_effect_step 0x10000250f 0x49 0xc5 0x3 (by decide) (by decide) (by decide))
    (add_r64_imm8_effect_exact 0x10000250f 0x49 0xc5 0x3 (by decide) (by decide) (by decide))

theorem pinned250f (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op250f wide).off (op250f wide).raw := by
  change Slice image 0x250f [0x49, 0x83, 0xC5, 0x03]
  exact sectionAt (by decide +kernel)

noncomputable def op2513 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2513 [0x4C, 0x89, 0x6D, 0xC8]
    (mov_m64_r64_effect_step_data 0x100002513 0x4c (by decide) 5 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x100002513 0x4c (by decide) 5 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))

theorem pinned2513 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2513 wide).off (op2513 wide).raw := by
  change Slice image 0x2513 [0x4C, 0x89, 0x6D, 0xC8]
  exact sectionAt (by decide +kernel)

noncomputable def op2517 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2517 [0x41, 0x83, 0xC7, 0xFD]
    (add_r32_imm8_rex_effect_step 0x100002517 0x41 0xc7 0xfd (by decide) (by decide) (by decide))
    (add_r32_imm8_rex_effect_exact 0x100002517 0x41 0xc7 0xfd (by decide) (by decide) (by decide))

theorem pinned2517 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2517 wide).off (op2517 wide).raw := by
  change Slice image 0x2517 [0x41, 0x83, 0xC7, 0xFD]
  exact sectionAt (by decide +kernel)

noncomputable def op251b [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x251b [0x44, 0x89, 0x7D, 0xD0]
    (mov_m32_r32_effect_step_data 0x10000251b 0x44 (by decide) 7 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
    (mov_m32_r32_effect_exact_data 0x10000251b 0x44 (by decide) 7 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))

theorem pinned251b [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op251b wide).off (op251b wide).raw := by
  change Slice image 0x251b [0x44, 0x89, 0x7D, 0xD0]
  exact sectionAt (by decide +kernel)

noncomputable def op251f [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x251f [0xE9, 0x98, 0x02, 0x00, 0x00]
    (jmp_rel32_effect_step_data 0x10000251f 0x298 (Nat.lt_of_lt_of_le (by decide) wide))
    (jmp_rel32_effect_exact_data 0x10000251f 0x298 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned251f [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op251f wide).off (op251f wide).raw := by
  change Slice image 0x251f [0xE9, 0x98, 0x02, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2524 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2524 [0x41, 0x83, 0xFF, 0x23]
    (cmp_r32_imm8_rex_effect_step 0x100002524 0x41 0xff 0x23 (by decide) (by decide) (by decide))
    (cmp_r32_imm8_rex_effect_exact 0x100002524 0x41 0xff 0x23 (by decide) (by decide) (by decide))

theorem pinned2524 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2524 wide).off (op2524 wide).raw := by
  change Slice image 0x2524 [0x41, 0x83, 0xFF, 0x23]
  exact sectionAt (by decide +kernel)

noncomputable def op2528 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2528 [0x0F, 0x82, 0x49, 0x03, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100002528)
      (jcc_rel32_effect_step 0x100002528 2 0x349) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100002528)
      (jcc_rel32_effect_exact 0x100002528 2 0x349) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned2528 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2528 wide).off (op2528 wide).raw := by
  change Slice image 0x2528 [0x0F, 0x82, 0x49, 0x03, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op252e [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x252e [0x44, 0x8B, 0x61, 0xF8]
    (mov_r32_m32_effect_step_data 0x10000252e 0x44 (by decide) 4 (.base 1 (.d8 0xf8)) (by decide) (by decide) (by decide))
    (mov_r32_m32_effect_exact_data 0x10000252e 0x44 (by decide) 4 (.base 1 (.d8 0xf8)) (by decide) (by decide) (by decide))

theorem pinned252e [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op252e wide).off (op252e wide).raw := by
  change Slice image 0x252e [0x44, 0x8B, 0x61, 0xF8]
  exact sectionAt (by decide +kernel)

noncomputable def op2532 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2532 [0x48, 0x8D, 0x0D, 0x07, 0xBB, 0x02, 0x00]
    (lea_r64_effect_step 0x100002532 0x48 (by decide) 1 (.rip 0x2bb07) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100002532 0x48 (by decide) 1 (.rip 0x2bb07) (by decide) (by decide) (by decide))

theorem pinned2532 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2532 wide).off (op2532 wide).raw := by
  change Slice image 0x2532 [0x48, 0x8D, 0x0D, 0x07, 0xBB, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2539 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2539 [0x48, 0x8B, 0x04, 0xC1]
    (mov_r64_m64_effect_step_data 0x100002539 0x48 (by decide) 0 (.sib 1 (some 0) 3 .none) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x100002539 0x48 (by decide) 0 (.sib 1 (some 0) 3 .none) (by decide) (by decide) (by decide))

theorem pinned2539 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2539 wide).off (op2539 wide).raw := by
  change Slice image 0x2539 [0x48, 0x8B, 0x04, 0xC1]
  exact sectionAt (by decide +kernel)

noncomputable def op253d [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x253d [0x48, 0x89, 0x45, 0x90]
    (mov_m64_r64_effect_step_data 0x10000253d 0x48 (by decide) 0 (.base 5 (.d8 0x90)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x10000253d 0x48 (by decide) 0 (.base 5 (.d8 0x90)) (by decide) (by decide) (by decide))

theorem pinned253d [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op253d wide).off (op253d wide).raw := by
  change Slice image 0x253d [0x48, 0x89, 0x45, 0x90]
  exact sectionAt (by decide +kernel)

noncomputable def op2541 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2541 [0xBA, 0x23, 0x00, 0x00, 0x00]
    (mov_r32_imm32_effect_step 0x100002541 0xba (by decide) 0x23)
    (mov_r32_imm32_effect_exact 0x100002541 0xba (by decide) 0x23)

theorem pinned2541 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2541 wide).off (op2541 wide).raw := by
  change Slice image 0x2541 [0xBA, 0x23, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2546 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2546 [0x4C, 0x89, 0xEF]
    (mov_r64_r64_effect_step 0x100002546 0x4c 0xef (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100002546 0x4c 0xef (by decide) (by decide))

theorem pinned2546 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2546 wide).off (op2546 wide).raw := by
  change Slice image 0x2546 [0x4C, 0x89, 0xEF]
  exact sectionAt (by decide +kernel)

noncomputable def op2549 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2549 [0x48, 0x8D, 0x35, 0xD8, 0x4B, 0x02, 0x00]
    (lea_r64_effect_step 0x100002549 0x48 (by decide) 6 (.rip 0x24bd8) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100002549 0x48 (by decide) 6 (.rip 0x24bd8) (by decide) (by decide) (by decide))

theorem pinned2549 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2549 wide).off (op2549 wide).raw := by
  change Slice image 0x2549 [0x48, 0x8D, 0x35, 0xD8, 0x4B, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2550 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2550 [0xE8, 0x49, 0xDB, 0xFF, 0xFF]
    (call_rel32_effect_step_data 0x100002550 0xffffdb49 (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x100002550 0xffffdb49 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned2550 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2550 wide).off (op2550 wide).raw := by
  change Slice image 0x2550 [0xE8, 0x49, 0xDB, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op2555 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2555 [0x85, 0xC0]
    (test_r32_r32_effect_step 0x100002555 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x100002555 0xc0 (by decide))

theorem pinned2555 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2555 wide).off (op2555 wide).raw := by
  change Slice image 0x2555 [0x85, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op2557 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2557 [0x0F, 0x85, 0x1A, 0x03, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100002557)
      (jcc_rel32_effect_step 0x100002557 5 0x31a) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100002557)
      (jcc_rel32_effect_exact 0x100002557 5 0x31a) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned2557 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2557 wide).off (op2557 wide).raw := by
  change Slice image 0x2557 [0x0F, 0x85, 0x1A, 0x03, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op255d (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x255d [0x4C, 0x89, 0xE0]
    (mov_r64_r64_effect_step 0x10000255d 0x4c 0xe0 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x10000255d 0x4c 0xe0 (by decide) (by decide))

theorem pinned255d (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op255d wide).off (op255d wide).raw := by
  change Slice image 0x255d [0x4C, 0x89, 0xE0]
  exact sectionAt (by decide +kernel)

noncomputable def op2560 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2560 [0x48, 0xC1, 0xE0, 0x06]
    (shl_r64_imm8_effect_step 0x100002560 0x48 0xe0 0x6 (by decide) (by decide) (by decide))
    (shl_r64_imm8_effect_exact 0x100002560 0x48 0xe0 0x6 (by decide) (by decide) (by decide))

theorem pinned2560 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2560 wide).off (op2560 wide).raw := by
  change Slice image 0x2560 [0x48, 0xC1, 0xE0, 0x06]
  exact sectionAt (by decide +kernel)

noncomputable def op2564 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2564 [0x48, 0x8D, 0x0D, 0xD5, 0x41, 0x86, 0x00]
    (lea_r64_effect_step 0x100002564 0x48 (by decide) 1 (.rip 0x8641d5) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100002564 0x48 (by decide) 1 (.rip 0x8641d5) (by decide) (by decide) (by decide))

theorem pinned2564 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2564 wide).off (op2564 wide).raw := by
  change Slice image 0x2564 [0x48, 0x8D, 0x0D, 0xD5, 0x41, 0x86, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op256b (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x256b [0x4A, 0x8D, 0x14, 0x21]
    (lea_r64_effect_step 0x10000256b 0x4a (by decide) 2 (.sib 1 (some 12) 0 .none) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x10000256b 0x4a (by decide) 2 (.sib 1 (some 12) 0 .none) (by decide) (by decide) (by decide))

theorem pinned256b (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op256b wide).off (op256b wide).raw := by
  change Slice image 0x256b [0x4A, 0x8D, 0x14, 0x21]
  exact sectionAt (by decide +kernel)

noncomputable def op256f (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x256f [0x48, 0x01, 0xC2]
    (add_r64_r64_effect_step 0x10000256f 0x48 0xc2 (by decide) (by decide))
    (add_r64_r64_effect_exact 0x10000256f 0x48 0xc2 (by decide) (by decide))

theorem pinned256f (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op256f wide).off (op256f wide).raw := by
  change Slice image 0x256f [0x48, 0x01, 0xC2]
  exact sectionAt (by decide +kernel)

noncomputable def op2572 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2572 [0x49, 0x83, 0xC5, 0x23]
    (add_r64_imm8_effect_step 0x100002572 0x49 0xc5 0x23 (by decide) (by decide) (by decide))
    (add_r64_imm8_effect_exact 0x100002572 0x49 0xc5 0x23 (by decide) (by decide) (by decide))

theorem pinned2572 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2572 wide).off (op2572 wide).raw := by
  change Slice image 0x2572 [0x49, 0x83, 0xC5, 0x23]
  exact sectionAt (by decide +kernel)

noncomputable def op2576 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2576 [0x4C, 0x89, 0x6D, 0xC8]
    (mov_m64_r64_effect_step_data 0x100002576 0x4c (by decide) 5 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x100002576 0x4c (by decide) 5 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))

theorem pinned2576 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2576 wide).off (op2576 wide).raw := by
  change Slice image 0x2576 [0x4C, 0x89, 0x6D, 0xC8]
  exact sectionAt (by decide +kernel)

noncomputable def op257a (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x257a [0x41, 0x83, 0xC7, 0xDD]
    (add_r32_imm8_rex_effect_step 0x10000257a 0x41 0xc7 0xdd (by decide) (by decide) (by decide))
    (add_r32_imm8_rex_effect_exact 0x10000257a 0x41 0xc7 0xdd (by decide) (by decide) (by decide))

theorem pinned257a (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op257a wide).off (op257a wide).raw := by
  change Slice image 0x257a [0x41, 0x83, 0xC7, 0xDD]
  exact sectionAt (by decide +kernel)

noncomputable def op257e [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x257e [0x44, 0x89, 0x7D, 0xD0]
    (mov_m32_r32_effect_step_data 0x10000257e 0x44 (by decide) 7 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
    (mov_m32_r32_effect_exact_data 0x10000257e 0x44 (by decide) 7 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))

theorem pinned257e [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op257e wide).off (op257e wide).raw := by
  change Slice image 0x257e [0x44, 0x89, 0x7D, 0xD0]
  exact sectionAt (by decide +kernel)

noncomputable def op2582 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2582 [0x4C, 0x01, 0xE0]
    (add_r64_r64_effect_step 0x100002582 0x4c 0xe0 (by decide) (by decide))
    (add_r64_r64_effect_exact 0x100002582 0x4c 0xe0 (by decide) (by decide))

theorem pinned2582 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2582 wide).off (op2582 wide).raw := by
  change Slice image 0x2582 [0x4C, 0x01, 0xE0]
  exact sectionAt (by decide +kernel)

noncomputable def op2585 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2585 [0x4C, 0x8D, 0x3C, 0x01]
    (lea_r64_effect_step 0x100002585 0x4c (by decide) 7 (.sib 1 (some 0) 0 .none) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100002585 0x4c (by decide) 7 (.sib 1 (some 0) 0 .none) (by decide) (by decide) (by decide))

theorem pinned2585 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2585 wide).off (op2585 wide).raw := by
  change Slice image 0x2585 [0x4C, 0x8D, 0x3C, 0x01]
  exact sectionAt (by decide +kernel)

noncomputable def op2589 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2589 [0x49, 0xFF, 0xC7]
    (inc_r64_effect_step 0x100002589 0x49 0xc7 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x100002589 0x49 0xc7 (by decide) (by decide) (by decide))

theorem pinned2589 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2589 wide).off (op2589 wide).raw := by
  change Slice image 0x2589 [0x49, 0xFF, 0xC7]
  exact sectionAt (by decide +kernel)

noncomputable def op258c [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x258c [0x48, 0x89, 0x55, 0x98]
    (mov_m64_r64_effect_step_data 0x10000258c 0x48 (by decide) 2 (.base 5 (.d8 0x98)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x10000258c 0x48 (by decide) 2 (.base 5 (.d8 0x98)) (by decide) (by decide) (by decide))

theorem pinned258c [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op258c wide).off (op258c wide).raw := by
  change Slice image 0x258c [0x48, 0x89, 0x55, 0x98]
  exact sectionAt (by decide +kernel)

noncomputable def op2590 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2590 [0x0F, 0xB6, 0x12]
    (movzx_r32_m8_effect_step_data 0x100002590 2 (.base 2 .none) (by decide) (by decide) (by decide))
    (movzx_r32_m8_effect_exact_data 0x100002590 2 (.base 2 .none) (by decide) (by decide) (by decide))

theorem pinned2590 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2590 wide).off (op2590 wide).raw := by
  change Slice image 0x2590 [0x0F, 0xB6, 0x12]
  exact sectionAt (by decide +kernel)

noncomputable def op2593 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2593 [0x48, 0x8D, 0x7D, 0xC8]
    (lea_r64_effect_step 0x100002593 0x48 (by decide) 7 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100002593 0x48 (by decide) 7 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))

theorem pinned2593 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2593 wide).off (op2593 wide).raw := by
  change Slice image 0x2593 [0x48, 0x8D, 0x7D, 0xC8]
  exact sectionAt (by decide +kernel)

noncomputable def op2597 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2597 [0x4C, 0x89, 0xFE]
    (mov_r64_r64_effect_step 0x100002597 0x4c 0xfe (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100002597 0x4c 0xfe (by decide) (by decide))

theorem pinned2597 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2597 wide).off (op2597 wide).raw := by
  change Slice image 0x2597 [0x4C, 0x89, 0xFE]
  exact sectionAt (by decide +kernel)

noncomputable def op259a [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x259a [0xE8, 0xBB, 0x09, 0x00, 0x00]
    (call_rel32_effect_step_data 0x10000259a 0x9bb (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x10000259a 0x9bb (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned259a [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op259a wide).off (op259a wide).raw := by
  change Slice image 0x259a [0xE8, 0xBB, 0x09, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op259f (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x259f [0x85, 0xC0]
    (test_r32_r32_effect_step 0x10000259f 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x10000259f 0xc0 (by decide))

theorem pinned259f (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op259f wide).off (op259f wide).raw := by
  change Slice image 0x259f [0x85, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op25a1 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x25a1 [0x0F, 0x84, 0xD0, 0x02, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000025a1)
      (jcc_rel32_effect_step 0x1000025a1 4 0x2d0) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000025a1)
      (jcc_rel32_effect_exact 0x1000025a1 4 0x2d0) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned25a1 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op25a1 wide).off (op25a1 wide).raw := by
  change Slice image 0x25a1 [0x0F, 0x84, 0xD0, 0x02, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op25a7 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x25a7 [0x44, 0x8B, 0x65, 0xD0]
    (mov_r32_m32_effect_step_data 0x1000025a7 0x44 (by decide) 4 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
    (mov_r32_m32_effect_exact_data 0x1000025a7 0x44 (by decide) 4 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))

theorem pinned25a7 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op25a7 wide).off (op25a7 wide).raw := by
  change Slice image 0x25a7 [0x44, 0x8B, 0x65, 0xD0]
  exact sectionAt (by decide +kernel)

noncomputable def op25ab (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x25ab [0x41, 0x83, 0xFC, 0x09]
    (cmp_r32_imm8_rex_effect_step 0x1000025ab 0x41 0xfc 0x9 (by decide) (by decide) (by decide))
    (cmp_r32_imm8_rex_effect_exact 0x1000025ab 0x41 0xfc 0x9 (by decide) (by decide) (by decide))

theorem pinned25ab (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op25ab wide).off (op25ab wide).raw := by
  change Slice image 0x25ab [0x41, 0x83, 0xFC, 0x09]
  exact sectionAt (by decide +kernel)

noncomputable def op25af [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x25af [0x0F, 0x82, 0xC2, 0x02, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000025af)
      (jcc_rel32_effect_step 0x1000025af 2 0x2c2) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000025af)
      (jcc_rel32_effect_exact 0x1000025af 2 0x2c2) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned25af [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op25af wide).off (op25af wide).raw := by
  change Slice image 0x25af [0x0F, 0x82, 0xC2, 0x02, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op25b5 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x25b5 [0x4C, 0x8B, 0x6D, 0xC8]
    (mov_r64_m64_effect_step_data 0x1000025b5 0x4c (by decide) 5 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x1000025b5 0x4c (by decide) 5 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))

theorem pinned25b5 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op25b5 wide).off (op25b5 wide).raw := by
  change Slice image 0x25b5 [0x4C, 0x8B, 0x6D, 0xC8]
  exact sectionAt (by decide +kernel)

noncomputable def op25b9 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x25b9 [0xBA, 0x09, 0x00, 0x00, 0x00]
    (mov_r32_imm32_effect_step 0x1000025b9 0xba (by decide) 0x9)
    (mov_r32_imm32_effect_exact 0x1000025b9 0xba (by decide) 0x9)

theorem pinned25b9 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op25b9 wide).off (op25b9 wide).raw := by
  change Slice image 0x25b9 [0xBA, 0x09, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op25be (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x25be [0x4C, 0x89, 0xEF]
    (mov_r64_r64_effect_step 0x1000025be 0x4c 0xef (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000025be 0x4c 0xef (by decide) (by decide))

theorem pinned25be (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op25be wide).off (op25be wide).raw := by
  change Slice image 0x25be [0x4C, 0x89, 0xEF]
  exact sectionAt (by decide +kernel)

noncomputable def op25c1 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x25c1 [0x48, 0x8D, 0x35, 0x84, 0x4B, 0x02, 0x00]
    (lea_r64_effect_step 0x1000025c1 0x48 (by decide) 6 (.rip 0x24b84) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000025c1 0x48 (by decide) 6 (.rip 0x24b84) (by decide) (by decide) (by decide))

theorem pinned25c1 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op25c1 wide).off (op25c1 wide).raw := by
  change Slice image 0x25c1 [0x48, 0x8D, 0x35, 0x84, 0x4B, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op25c8 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x25c8 [0xE8, 0xD1, 0xDA, 0xFF, 0xFF]
    (call_rel32_effect_step_data 0x1000025c8 0xffffdad1 (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x1000025c8 0xffffdad1 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned25c8 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op25c8 wide).off (op25c8 wide).raw := by
  change Slice image 0x25c8 [0xE8, 0xD1, 0xDA, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op25cd (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x25cd [0x85, 0xC0]
    (test_r32_r32_effect_step 0x1000025cd 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x1000025cd 0xc0 (by decide))

theorem pinned25cd (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op25cd wide).off (op25cd wide).raw := by
  change Slice image 0x25cd [0x85, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op25cf [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x25cf [0x0F, 0x85, 0xA2, 0x02, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000025cf)
      (jcc_rel32_effect_step 0x1000025cf 5 0x2a2) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000025cf)
      (jcc_rel32_effect_exact 0x1000025cf 5 0x2a2) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned25cf [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op25cf wide).off (op25cf wide).raw := by
  change Slice image 0x25cf [0x0F, 0x85, 0xA2, 0x02, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op25d5 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x25d5 [0x4C, 0x89, 0x7D, 0xA0]
    (mov_m64_r64_effect_step_data 0x1000025d5 0x4c (by decide) 7 (.base 5 (.d8 0xa0)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x1000025d5 0x4c (by decide) 7 (.base 5 (.d8 0xa0)) (by decide) (by decide) (by decide))

theorem pinned25d5 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op25d5 wide).off (op25d5 wide).raw := by
  change Slice image 0x25d5 [0x4C, 0x89, 0x7D, 0xA0]
  exact sectionAt (by decide +kernel)

noncomputable def op25d9 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x25d9 [0x41, 0x83, 0xC4, 0xF7]
    (add_r32_imm8_rex_effect_step 0x1000025d9 0x41 0xc4 0xf7 (by decide) (by decide) (by decide))
    (add_r32_imm8_rex_effect_exact 0x1000025d9 0x41 0xc4 0xf7 (by decide) (by decide) (by decide))

theorem pinned25d9 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op25d9 wide).off (op25d9 wide).raw := by
  change Slice image 0x25d9 [0x41, 0x83, 0xC4, 0xF7]
  exact sectionAt (by decide +kernel)

noncomputable def op25dd [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x25dd [0x4C, 0x8B, 0x7D, 0x90]
    (mov_r64_m64_effect_step_data 0x1000025dd 0x4c (by decide) 7 (.base 5 (.d8 0x90)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x1000025dd 0x4c (by decide) 7 (.base 5 (.d8 0x90)) (by decide) (by decide) (by decide))

theorem pinned25dd [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op25dd wide).off (op25dd wide).raw := by
  change Slice image 0x25dd [0x4C, 0x8B, 0x7D, 0x90]
  exact sectionAt (by decide +kernel)

noncomputable def op25e1 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x25e1 [0x4C, 0x89, 0xFF]
    (mov_r64_r64_effect_step 0x1000025e1 0x4c 0xff (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000025e1 0x4c 0xff (by decide) (by decide))

theorem pinned25e1 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op25e1 wide).off (op25e1 wide).raw := by
  change Slice image 0x25e1 [0x4C, 0x89, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op25e4 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x25e4 [0xE8, 0xDF, 0xDA, 0xFF, 0xFF]
    (call_rel32_effect_step_data 0x1000025e4 0xffffdadf (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x1000025e4 0xffffdadf (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned25e4 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op25e4 wide).off (op25e4 wide).raw := by
  change Slice image 0x25e4 [0xE8, 0xDF, 0xDA, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op25e9 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x25e9 [0x41, 0x29, 0xC4]
    (sub_r32_r32_rex_effect_step 0x1000025e9 0x41 0xc4 (by decide) (by decide))
    (sub_r32_r32_rex_effect_exact 0x1000025e9 0x41 0xc4 (by decide) (by decide))

theorem pinned25e9 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op25e9 wide).off (op25e9 wide).raw := by
  change Slice image 0x25e9 [0x41, 0x29, 0xC4]
  exact sectionAt (by decide +kernel)

noncomputable def op25ec [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x25ec [0x0F, 0x82, 0x85, 0x02, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000025ec)
      (jcc_rel32_effect_step 0x1000025ec 2 0x285) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000025ec)
      (jcc_rel32_effect_exact 0x1000025ec 2 0x285) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned25ec [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op25ec wide).off (op25ec wide).raw := by
  change Slice image 0x25ec [0x0F, 0x82, 0x85, 0x02, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op25f2 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x25f2 [0x49, 0x83, 0xC5, 0x09]
    (add_r64_imm8_effect_step 0x1000025f2 0x49 0xc5 0x9 (by decide) (by decide) (by decide))
    (add_r64_imm8_effect_exact 0x1000025f2 0x49 0xc5 0x9 (by decide) (by decide) (by decide))

theorem pinned25f2 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op25f2 wide).off (op25f2 wide).raw := by
  change Slice image 0x25f2 [0x49, 0x83, 0xC5, 0x09]
  exact sectionAt (by decide +kernel)

noncomputable def op25f6 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x25f6 [0x89, 0xC0]
    (mov_r32_r32_effect_step 0x1000025f6 0xc0 (by decide))
    (mov_r32_r32_effect_exact 0x1000025f6 0xc0 (by decide))

theorem pinned25f6 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op25f6 wide).off (op25f6 wide).raw := by
  change Slice image 0x25f6 [0x89, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op25f8 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x25f8 [0x4C, 0x89, 0xEF]
    (mov_r64_r64_effect_step 0x1000025f8 0x4c 0xef (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000025f8 0x4c 0xef (by decide) (by decide))

theorem pinned25f8 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op25f8 wide).off (op25f8 wide).raw := by
  change Slice image 0x25f8 [0x4C, 0x89, 0xEF]
  exact sectionAt (by decide +kernel)

noncomputable def op25fb (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x25fb [0x4C, 0x89, 0xFE]
    (mov_r64_r64_effect_step 0x1000025fb 0x4c 0xfe (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000025fb 0x4c 0xfe (by decide) (by decide))

theorem pinned25fb (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op25fb wide).off (op25fb wide).raw := by
  change Slice image 0x25fb [0x4C, 0x89, 0xFE]
  exact sectionAt (by decide +kernel)

noncomputable def op25fe (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x25fe [0x49, 0x89, 0xC7]
    (mov_r64_r64_effect_step 0x1000025fe 0x49 0xc7 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000025fe 0x49 0xc7 (by decide) (by decide))

theorem pinned25fe (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op25fe wide).off (op25fe wide).raw := by
  change Slice image 0x25fe [0x49, 0x89, 0xC7]
  exact sectionAt (by decide +kernel)

noncomputable def op2601 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2601 [0x48, 0x89, 0xC2]
    (mov_r64_r64_effect_step 0x100002601 0x48 0xc2 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100002601 0x48 0xc2 (by decide) (by decide))

theorem pinned2601 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2601 wide).off (op2601 wide).raw := by
  change Slice image 0x2601 [0x48, 0x89, 0xC2]
  exact sectionAt (by decide +kernel)

noncomputable def op2604 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2604 [0xE8, 0x95, 0xDA, 0xFF, 0xFF]
    (call_rel32_effect_step_data 0x100002604 0xffffda95 (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x100002604 0xffffda95 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned2604 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2604 wide).off (op2604 wide).raw := by
  change Slice image 0x2604 [0xE8, 0x95, 0xDA, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op2609 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2609 [0x85, 0xC0]
    (test_r32_r32_effect_step 0x100002609 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x100002609 0xc0 (by decide))

theorem pinned2609 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2609 wide).off (op2609 wide).raw := by
  change Slice image 0x2609 [0x85, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op260b [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x260b [0x0F, 0x85, 0x66, 0x02, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000260b)
      (jcc_rel32_effect_step 0x10000260b 5 0x266) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000260b)
      (jcc_rel32_effect_exact 0x10000260b 5 0x266) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned260b [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op260b wide).off (op260b wide).raw := by
  change Slice image 0x260b [0x0F, 0x85, 0x66, 0x02, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2611 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2611 [0x41, 0x83, 0xFC, 0x0E]
    (cmp_r32_imm8_rex_effect_step 0x100002611 0x41 0xfc 0xe (by decide) (by decide) (by decide))
    (cmp_r32_imm8_rex_effect_exact 0x100002611 0x41 0xfc 0xe (by decide) (by decide) (by decide))

theorem pinned2611 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2611 wide).off (op2611 wide).raw := by
  change Slice image 0x2611 [0x41, 0x83, 0xFC, 0x0E]
  exact sectionAt (by decide +kernel)

noncomputable def op2615 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2615 [0x0F, 0x82, 0x5C, 0x02, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100002615)
      (jcc_rel32_effect_step 0x100002615 2 0x25c) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100002615)
      (jcc_rel32_effect_exact 0x100002615 2 0x25c) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned2615 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2615 wide).off (op2615 wide).raw := by
  change Slice image 0x2615 [0x0F, 0x82, 0x5C, 0x02, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op261b (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x261b [0x4D, 0x01, 0xFD]
    (add_r64_r64_effect_step 0x10000261b 0x4d 0xfd (by decide) (by decide))
    (add_r64_r64_effect_exact 0x10000261b 0x4d 0xfd (by decide) (by decide))

theorem pinned261b (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op261b wide).off (op261b wide).raw := by
  change Slice image 0x261b [0x4D, 0x01, 0xFD]
  exact sectionAt (by decide +kernel)

noncomputable def op261e (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x261e [0xBA, 0x0E, 0x00, 0x00, 0x00]
    (mov_r32_imm32_effect_step 0x10000261e 0xba (by decide) 0xe)
    (mov_r32_imm32_effect_exact 0x10000261e 0xba (by decide) 0xe)

theorem pinned261e (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op261e wide).off (op261e wide).raw := by
  change Slice image 0x261e [0xBA, 0x0E, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2623 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2623 [0x4C, 0x89, 0xEF]
    (mov_r64_r64_effect_step 0x100002623 0x4c 0xef (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100002623 0x4c 0xef (by decide) (by decide))

theorem pinned2623 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2623 wide).off (op2623 wide).raw := by
  change Slice image 0x2623 [0x4C, 0x89, 0xEF]
  exact sectionAt (by decide +kernel)

noncomputable def op2626 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2626 [0x48, 0x8D, 0x35, 0xBE, 0x4A, 0x02, 0x00]
    (lea_r64_effect_step 0x100002626 0x48 (by decide) 6 (.rip 0x24abe) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100002626 0x48 (by decide) 6 (.rip 0x24abe) (by decide) (by decide) (by decide))

theorem pinned2626 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2626 wide).off (op2626 wide).raw := by
  change Slice image 0x2626 [0x48, 0x8D, 0x35, 0xBE, 0x4A, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op262d [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x262d [0xE8, 0x6C, 0xDA, 0xFF, 0xFF]
    (call_rel32_effect_step_data 0x10000262d 0xffffda6c (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x10000262d 0xffffda6c (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned262d [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op262d wide).off (op262d wide).raw := by
  change Slice image 0x262d [0xE8, 0x6C, 0xDA, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op2632 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2632 [0x85, 0xC0]
    (test_r32_r32_effect_step 0x100002632 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x100002632 0xc0 (by decide))

theorem pinned2632 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2632 wide).off (op2632 wide).raw := by
  change Slice image 0x2632 [0x85, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op2634 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2634 [0x0F, 0x85, 0x3D, 0x02, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100002634)
      (jcc_rel32_effect_step 0x100002634 5 0x23d) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100002634)
      (jcc_rel32_effect_exact 0x100002634 5 0x23d) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned2634 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2634 wide).off (op2634 wide).raw := by
  change Slice image 0x2634 [0x0F, 0x85, 0x3D, 0x02, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op263a (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x263a [0x49, 0x83, 0xC5, 0x0E]
    (add_r64_imm8_effect_step 0x10000263a 0x49 0xc5 0xe (by decide) (by decide) (by decide))
    (add_r64_imm8_effect_exact 0x10000263a 0x49 0xc5 0xe (by decide) (by decide) (by decide))

theorem pinned263a (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op263a wide).off (op263a wide).raw := by
  change Slice image 0x263a [0x49, 0x83, 0xC5, 0x0E]
  exact sectionAt (by decide +kernel)

noncomputable def op263e [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x263e [0x4C, 0x89, 0x6D, 0xC8]
    (mov_m64_r64_effect_step_data 0x10000263e 0x4c (by decide) 5 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x10000263e 0x4c (by decide) 5 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))

theorem pinned263e [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op263e wide).off (op263e wide).raw := by
  change Slice image 0x263e [0x4C, 0x89, 0x6D, 0xC8]
  exact sectionAt (by decide +kernel)

noncomputable def op2642 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2642 [0x41, 0x83, 0xC4, 0xF2]
    (add_r32_imm8_rex_effect_step 0x100002642 0x41 0xc4 0xf2 (by decide) (by decide) (by decide))
    (add_r32_imm8_rex_effect_exact 0x100002642 0x41 0xc4 0xf2 (by decide) (by decide) (by decide))

theorem pinned2642 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2642 wide).off (op2642 wide).raw := by
  change Slice image 0x2642 [0x41, 0x83, 0xC4, 0xF2]
  exact sectionAt (by decide +kernel)

noncomputable def op2646 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2646 [0x44, 0x89, 0x65, 0xD0]
    (mov_m32_r32_effect_step_data 0x100002646 0x44 (by decide) 4 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
    (mov_m32_r32_effect_exact_data 0x100002646 0x44 (by decide) 4 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))

theorem pinned2646 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2646 wide).off (op2646 wide).raw := by
  change Slice image 0x2646 [0x44, 0x89, 0x65, 0xD0]
  exact sectionAt (by decide +kernel)

noncomputable def op264a [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x264a [0x48, 0x8B, 0x45, 0xB8]
    (mov_r64_m64_effect_step_data 0x10000264a 0x48 (by decide) 0 (.base 5 (.d8 0xb8)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x10000264a 0x48 (by decide) 0 (.base 5 (.d8 0xb8)) (by decide) (by decide) (by decide))

theorem pinned264a [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op264a wide).off (op264a wide).raw := by
  change Slice image 0x264a [0x48, 0x8B, 0x45, 0xB8]
  exact sectionAt (by decide +kernel)

noncomputable def op264e [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x264e [0x8B, 0x10]
    (mov_r32_m32_low_effect_step_data 0x10000264e 2 (.base 0 .none) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x10000264e 2 (.base 0 .none) (by decide) (by decide) (by decide))

theorem pinned264e [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op264e wide).off (op264e wide).raw := by
  change Slice image 0x264e [0x8B, 0x10]
  exact sectionAt (by decide +kernel)

noncomputable def op2650 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2650 [0x48, 0x8D, 0x7D, 0xC8]
    (lea_r64_effect_step 0x100002650 0x48 (by decide) 7 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100002650 0x48 (by decide) 7 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))

theorem pinned2650 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2650 wide).off (op2650 wide).raw := by
  change Slice image 0x2650 [0x48, 0x8D, 0x7D, 0xC8]
  exact sectionAt (by decide +kernel)

noncomputable def op2654 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2654 [0x48, 0x8B, 0x75, 0xC0]
    (mov_r64_m64_effect_step_data 0x100002654 0x48 (by decide) 6 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x100002654 0x48 (by decide) 6 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide))

theorem pinned2654 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2654 wide).off (op2654 wide).raw := by
  change Slice image 0x2654 [0x48, 0x8B, 0x75, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op2658 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2658 [0xE8, 0xFD, 0x08, 0x00, 0x00]
    (call_rel32_effect_step_data 0x100002658 0x8fd (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x100002658 0x8fd (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned2658 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2658 wide).off (op2658 wide).raw := by
  change Slice image 0x2658 [0xE8, 0xFD, 0x08, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op265d (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x265d [0x85, 0xC0]
    (test_r32_r32_effect_step 0x10000265d 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x10000265d 0xc0 (by decide))

theorem pinned265d (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op265d wide).off (op265d wide).raw := by
  change Slice image 0x265d [0x85, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op265f [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x265f [0x0F, 0x84, 0x12, 0x02, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000265f)
      (jcc_rel32_effect_step 0x10000265f 4 0x212) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000265f)
      (jcc_rel32_effect_exact 0x10000265f 4 0x212) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned265f [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op265f wide).off (op265f wide).raw := by
  change Slice image 0x265f [0x0F, 0x84, 0x12, 0x02, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2665 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2665 [0x44, 0x8B, 0x7D, 0xD0]
    (mov_r32_m32_effect_step_data 0x100002665 0x44 (by decide) 7 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
    (mov_r32_m32_effect_exact_data 0x100002665 0x44 (by decide) 7 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))

theorem pinned2665 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2665 wide).off (op2665 wide).raw := by
  change Slice image 0x2665 [0x44, 0x8B, 0x7D, 0xD0]
  exact sectionAt (by decide +kernel)

noncomputable def op2669 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2669 [0x45, 0x85, 0xFF]
    (test_r32_r32_rex_effect_step 0x100002669 0x45 0xff (by decide) (by decide))
    (test_r32_r32_rex_effect_exact 0x100002669 0x45 0xff (by decide) (by decide))

theorem pinned2669 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2669 wide).off (op2669 wide).raw := by
  change Slice image 0x2669 [0x45, 0x85, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op266c [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x266c [0x0F, 0x84, 0x05, 0x02, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000266c)
      (jcc_rel32_effect_step 0x10000266c 4 0x205) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000266c)
      (jcc_rel32_effect_exact 0x10000266c 4 0x205) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned266c [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op266c wide).off (op266c wide).raw := by
  change Slice image 0x266c [0x0F, 0x84, 0x05, 0x02, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2672 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2672 [0x4C, 0x8B, 0x65, 0xC8]
    (mov_r64_m64_effect_step_data 0x100002672 0x4c (by decide) 4 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x100002672 0x4c (by decide) 4 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))

theorem pinned2672 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2672 wide).off (op2672 wide).raw := by
  change Slice image 0x2672 [0x4C, 0x8B, 0x65, 0xC8]
  exact sectionAt (by decide +kernel)

noncomputable def op2676 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2676 [0xBA, 0x01, 0x00, 0x00, 0x00]
    (mov_r32_imm32_effect_step 0x100002676 0xba (by decide) 0x1)
    (mov_r32_imm32_effect_exact 0x100002676 0xba (by decide) 0x1)

theorem pinned2676 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2676 wide).off (op2676 wide).raw := by
  change Slice image 0x2676 [0xBA, 0x01, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op267b (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x267b [0x4C, 0x89, 0xE7]
    (mov_r64_r64_effect_step 0x10000267b 0x4c 0xe7 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x10000267b 0x4c 0xe7 (by decide) (by decide))

theorem pinned267b (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op267b wide).off (op267b wide).raw := by
  change Slice image 0x267b [0x4C, 0x89, 0xE7]
  exact sectionAt (by decide +kernel)

noncomputable def op267e (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x267e [0x48, 0x8D, 0x35, 0xAB, 0x49, 0x02, 0x00]
    (lea_r64_effect_step 0x10000267e 0x48 (by decide) 6 (.rip 0x249ab) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x10000267e 0x48 (by decide) 6 (.rip 0x249ab) (by decide) (by decide) (by decide))

theorem pinned267e (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op267e wide).off (op267e wide).raw := by
  change Slice image 0x267e [0x48, 0x8D, 0x35, 0xAB, 0x49, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2685 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2685 [0xE8, 0x14, 0xDA, 0xFF, 0xFF]
    (call_rel32_effect_step_data 0x100002685 0xffffda14 (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x100002685 0xffffda14 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned2685 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2685 wide).off (op2685 wide).raw := by
  change Slice image 0x2685 [0xE8, 0x14, 0xDA, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op268a (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x268a [0x85, 0xC0]
    (test_r32_r32_effect_step 0x10000268a 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x10000268a 0xc0 (by decide))

theorem pinned268a (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op268a wide).off (op268a wide).raw := by
  change Slice image 0x268a [0x85, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op268c [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x268c [0x0F, 0x85, 0xE5, 0x01, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000268c)
      (jcc_rel32_effect_step 0x10000268c 5 0x1e5) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000268c)
      (jcc_rel32_effect_exact 0x10000268c 5 0x1e5) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned268c [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op268c wide).off (op268c wide).raw := by
  change Slice image 0x268c [0x0F, 0x85, 0xE5, 0x01, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2692 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2692 [0x41, 0x83, 0xFF, 0x2B]
    (cmp_r32_imm8_rex_effect_step 0x100002692 0x41 0xff 0x2b (by decide) (by decide) (by decide))
    (cmp_r32_imm8_rex_effect_exact 0x100002692 0x41 0xff 0x2b (by decide) (by decide) (by decide))

theorem pinned2692 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2692 wide).off (op2692 wide).raw := by
  change Slice image 0x2692 [0x41, 0x83, 0xFF, 0x2B]
  exact sectionAt (by decide +kernel)

noncomputable def op2696 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2696 [0x0F, 0x82, 0xDB, 0x01, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100002696)
      (jcc_rel32_effect_step 0x100002696 2 0x1db) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100002696)
      (jcc_rel32_effect_exact 0x100002696 2 0x1db) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned2696 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2696 wide).off (op2696 wide).raw := by
  change Slice image 0x2696 [0x0F, 0x82, 0xDB, 0x01, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op269c (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x269c [0x49, 0x8D, 0x7C, 0x24, 0x01]
    (lea_r64_effect_step 0x10000269c 0x49 (by decide) 7 (.sib 12 none 0 (.d8 0x1)) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x10000269c 0x49 (by decide) 7 (.sib 12 none 0 (.d8 0x1)) (by decide) (by decide) (by decide))

theorem pinned269c (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op269c wide).off (op269c wide).raw := by
  change Slice image 0x269c [0x49, 0x8D, 0x7C, 0x24, 0x01]
  exact sectionAt (by decide +kernel)

noncomputable def op26a1 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x26a1 [0xBA, 0x2A, 0x00, 0x00, 0x00]
    (mov_r32_imm32_effect_step 0x1000026a1 0xba (by decide) 0x2a)
    (mov_r32_imm32_effect_exact 0x1000026a1 0xba (by decide) 0x2a)

theorem pinned26a1 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op26a1 wide).off (op26a1 wide).raw := by
  change Slice image 0x26a1 [0xBA, 0x2A, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op26a6 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x26a6 [0x48, 0x89, 0x7D, 0xC0]
    (mov_m64_r64_effect_step_data 0x1000026a6 0x48 (by decide) 7 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x1000026a6 0x48 (by decide) 7 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide))

theorem pinned26a6 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op26a6 wide).off (op26a6 wide).raw := by
  change Slice image 0x26a6 [0x48, 0x89, 0x7D, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op26aa (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x26aa [0x48, 0x8D, 0x35, 0xB8, 0x4F, 0x02, 0x00]
    (lea_r64_effect_step 0x1000026aa 0x48 (by decide) 6 (.rip 0x24fb8) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000026aa 0x48 (by decide) 6 (.rip 0x24fb8) (by decide) (by decide) (by decide))

theorem pinned26aa (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op26aa wide).off (op26aa wide).raw := by
  change Slice image 0x26aa [0x48, 0x8D, 0x35, 0xB8, 0x4F, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op26b1 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x26b1 [0xE8, 0xE8, 0xD9, 0xFF, 0xFF]
    (call_rel32_effect_step_data 0x1000026b1 0xffffd9e8 (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x1000026b1 0xffffd9e8 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned26b1 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op26b1 wide).off (op26b1 wide).raw := by
  change Slice image 0x26b1 [0xE8, 0xE8, 0xD9, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op26b6 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x26b6 [0x85, 0xC0]
    (test_r32_r32_effect_step 0x1000026b6 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x1000026b6 0xc0 (by decide))

theorem pinned26b6 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op26b6 wide).off (op26b6 wide).raw := by
  change Slice image 0x26b6 [0x85, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op26b8 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x26b8 [0x0F, 0x85, 0xB9, 0x01, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000026b8)
      (jcc_rel32_effect_step 0x1000026b8 5 0x1b9) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000026b8)
      (jcc_rel32_effect_exact 0x1000026b8 5 0x1b9) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned26b8 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op26b8 wide).off (op26b8 wide).raw := by
  change Slice image 0x26b8 [0x0F, 0x85, 0xB9, 0x01, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op26be (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x26be [0x49, 0x83, 0xC4, 0x2B]
    (add_r64_imm8_effect_step 0x1000026be 0x49 0xc4 0x2b (by decide) (by decide) (by decide))
    (add_r64_imm8_effect_exact 0x1000026be 0x49 0xc4 0x2b (by decide) (by decide) (by decide))

theorem pinned26be (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op26be wide).off (op26be wide).raw := by
  change Slice image 0x26be [0x49, 0x83, 0xC4, 0x2B]
  exact sectionAt (by decide +kernel)

noncomputable def op26c2 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x26c2 [0x4C, 0x89, 0x65, 0xC8]
    (mov_m64_r64_effect_step_data 0x1000026c2 0x4c (by decide) 4 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x1000026c2 0x4c (by decide) 4 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))

theorem pinned26c2 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op26c2 wide).off (op26c2 wide).raw := by
  change Slice image 0x26c2 [0x4C, 0x89, 0x65, 0xC8]
  exact sectionAt (by decide +kernel)

noncomputable def op26c6 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x26c6 [0x41, 0x83, 0xC7, 0xD5]
    (add_r32_imm8_rex_effect_step 0x1000026c6 0x41 0xc7 0xd5 (by decide) (by decide) (by decide))
    (add_r32_imm8_rex_effect_exact 0x1000026c6 0x41 0xc7 0xd5 (by decide) (by decide) (by decide))

theorem pinned26c6 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op26c6 wide).off (op26c6 wide).raw := by
  change Slice image 0x26c6 [0x41, 0x83, 0xC7, 0xD5]
  exact sectionAt (by decide +kernel)

noncomputable def op26ca [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x26ca [0x44, 0x89, 0x7D, 0xD0]
    (mov_m32_r32_effect_step_data 0x1000026ca 0x44 (by decide) 7 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
    (mov_m32_r32_effect_exact_data 0x1000026ca 0x44 (by decide) 7 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))

theorem pinned26ca [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op26ca wide).off (op26ca wide).raw := by
  change Slice image 0x26ca [0x44, 0x89, 0x7D, 0xD0]
  exact sectionAt (by decide +kernel)

noncomputable def op26ce [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x26ce [0x48, 0x8B, 0x45, 0x98]
    (mov_r64_m64_effect_step_data 0x1000026ce 0x48 (by decide) 0 (.base 5 (.d8 0x98)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x1000026ce 0x48 (by decide) 0 (.base 5 (.d8 0x98)) (by decide) (by decide) (by decide))

theorem pinned26ce [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op26ce wide).off (op26ce wide).raw := by
  change Slice image 0x26ce [0x48, 0x8B, 0x45, 0x98]
  exact sectionAt (by decide +kernel)

noncomputable def op26d2 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x26d2 [0x0F, 0xB6, 0x10]
    (movzx_r32_m8_effect_step_data 0x1000026d2 2 (.base 0 .none) (by decide) (by decide) (by decide))
    (movzx_r32_m8_effect_exact_data 0x1000026d2 2 (.base 0 .none) (by decide) (by decide) (by decide))

theorem pinned26d2 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op26d2 wide).off (op26d2 wide).raw := by
  change Slice image 0x26d2 [0x0F, 0xB6, 0x10]
  exact sectionAt (by decide +kernel)

noncomputable def op26d5 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x26d5 [0x48, 0x8D, 0x7D, 0xC8]
    (lea_r64_effect_step 0x1000026d5 0x48 (by decide) 7 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000026d5 0x48 (by decide) 7 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))

theorem pinned26d5 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op26d5 wide).off (op26d5 wide).raw := by
  change Slice image 0x26d5 [0x48, 0x8D, 0x7D, 0xC8]
  exact sectionAt (by decide +kernel)

noncomputable def op26d9 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x26d9 [0x48, 0x8B, 0x75, 0xA0]
    (mov_r64_m64_effect_step_data 0x1000026d9 0x48 (by decide) 6 (.base 5 (.d8 0xa0)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x1000026d9 0x48 (by decide) 6 (.base 5 (.d8 0xa0)) (by decide) (by decide) (by decide))

theorem pinned26d9 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op26d9 wide).off (op26d9 wide).raw := by
  change Slice image 0x26d9 [0x48, 0x8B, 0x75, 0xA0]
  exact sectionAt (by decide +kernel)

noncomputable def op26dd [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x26dd [0xE8, 0x78, 0x08, 0x00, 0x00]
    (call_rel32_effect_step_data 0x1000026dd 0x878 (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x1000026dd 0x878 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned26dd [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op26dd wide).off (op26dd wide).raw := by
  change Slice image 0x26dd [0xE8, 0x78, 0x08, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op26e2 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x26e2 [0x85, 0xC0]
    (test_r32_r32_effect_step 0x1000026e2 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x1000026e2 0xc0 (by decide))

theorem pinned26e2 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op26e2 wide).off (op26e2 wide).raw := by
  change Slice image 0x26e2 [0x85, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op26e4 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x26e4 [0x0F, 0x84, 0x8D, 0x01, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000026e4)
      (jcc_rel32_effect_step 0x1000026e4 4 0x18d) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000026e4)
      (jcc_rel32_effect_exact 0x1000026e4 4 0x18d) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned26e4 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op26e4 wide).off (op26e4 wide).raw := by
  change Slice image 0x26e4 [0x0F, 0x84, 0x8D, 0x01, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op26ea [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x26ea [0x44, 0x8B, 0x7D, 0xD0]
    (mov_r32_m32_effect_step_data 0x1000026ea 0x44 (by decide) 7 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
    (mov_r32_m32_effect_exact_data 0x1000026ea 0x44 (by decide) 7 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))

theorem pinned26ea [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op26ea wide).off (op26ea wide).raw := by
  change Slice image 0x26ea [0x44, 0x8B, 0x7D, 0xD0]
  exact sectionAt (by decide +kernel)

noncomputable def op26ee (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x26ee [0x41, 0x83, 0xFF, 0x0A]
    (cmp_r32_imm8_rex_effect_step 0x1000026ee 0x41 0xff 0xa (by decide) (by decide) (by decide))
    (cmp_r32_imm8_rex_effect_exact 0x1000026ee 0x41 0xff 0xa (by decide) (by decide) (by decide))

theorem pinned26ee (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op26ee wide).off (op26ee wide).raw := by
  change Slice image 0x26ee [0x41, 0x83, 0xFF, 0x0A]
  exact sectionAt (by decide +kernel)

noncomputable def op26f2 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x26f2 [0x0F, 0x82, 0x7F, 0x01, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000026f2)
      (jcc_rel32_effect_step 0x1000026f2 2 0x17f) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000026f2)
      (jcc_rel32_effect_exact 0x1000026f2 2 0x17f) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned26f2 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op26f2 wide).off (op26f2 wide).raw := by
  change Slice image 0x26f2 [0x0F, 0x82, 0x7F, 0x01, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op26f8 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x26f8 [0x4C, 0x8B, 0x65, 0xC8]
    (mov_r64_m64_effect_step_data 0x1000026f8 0x4c (by decide) 4 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x1000026f8 0x4c (by decide) 4 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))

theorem pinned26f8 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op26f8 wide).off (op26f8 wide).raw := by
  change Slice image 0x26f8 [0x4C, 0x8B, 0x65, 0xC8]
  exact sectionAt (by decide +kernel)

noncomputable def op26fc (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x26fc [0xBA, 0x0A, 0x00, 0x00, 0x00]
    (mov_r32_imm32_effect_step 0x1000026fc 0xba (by decide) 0xa)
    (mov_r32_imm32_effect_exact 0x1000026fc 0xba (by decide) 0xa)

theorem pinned26fc (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op26fc wide).off (op26fc wide).raw := by
  change Slice image 0x26fc [0xBA, 0x0A, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2701 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2701 [0x4C, 0x89, 0xE7]
    (mov_r64_r64_effect_step 0x100002701 0x4c 0xe7 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100002701 0x4c 0xe7 (by decide) (by decide))

theorem pinned2701 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2701 wide).off (op2701 wide).raw := by
  change Slice image 0x2701 [0x4C, 0x89, 0xE7]
  exact sectionAt (by decide +kernel)

noncomputable def op2704 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2704 [0x48, 0x8D, 0x35, 0x09, 0x4C, 0x02, 0x00]
    (lea_r64_effect_step 0x100002704 0x48 (by decide) 6 (.rip 0x24c09) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100002704 0x48 (by decide) 6 (.rip 0x24c09) (by decide) (by decide) (by decide))

theorem pinned2704 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2704 wide).off (op2704 wide).raw := by
  change Slice image 0x2704 [0x48, 0x8D, 0x35, 0x09, 0x4C, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op270b [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x270b [0xE8, 0x8E, 0xD9, 0xFF, 0xFF]
    (call_rel32_effect_step_data 0x10000270b 0xffffd98e (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x10000270b 0xffffd98e (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned270b [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op270b wide).off (op270b wide).raw := by
  change Slice image 0x270b [0xE8, 0x8E, 0xD9, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op2710 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2710 [0x85, 0xC0]
    (test_r32_r32_effect_step 0x100002710 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x100002710 0xc0 (by decide))

theorem pinned2710 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2710 wide).off (op2710 wide).raw := by
  change Slice image 0x2710 [0x85, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op2712 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2712 [0x0F, 0x85, 0x5F, 0x01, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100002712)
      (jcc_rel32_effect_step 0x100002712 5 0x15f) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100002712)
      (jcc_rel32_effect_exact 0x100002712 5 0x15f) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned2712 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2712 wide).off (op2712 wide).raw := by
  change Slice image 0x2712 [0x0F, 0x85, 0x5F, 0x01, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2718 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2718 [0x49, 0x83, 0xC4, 0x0A]
    (add_r64_imm8_effect_step 0x100002718 0x49 0xc4 0xa (by decide) (by decide) (by decide))
    (add_r64_imm8_effect_exact 0x100002718 0x49 0xc4 0xa (by decide) (by decide) (by decide))

theorem pinned2718 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2718 wide).off (op2718 wide).raw := by
  change Slice image 0x2718 [0x49, 0x83, 0xC4, 0x0A]
  exact sectionAt (by decide +kernel)

noncomputable def op271c [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x271c [0x4C, 0x89, 0x65, 0xC8]
    (mov_m64_r64_effect_step_data 0x10000271c 0x4c (by decide) 4 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x10000271c 0x4c (by decide) 4 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))

theorem pinned271c [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op271c wide).off (op271c wide).raw := by
  change Slice image 0x271c [0x4C, 0x89, 0x65, 0xC8]
  exact sectionAt (by decide +kernel)

noncomputable def op2720 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2720 [0x41, 0x83, 0xC7, 0xF6]
    (add_r32_imm8_rex_effect_step 0x100002720 0x41 0xc7 0xf6 (by decide) (by decide) (by decide))
    (add_r32_imm8_rex_effect_exact 0x100002720 0x41 0xc7 0xf6 (by decide) (by decide) (by decide))

theorem pinned2720 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2720 wide).off (op2720 wide).raw := by
  change Slice image 0x2720 [0x41, 0x83, 0xC7, 0xF6]
  exact sectionAt (by decide +kernel)

noncomputable def op2724 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2724 [0x44, 0x89, 0x7D, 0xD0]
    (mov_m32_r32_effect_step_data 0x100002724 0x44 (by decide) 7 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
    (mov_m32_r32_effect_exact_data 0x100002724 0x44 (by decide) 7 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))

theorem pinned2724 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2724 wide).off (op2724 wide).raw := by
  change Slice image 0x2724 [0x44, 0x89, 0x7D, 0xD0]
  exact sectionAt (by decide +kernel)

noncomputable def op2728 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2728 [0x48, 0x8D, 0x7D, 0xC8]
    (lea_r64_effect_step 0x100002728 0x48 (by decide) 7 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100002728 0x48 (by decide) 7 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))

theorem pinned2728 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2728 wide).off (op2728 wide).raw := by
  change Slice image 0x2728 [0x48, 0x8D, 0x7D, 0xC8]
  exact sectionAt (by decide +kernel)

noncomputable def op272c (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x272c [0xBE, 0x00, 0x40, 0x00, 0x00]
    (mov_r32_imm32_effect_step 0x10000272c 0xbe (by decide) 0x4000)
    (mov_r32_imm32_effect_exact 0x10000272c 0xbe (by decide) 0x4000)

theorem pinned272c (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op272c wide).off (op272c wide).raw := by
  change Slice image 0x272c [0xBE, 0x00, 0x40, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2731 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2731 [0xBA, 0x01, 0x00, 0x00, 0x00]
    (mov_r32_imm32_effect_step 0x100002731 0xba (by decide) 0x1)
    (mov_r32_imm32_effect_exact 0x100002731 0xba (by decide) 0x1)

theorem pinned2731 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2731 wide).off (op2731 wide).raw := by
  change Slice image 0x2731 [0xBA, 0x01, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2736 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2736 [0xE8, 0x20, 0x03, 0x00, 0x00]
    (call_rel32_effect_step_data 0x100002736 0x320 (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x100002736 0x320 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned2736 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2736 wide).off (op2736 wide).raw := by
  change Slice image 0x2736 [0xE8, 0x20, 0x03, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op273b (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x273b [0x85, 0xC0]
    (test_r32_r32_effect_step 0x10000273b 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x10000273b 0xc0 (by decide))

theorem pinned273b (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op273b wide).off (op273b wide).raw := by
  change Slice image 0x273b [0x85, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op273d [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x273d [0x0F, 0x84, 0x34, 0x01, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000273d)
      (jcc_rel32_effect_step 0x10000273d 4 0x134) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000273d)
      (jcc_rel32_effect_exact 0x10000273d 4 0x134) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned273d [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op273d wide).off (op273d wide).raw := by
  change Slice image 0x273d [0x0F, 0x84, 0x34, 0x01, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2743 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2743 [0x44, 0x8B, 0x7D, 0xD0]
    (mov_r32_m32_effect_step_data 0x100002743 0x44 (by decide) 7 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
    (mov_r32_m32_effect_exact_data 0x100002743 0x44 (by decide) 7 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))

theorem pinned2743 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2743 wide).off (op2743 wide).raw := by
  change Slice image 0x2743 [0x44, 0x8B, 0x7D, 0xD0]
  exact sectionAt (by decide +kernel)

noncomputable def op2747 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2747 [0x45, 0x85, 0xFF]
    (test_r32_r32_rex_effect_step 0x100002747 0x45 0xff (by decide) (by decide))
    (test_r32_r32_rex_effect_exact 0x100002747 0x45 0xff (by decide) (by decide))

theorem pinned2747 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2747 wide).off (op2747 wide).raw := by
  change Slice image 0x2747 [0x45, 0x85, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op274a [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x274a [0x0F, 0x84, 0x27, 0x01, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000274a)
      (jcc_rel32_effect_step 0x10000274a 4 0x127) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000274a)
      (jcc_rel32_effect_exact 0x10000274a 4 0x127) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned274a [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op274a wide).off (op274a wide).raw := by
  change Slice image 0x274a [0x0F, 0x84, 0x27, 0x01, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2750 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2750 [0x4C, 0x8B, 0x6D, 0xC8]
    (mov_r64_m64_effect_step_data 0x100002750 0x4c (by decide) 5 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x100002750 0x4c (by decide) 5 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))

theorem pinned2750 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2750 wide).off (op2750 wide).raw := by
  change Slice image 0x2750 [0x4C, 0x8B, 0x6D, 0xC8]
  exact sectionAt (by decide +kernel)

noncomputable def op2754 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2754 [0xBA, 0x01, 0x00, 0x00, 0x00]
    (mov_r32_imm32_effect_step 0x100002754 0xba (by decide) 0x1)
    (mov_r32_imm32_effect_exact 0x100002754 0xba (by decide) 0x1)

theorem pinned2754 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2754 wide).off (op2754 wide).raw := by
  change Slice image 0x2754 [0xBA, 0x01, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2759 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2759 [0x4C, 0x89, 0xEF]
    (mov_r64_r64_effect_step 0x100002759 0x4c 0xef (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100002759 0x4c 0xef (by decide) (by decide))

theorem pinned2759 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2759 wide).off (op2759 wide).raw := by
  change Slice image 0x2759 [0x4C, 0x89, 0xEF]
  exact sectionAt (by decide +kernel)

noncomputable def op275c (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x275c [0x48, 0x8D, 0x35, 0xCD, 0x48, 0x02, 0x00]
    (lea_r64_effect_step 0x10000275c 0x48 (by decide) 6 (.rip 0x248cd) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x10000275c 0x48 (by decide) 6 (.rip 0x248cd) (by decide) (by decide) (by decide))

theorem pinned275c (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op275c wide).off (op275c wide).raw := by
  change Slice image 0x275c [0x48, 0x8D, 0x35, 0xCD, 0x48, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2763 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2763 [0xE8, 0x36, 0xD9, 0xFF, 0xFF]
    (call_rel32_effect_step_data 0x100002763 0xffffd936 (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x100002763 0xffffd936 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned2763 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2763 wide).off (op2763 wide).raw := by
  change Slice image 0x2763 [0xE8, 0x36, 0xD9, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op2768 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2768 [0x85, 0xC0]
    (test_r32_r32_effect_step 0x100002768 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x100002768 0xc0 (by decide))

theorem pinned2768 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2768 wide).off (op2768 wide).raw := by
  change Slice image 0x2768 [0x85, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op276a [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x276a [0x0F, 0x85, 0x07, 0x01, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000276a)
      (jcc_rel32_effect_step 0x10000276a 5 0x107) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000276a)
      (jcc_rel32_effect_exact 0x10000276a 5 0x107) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned276a [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op276a wide).off (op276a wide).raw := by
  change Slice image 0x276a [0x0F, 0x85, 0x07, 0x01, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2770 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2770 [0x49, 0xFF, 0xC5]
    (inc_r64_effect_step 0x100002770 0x49 0xc5 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x100002770 0x49 0xc5 (by decide) (by decide) (by decide))

theorem pinned2770 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2770 wide).off (op2770 wide).raw := by
  change Slice image 0x2770 [0x49, 0xFF, 0xC5]
  exact sectionAt (by decide +kernel)

noncomputable def op2773 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2773 [0x4C, 0x89, 0x6D, 0xC8]
    (mov_m64_r64_effect_step_data 0x100002773 0x4c (by decide) 5 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x100002773 0x4c (by decide) 5 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))

theorem pinned2773 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2773 wide).off (op2773 wide).raw := by
  change Slice image 0x2773 [0x4C, 0x89, 0x6D, 0xC8]
  exact sectionAt (by decide +kernel)

noncomputable def op2777 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2777 [0x41, 0xFF, 0xCF]
    (dec_r32_rex_effect_step 0x100002777 0x41 0xcf (by decide) (by decide) (by decide))
    (dec_r32_rex_effect_exact 0x100002777 0x41 0xcf (by decide) (by decide) (by decide))

theorem pinned2777 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2777 wide).off (op2777 wide).raw := by
  change Slice image 0x2777 [0x41, 0xFF, 0xCF]
  exact sectionAt (by decide +kernel)

noncomputable def op277a [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x277a [0x44, 0x89, 0x7D, 0xD0]
    (mov_m32_r32_effect_step_data 0x10000277a 0x44 (by decide) 7 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
    (mov_m32_r32_effect_exact_data 0x10000277a 0x44 (by decide) 7 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))

theorem pinned277a [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op277a wide).off (op277a wide).raw := by
  change Slice image 0x277a [0x44, 0x89, 0x7D, 0xD0]
  exact sectionAt (by decide +kernel)

noncomputable def op277e (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x277e [0x4D, 0x89, 0xEC]
    (mov_r64_r64_effect_step 0x10000277e 0x4d 0xec (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x10000277e 0x4d 0xec (by decide) (by decide))

theorem pinned277e (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op277e wide).off (op277e wide).raw := by
  change Slice image 0x277e [0x4D, 0x89, 0xEC]
  exact sectionAt (by decide +kernel)

noncomputable def op2781 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2781 [0x48, 0x8B, 0x75, 0xC0]
    (mov_r64_m64_effect_step_data 0x100002781 0x48 (by decide) 6 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x100002781 0x48 (by decide) 6 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide))

theorem pinned2781 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2781 wide).off (op2781 wide).raw := by
  change Slice image 0x2781 [0x48, 0x8B, 0x75, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op2785 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2785 [0x49, 0x29, 0xF4]
    (sub_r64_r64_effect_step 0x100002785 0x49 0xf4 (by decide) (by decide))
    (sub_r64_r64_effect_exact 0x100002785 0x49 0xf4 (by decide) (by decide))

theorem pinned2785 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2785 wide).off (op2785 wide).raw := by
  change Slice image 0x2785 [0x49, 0x29, 0xF4]
  exact sectionAt (by decide +kernel)

noncomputable def op2788 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2788 [0x44, 0x89, 0xE2]
    (mov_r32_r32_rex_effect_step 0x100002788 0x44 0xe2 (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x100002788 0x44 0xe2 (by decide) (by decide))

theorem pinned2788 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2788 wide).off (op2788 wide).raw := by
  change Slice image 0x2788 [0x44, 0x89, 0xE2]
  exact sectionAt (by decide +kernel)

noncomputable def op278b [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x278b [0x8B, 0x3D, 0x9F, 0x3F, 0x46, 0x00]
    (mov_r32_m32_low_effect_step_data 0x10000278b 7 (.rip 0x463f9f) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x10000278b 7 (.rip 0x463f9f) (by decide) (by decide) (by decide))

theorem pinned278b [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op278b wide).off (op278b wide).raw := by
  change Slice image 0x278b [0x8B, 0x3D, 0x9F, 0x3F, 0x46, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2791 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2791 [0xB8, 0x00, 0x00, 0x40, 0x00]
    (mov_r32_imm32_effect_step 0x100002791 0xb8 (by decide) 0x400000)
    (mov_r32_imm32_effect_exact 0x100002791 0xb8 (by decide) 0x400000)

theorem pinned2791 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2791 wide).off (op2791 wide).raw := by
  change Slice image 0x2791 [0xB8, 0x00, 0x00, 0x40, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2796 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2796 [0x48, 0x29, 0xF8]
    (sub_r64_r64_effect_step 0x100002796 0x48 0xf8 (by decide) (by decide))
    (sub_r64_r64_effect_exact 0x100002796 0x48 0xf8 (by decide) (by decide))

theorem pinned2796 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2796 wide).off (op2796 wide).raw := by
  change Slice image 0x2796 [0x48, 0x29, 0xF8]
  exact sectionAt (by decide +kernel)

noncomputable def op2799 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2799 [0x48, 0x39, 0xD0]
    (cmp_r64_r64_effect_step 0x100002799 0x48 0xd0 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x100002799 0x48 0xd0 (by decide) (by decide))

theorem pinned2799 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2799 wide).off (op2799 wide).raw := by
  change Slice image 0x2799 [0x48, 0x39, 0xD0]
  exact sectionAt (by decide +kernel)

noncomputable def op279c [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x279c [0x0F, 0x82, 0xD5, 0x00, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000279c)
      (jcc_rel32_effect_step 0x10000279c 2 0xd5) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000279c)
      (jcc_rel32_effect_exact 0x10000279c 2 0xd5) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned279c [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op279c wide).off (op279c wide).raw := by
  change Slice image 0x279c [0x0F, 0x82, 0xD5, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op27a2 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x27a2 [0x48, 0x8D, 0x05, 0x97, 0x3F, 0x46, 0x00]
    (lea_r64_effect_step 0x1000027a2 0x48 (by decide) 0 (.rip 0x463f97) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000027a2 0x48 (by decide) 0 (.rip 0x463f97) (by decide) (by decide) (by decide))

theorem pinned27a2 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op27a2 wide).off (op27a2 wide).raw := by
  change Slice image 0x27a2 [0x48, 0x8D, 0x05, 0x97, 0x3F, 0x46, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op27a9 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x27a9 [0x48, 0x01, 0xC7]
    (add_r64_r64_effect_step 0x1000027a9 0x48 0xc7 (by decide) (by decide))
    (add_r64_r64_effect_exact 0x1000027a9 0x48 0xc7 (by decide) (by decide))

theorem pinned27a9 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op27a9 wide).off (op27a9 wide).raw := by
  change Slice image 0x27a9 [0x48, 0x01, 0xC7]
  exact sectionAt (by decide +kernel)

noncomputable def op27ac [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x27ac [0xE8, 0x6E, 0xD8, 0xFF, 0xFF]
    (call_rel32_effect_step_data 0x1000027ac 0xffffd86e (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x1000027ac 0xffffd86e (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned27ac [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op27ac wide).off (op27ac wide).raw := by
  change Slice image 0x27ac [0xE8, 0x6E, 0xD8, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op27b1 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x27b1 [0x44, 0x01, 0x25, 0x78, 0x3F, 0x46, 0x00]
    (add_m32_r32_rex_effect_step_data 0x1000027b1 0x44 (by decide) 4 (.rip 0x463f78) (by decide) (by decide) (by decide))
    (add_m32_r32_rex_effect_exact_data 0x1000027b1 0x44 (by decide) 4 (.rip 0x463f78) (by decide) (by decide) (by decide))

theorem pinned27b1 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op27b1 wide).off (op27b1 wide).raw := by
  change Slice image 0x27b1 [0x44, 0x01, 0x25, 0x78, 0x3F, 0x46, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op27b8 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x27b8 [0x4C, 0x8B, 0x65, 0xA8]
    (mov_r64_m64_effect_step_data 0x1000027b8 0x4c (by decide) 4 (.base 5 (.d8 0xa8)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x1000027b8 0x4c (by decide) 4 (.base 5 (.d8 0xa8)) (by decide) (by decide) (by decide))

theorem pinned27b8 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op27b8 wide).off (op27b8 wide).raw := by
  change Slice image 0x27b8 [0x4C, 0x8B, 0x65, 0xA8]
  exact sectionAt (by decide +kernel)

noncomputable def op27bc [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x27bc [0x48, 0x8B, 0x55, 0xB0]
    (mov_r64_m64_effect_step_data 0x1000027bc 0x48 (by decide) 2 (.base 5 (.d8 0xb0)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x1000027bc 0x48 (by decide) 2 (.base 5 (.d8 0xb0)) (by decide) (by decide) (by decide))

theorem pinned27bc [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op27bc wide).off (op27bc wide).raw := by
  change Slice image 0x27bc [0x48, 0x8B, 0x55, 0xB0]
  exact sectionAt (by decide +kernel)

noncomputable def op27c0 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x27c0 [0x48, 0xFF, 0xC2]
    (inc_r64_effect_step 0x1000027c0 0x48 0xc2 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x1000027c0 0x48 0xc2 (by decide) (by decide) (by decide))

theorem pinned27c0 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op27c0 wide).off (op27c0 wide).raw := by
  change Slice image 0x27c0 [0x48, 0xFF, 0xC2]
  exact sectionAt (by decide +kernel)

noncomputable def op27c3 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x27c3 [0x0F, 0xB6, 0x05, 0xE6, 0x3E, 0x36, 0x00]
    (movzx_r32_m8_effect_step_data 0x1000027c3 0 (.rip 0x363ee6) (by decide) (by decide) (by decide))
    (movzx_r32_m8_effect_exact_data 0x1000027c3 0 (.rip 0x363ee6) (by decide) (by decide) (by decide))

theorem pinned27c3 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op27c3 wide).off (op27c3 wide).raw := by
  change Slice image 0x27c3 [0x0F, 0xB6, 0x05, 0xE6, 0x3E, 0x36, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op27ca [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x27ca [0x48, 0x8B, 0x4D, 0xB8]
    (mov_r64_m64_effect_step_data 0x1000027ca 0x48 (by decide) 1 (.base 5 (.d8 0xb8)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x1000027ca 0x48 (by decide) 1 (.base 5 (.d8 0xb8)) (by decide) (by decide) (by decide))

theorem pinned27ca [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op27ca wide).off (op27ca wide).raw := by
  change Slice image 0x27ca [0x48, 0x8B, 0x4D, 0xB8]
  exact sectionAt (by decide +kernel)

noncomputable def op27ce (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x27ce [0x48, 0x83, 0xC1, 0x10]
    (add_r64_imm8_effect_step 0x1000027ce 0x48 0xc1 0x10 (by decide) (by decide) (by decide))
    (add_r64_imm8_effect_exact 0x1000027ce 0x48 0xc1 0x10 (by decide) (by decide) (by decide))

theorem pinned27ce (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op27ce wide).off (op27ce wide).raw := by
  change Slice image 0x27ce [0x48, 0x83, 0xC1, 0x10]
  exact sectionAt (by decide +kernel)

noncomputable def op27d2 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x27d2 [0x48, 0x39, 0xC2]
    (cmp_r64_r64_effect_step 0x1000027d2 0x48 0xc2 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x1000027d2 0x48 0xc2 (by decide) (by decide))

theorem pinned27d2 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op27d2 wide).off (op27d2 wide).raw := by
  change Slice image 0x27d2 [0x48, 0x39, 0xC2]
  exact sectionAt (by decide +kernel)

noncomputable def op27d5 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x27d5 [0x0F, 0x82, 0x87, 0xFC, 0xFF, 0xFF]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000027d5)
      (jcc_rel32_effect_step 0x1000027d5 2 0xfffffc87) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000027d5)
      (jcc_rel32_effect_exact 0x1000027d5 2 0xfffffc87) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned27d5 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op27d5 wide).off (op27d5 wide).raw := by
  change Slice image 0x27d5 [0x0F, 0x82, 0x87, 0xFC, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op27db [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x27db [0xE9, 0x84, 0x00, 0x00, 0x00]
    (jmp_rel32_effect_step_data 0x1000027db 0x84 (Nat.lt_of_lt_of_le (by decide) wide))
    (jmp_rel32_effect_exact_data 0x1000027db 0x84 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned27db [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op27db wide).off (op27db wide).raw := by
  change Slice image 0x27db [0xE9, 0x84, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op27e0 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x27e0 [0x41, 0x81, 0xFE, 0x54, 0x02, 0x00, 0x00]
    (cmp_r32_imm32_rex_effect_step 0x1000027e0 0x41 0xfe 0x254 (by decide) (by decide) (by decide))
    (cmp_r32_imm32_rex_effect_exact 0x1000027e0 0x41 0xfe 0x254 (by decide) (by decide) (by decide))

theorem pinned27e0 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op27e0 wide).off (op27e0 wide).raw := by
  change Slice image 0x27e0 [0x41, 0x81, 0xFE, 0x54, 0x02, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op27e7 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x27e7 [0x0F, 0x82, 0x8A, 0x00, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000027e7)
      (jcc_rel32_effect_step 0x1000027e7 2 0x8a) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000027e7)
      (jcc_rel32_effect_exact 0x1000027e7 2 0x8a) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned27e7 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op27e7 wide).off (op27e7 wide).raw := by
  change Slice image 0x27e7 [0x0F, 0x82, 0x8A, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op27ed (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x27ed [0x48, 0x8D, 0x35, 0x7C, 0x58, 0x02, 0x00]
    (lea_r64_effect_step 0x1000027ed 0x48 (by decide) 6 (.rip 0x2587c) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000027ed 0x48 (by decide) 6 (.rip 0x2587c) (by decide) (by decide) (by decide))

theorem pinned27ed (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op27ed wide).off (op27ed wide).raw := by
  change Slice image 0x27ed [0x48, 0x8D, 0x35, 0x7C, 0x58, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op27f4 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x27f4 [0xBA, 0x54, 0x02, 0x00, 0x00]
    (mov_r32_imm32_effect_step 0x1000027f4 0xba (by decide) 0x254)
    (mov_r32_imm32_effect_exact 0x1000027f4 0xba (by decide) 0x254)

theorem pinned27f4 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op27f4 wide).off (op27f4 wide).raw := by
  change Slice image 0x27f4 [0xBA, 0x54, 0x02, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op27f9 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x27f9 [0x4C, 0x89, 0xE7]
    (mov_r64_r64_effect_step 0x1000027f9 0x4c 0xe7 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000027f9 0x4c 0xe7 (by decide) (by decide))

theorem pinned27f9 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op27f9 wide).off (op27f9 wide).raw := by
  change Slice image 0x27f9 [0x4C, 0x89, 0xE7]
  exact sectionAt (by decide +kernel)

noncomputable def op27fc [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x27fc [0xE8, 0x9D, 0xD8, 0xFF, 0xFF]
    (call_rel32_effect_step_data 0x1000027fc 0xffffd89d (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x1000027fc 0xffffd89d (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned27fc [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op27fc wide).off (op27fc wide).raw := by
  change Slice image 0x27fc [0xE8, 0x9D, 0xD8, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op2801 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2801 [0x85, 0xC0]
    (test_r32_r32_effect_step 0x100002801 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x100002801 0xc0 (by decide))

theorem pinned2801 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2801 wide).off (op2801 wide).raw := by
  change Slice image 0x2801 [0x85, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op2803 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2803 [0x75, 0x72]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100002803)
      (jcc_rel8_effect_step 0x100002803 5 0x72) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100002803)
      (jcc_rel8_effect_exact 0x100002803 5 0x72) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned2803 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2803 wide).off (op2803 wide).raw := by
  change Slice image 0x2803 [0x75, 0x72]
  exact sectionAt (by decide +kernel)

noncomputable def op2805 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2805 [0x49, 0x8D, 0x84, 0x24, 0x54, 0x02, 0x00, 0x00]
    (lea_r64_effect_step 0x100002805 0x49 (by decide) 0 (.sib 12 none 0 (.d32 0x254)) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100002805 0x49 (by decide) 0 (.sib 12 none 0 (.d32 0x254)) (by decide) (by decide) (by decide))

theorem pinned2805 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2805 wide).off (op2805 wide).raw := by
  change Slice image 0x2805 [0x49, 0x8D, 0x84, 0x24, 0x54, 0x02, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op280d (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x280d [0x48, 0x8D, 0x7D, 0xC8]
    (lea_r64_effect_step 0x10000280d 0x48 (by decide) 7 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x10000280d 0x48 (by decide) 7 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))

theorem pinned280d (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op280d wide).off (op280d wide).raw := by
  change Slice image 0x280d [0x48, 0x8D, 0x7D, 0xC8]
  exact sectionAt (by decide +kernel)

noncomputable def op2811 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2811 [0x48, 0x89, 0x07]
    (mov_m64_r64_effect_step_data 0x100002811 0x48 (by decide) 0 (.base 7 .none) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x100002811 0x48 (by decide) 0 (.base 7 .none) (by decide) (by decide) (by decide))

theorem pinned2811 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2811 wide).off (op2811 wide).raw := by
  change Slice image 0x2811 [0x48, 0x89, 0x07]
  exact sectionAt (by decide +kernel)

noncomputable def op2814 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2814 [0x41, 0x8D, 0x86, 0xAC, 0xFD, 0xFF, 0xFF]
    (lea_r32_rex_effect_step 0x100002814 0x41 (by decide) 0 (.base 14 (.d32 0xfffffdac)) (by decide) (by decide) (by decide))
    (lea_r32_rex_effect_exact 0x100002814 0x41 (by decide) 0 (.base 14 (.d32 0xfffffdac)) (by decide) (by decide) (by decide))

theorem pinned2814 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2814 wide).off (op2814 wide).raw := by
  change Slice image 0x2814 [0x41, 0x8D, 0x86, 0xAC, 0xFD, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op281b [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x281b [0x89, 0x47, 0x08]
    (mov_m32_r32_low_effect_step_data 0x10000281b 0 (.base 7 (.d8 0x8)) (by decide) (by decide) (by decide))
    (mov_m32_r32_low_effect_exact_data 0x10000281b 0 (.base 7 (.d8 0x8)) (by decide) (by decide) (by decide))

theorem pinned281b [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op281b wide).off (op281b wide).raw := by
  change Slice image 0x281b [0x89, 0x47, 0x08]
  exact sectionAt (by decide +kernel)

noncomputable def op281e (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x281e [0x45, 0x31, 0xED]
    (xor_r32_r32_rex_effect_step 0x10000281e 0x45 0xed (by decide) (by decide))
    (xor_r32_r32_rex_effect_exact 0x10000281e 0x45 0xed (by decide) (by decide))

theorem pinned281e (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op281e wide).off (op281e wide).raw := by
  change Slice image 0x281e [0x45, 0x31, 0xED]
  exact sectionAt (by decide +kernel)

noncomputable def op2821 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2821 [0xBE, 0x00, 0x00, 0x20, 0x00]
    (mov_r32_imm32_effect_step 0x100002821 0xbe (by decide) 0x200000)
    (mov_r32_imm32_effect_exact 0x100002821 0xbe (by decide) 0x200000)

theorem pinned2821 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2821 wide).off (op2821 wide).raw := by
  change Slice image 0x2821 [0xBE, 0x00, 0x00, 0x20, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2826 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2826 [0x31, 0xD2]
    (xor_r32_r32_effect_step 0x100002826 0xd2 (by decide))
    (xor_r32_r32_effect_exact 0x100002826 0xd2 (by decide))

theorem pinned2826 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2826 wide).off (op2826 wide).raw := by
  change Slice image 0x2826 [0x31, 0xD2]
  exact sectionAt (by decide +kernel)

noncomputable def op2828 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2828 [0xE8, 0x2E, 0x02, 0x00, 0x00]
    (call_rel32_effect_step_data 0x100002828 0x22e (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x100002828 0x22e (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned2828 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2828 wide).off (op2828 wide).raw := by
  change Slice image 0x2828 [0xE8, 0x2E, 0x02, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op282d (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x282d [0x85, 0xC0]
    (test_r32_r32_effect_step 0x10000282d 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x10000282d 0xc0 (by decide))

theorem pinned282d (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op282d wide).off (op282d wide).raw := by
  change Slice image 0x282d [0x85, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op282f [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x282f [0x74, 0x49]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000282f)
      (jcc_rel8_effect_step 0x10000282f 4 0x49) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000282f)
      (jcc_rel8_effect_exact 0x10000282f 4 0x49) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned282f [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op282f wide).off (op282f wide).raw := by
  change Slice image 0x282f [0x74, 0x49]
  exact sectionAt (by decide +kernel)

noncomputable def op2831 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2831 [0x44, 0x8B, 0x7D, 0xD0]
    (mov_r32_m32_effect_step_data 0x100002831 0x44 (by decide) 7 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
    (mov_r32_m32_effect_exact_data 0x100002831 0x44 (by decide) 7 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))

theorem pinned2831 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2831 wide).off (op2831 wide).raw := by
  change Slice image 0x2831 [0x44, 0x8B, 0x7D, 0xD0]
  exact sectionAt (by decide +kernel)

noncomputable def op2835 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2835 [0xBA, 0x00, 0x00, 0x00, 0x00]
    (mov_r32_imm32_effect_step 0x100002835 0xba (by decide) 0x0)
    (mov_r32_imm32_effect_exact 0x100002835 0xba (by decide) 0x0)

theorem pinned2835 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2835 wide).off (op2835 wide).raw := by
  change Slice image 0x2835 [0xBA, 0x00, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op283a (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x283a [0x41, 0x83, 0xFF, 0x03]
    (cmp_r32_imm8_rex_effect_step 0x10000283a 0x41 0xff 0x3 (by decide) (by decide) (by decide))
    (cmp_r32_imm8_rex_effect_exact 0x10000283a 0x41 0xff 0x3 (by decide) (by decide) (by decide))

theorem pinned283a (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op283a wide).off (op283a wide).raw := by
  change Slice image 0x283a [0x41, 0x83, 0xFF, 0x03]
  exact sectionAt (by decide +kernel)

noncomputable def op283e [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x283e [0x72, 0x3C]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000283e)
      (jcc_rel8_effect_step 0x10000283e 2 0x3c) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000283e)
      (jcc_rel8_effect_exact 0x10000283e 2 0x3c) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned283e [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op283e wide).off (op283e wide).raw := by
  change Slice image 0x283e [0x72, 0x3C]
  exact sectionAt (by decide +kernel)

noncomputable def op2840 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2840 [0x4C, 0x8B, 0x6D, 0xC8]
    (mov_r64_m64_effect_step_data 0x100002840 0x4c (by decide) 5 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x100002840 0x4c (by decide) 5 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))

theorem pinned2840 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2840 wide).off (op2840 wide).raw := by
  change Slice image 0x2840 [0x4C, 0x8B, 0x6D, 0xC8]
  exact sectionAt (by decide +kernel)

noncomputable def op2844 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2844 [0x48, 0x8D, 0x35, 0xC1, 0x49, 0x02, 0x00]
    (lea_r64_effect_step 0x100002844 0x48 (by decide) 6 (.rip 0x249c1) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100002844 0x48 (by decide) 6 (.rip 0x249c1) (by decide) (by decide) (by decide))

theorem pinned2844 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2844 wide).off (op2844 wide).raw := by
  change Slice image 0x2844 [0x48, 0x8D, 0x35, 0xC1, 0x49, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op284b (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x284b [0xBA, 0x03, 0x00, 0x00, 0x00]
    (mov_r32_imm32_effect_step 0x10000284b 0xba (by decide) 0x3)
    (mov_r32_imm32_effect_exact 0x10000284b 0xba (by decide) 0x3)

theorem pinned284b (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op284b wide).off (op284b wide).raw := by
  change Slice image 0x284b [0xBA, 0x03, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2850 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2850 [0x4C, 0x89, 0xEF]
    (mov_r64_r64_effect_step 0x100002850 0x4c 0xef (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100002850 0x4c 0xef (by decide) (by decide))

theorem pinned2850 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2850 wide).off (op2850 wide).raw := by
  change Slice image 0x2850 [0x4C, 0x89, 0xEF]
  exact sectionAt (by decide +kernel)

noncomputable def op2853 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2853 [0xE8, 0x46, 0xD8, 0xFF, 0xFF]
    (call_rel32_effect_step_data 0x100002853 0xffffd846 (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x100002853 0xffffd846 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned2853 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2853 wide).off (op2853 wide).raw := by
  change Slice image 0x2853 [0xE8, 0x46, 0xD8, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op2858 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2858 [0x85, 0xC0]
    (test_r32_r32_effect_step 0x100002858 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x100002858 0xc0 (by decide))

theorem pinned2858 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2858 wide).off (op2858 wide).raw := by
  change Slice image 0x2858 [0x85, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op285a [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x285a [0x75, 0x1B]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000285a)
      (jcc_rel8_effect_step 0x10000285a 5 0x1b) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000285a)
      (jcc_rel8_effect_exact 0x10000285a 5 0x1b) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned285a [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op285a wide).off (op285a wide).raw := by
  change Slice image 0x285a [0x75, 0x1B]
  exact sectionAt (by decide +kernel)

noncomputable def op285c (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x285c [0x49, 0x83, 0xC5, 0x03]
    (add_r64_imm8_effect_step 0x10000285c 0x49 0xc5 0x3 (by decide) (by decide) (by decide))
    (add_r64_imm8_effect_exact 0x10000285c 0x49 0xc5 0x3 (by decide) (by decide) (by decide))

theorem pinned285c (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op285c wide).off (op285c wide).raw := by
  change Slice image 0x285c [0x49, 0x83, 0xC5, 0x03]
  exact sectionAt (by decide +kernel)

noncomputable def op2860 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2860 [0x41, 0x83, 0xC7, 0xFD]
    (add_r32_imm8_rex_effect_step 0x100002860 0x41 0xc7 0xfd (by decide) (by decide) (by decide))
    (add_r32_imm8_rex_effect_exact 0x100002860 0x41 0xc7 0xfd (by decide) (by decide) (by decide))

theorem pinned2860 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2860 wide).off (op2860 wide).raw := by
  change Slice image 0x2860 [0x41, 0x83, 0xC7, 0xFD]
  exact sectionAt (by decide +kernel)

noncomputable def op2864 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2864 [0x45, 0x29, 0xFE]
    (sub_r32_r32_rex_effect_step 0x100002864 0x45 0xfe (by decide) (by decide))
    (sub_r32_r32_rex_effect_exact 0x100002864 0x45 0xfe (by decide) (by decide))

theorem pinned2864 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2864 wide).off (op2864 wide).raw := by
  change Slice image 0x2864 [0x45, 0x29, 0xFE]
  exact sectionAt (by decide +kernel)

noncomputable def op2867 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2867 [0x44, 0x89, 0x35, 0x32, 0x3E, 0x36, 0x00]
    (mov_m32_r32_effect_step_data 0x100002867 0x44 (by decide) 6 (.rip 0x363e32) (by decide) (by decide) (by decide))
    (mov_m32_r32_effect_exact_data 0x100002867 0x44 (by decide) 6 (.rip 0x363e32) (by decide) (by decide) (by decide))

theorem pinned2867 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2867 wide).off (op2867 wide).raw := by
  change Slice image 0x2867 [0x44, 0x89, 0x35, 0x32, 0x3E, 0x36, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op286e (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x286e [0x41, 0x81, 0xFF, 0x48, 0x07, 0x00, 0x00]
    (cmp_r32_imm32_rex_effect_step 0x10000286e 0x41 0xff 0x748 (by decide) (by decide) (by decide))
    (cmp_r32_imm32_rex_effect_exact 0x10000286e 0x41 0xff 0x748 (by decide) (by decide) (by decide))

theorem pinned286e (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op286e wide).off (op286e wide).raw := by
  change Slice image 0x286e [0x41, 0x81, 0xFF, 0x48, 0x07, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2875 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2875 [0x73, 0x17]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100002875)
      (jcc_rel8_effect_step 0x100002875 3 0x17) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100002875)
      (jcc_rel8_effect_exact 0x100002875 3 0x17) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned2875 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2875 wide).off (op2875 wide).raw := by
  change Slice image 0x2875 [0x73, 0x17]
  exact sectionAt (by decide +kernel)

noncomputable def op2877 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2877 [0x45, 0x31, 0xED]
    (xor_r32_r32_rex_effect_step 0x100002877 0x45 0xed (by decide) (by decide))
    (xor_r32_r32_rex_effect_exact 0x100002877 0x45 0xed (by decide) (by decide))

theorem pinned2877 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2877 wide).off (op2877 wide).raw := by
  change Slice image 0x2877 [0x45, 0x31, 0xED]
  exact sectionAt (by decide +kernel)

noncomputable def op287a (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x287a [0x31, 0xD2]
    (xor_r32_r32_effect_step 0x10000287a 0xd2 (by decide))
    (xor_r32_r32_effect_exact 0x10000287a 0xd2 (by decide))

theorem pinned287a (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op287a wide).off (op287a wide).raw := by
  change Slice image 0x287a [0x31, 0xD2]
  exact sectionAt (by decide +kernel)

noncomputable def op287c (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x287c [0x4C, 0x89, 0xE8]
    (mov_r64_r64_effect_step 0x10000287c 0x4c 0xe8 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x10000287c 0x4c 0xe8 (by decide) (by decide))

theorem pinned287c (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op287c wide).off (op287c wide).raw := by
  change Slice image 0x287c [0x4C, 0x89, 0xE8]
  exact sectionAt (by decide +kernel)

noncomputable def op287f (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x287f [0x48, 0x83, 0xC4, 0x48]
    (add_r64_imm8_effect_step 0x10000287f 0x48 0xc4 0x48 (by decide) (by decide) (by decide))
    (add_r64_imm8_effect_exact 0x10000287f 0x48 0xc4 0x48 (by decide) (by decide) (by decide))

theorem pinned287f (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op287f wide).off (op287f wide).raw := by
  change Slice image 0x287f [0x48, 0x83, 0xC4, 0x48]
  exact sectionAt (by decide +kernel)

noncomputable def op2883 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2883 [0x5B]
    (pop_r64_effect_step_data 0x100002883 0x5b (by decide) (by decide))
    (pop_r64_effect_exact_data 0x100002883 0x5b (by decide))

theorem pinned2883 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2883 wide).off (op2883 wide).raw := by
  change Slice image 0x2883 [0x5B]
  exact sectionAt (by decide +kernel)

noncomputable def op2884 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2884 [0x41, 0x5C]
    (pop_r64_rex_effect_step_data 0x100002884 0x41 0x5c (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x100002884 0x41 0x5c (by decide) (by decide))

theorem pinned2884 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2884 wide).off (op2884 wide).raw := by
  change Slice image 0x2884 [0x41, 0x5C]
  exact sectionAt (by decide +kernel)

noncomputable def op2886 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2886 [0x41, 0x5D]
    (pop_r64_rex_effect_step_data 0x100002886 0x41 0x5d (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x100002886 0x41 0x5d (by decide) (by decide))

theorem pinned2886 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2886 wide).off (op2886 wide).raw := by
  change Slice image 0x2886 [0x41, 0x5D]
  exact sectionAt (by decide +kernel)

noncomputable def op2888 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2888 [0x41, 0x5E]
    (pop_r64_rex_effect_step_data 0x100002888 0x41 0x5e (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x100002888 0x41 0x5e (by decide) (by decide))

theorem pinned2888 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2888 wide).off (op2888 wide).raw := by
  change Slice image 0x2888 [0x41, 0x5E]
  exact sectionAt (by decide +kernel)

noncomputable def op288a [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x288a [0x41, 0x5F]
    (pop_r64_rex_effect_step_data 0x10000288a 0x41 0x5f (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x10000288a 0x41 0x5f (by decide) (by decide))

theorem pinned288a [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op288a wide).off (op288a wide).raw := by
  change Slice image 0x288a [0x41, 0x5F]
  exact sectionAt (by decide +kernel)

noncomputable def op288c [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x288c [0x5D]
    (pop_r64_effect_step_data 0x10000288c 0x5d (by decide) (by decide))
    (pop_r64_effect_exact_data 0x10000288c 0x5d (by decide))

theorem pinned288c [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op288c wide).off (op288c wide).raw := by
  change Slice image 0x288c [0x5D]
  exact sectionAt (by decide +kernel)

noncomputable def op288d [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x288d [0xC3]
    (ret_effect_step_data 0x10000288d)
    (ret_effect_exact_data 0x10000288d)

theorem pinned288d [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op288d wide).off (op288d wide).raw := by
  change Slice image 0x288d [0xC3]
  exact sectionAt (by decide +kernel)

noncomputable def op288e (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x288e [0x48, 0x8D, 0x35, 0x3B, 0x5A, 0x02, 0x00]
    (lea_r64_effect_step 0x10000288e 0x48 (by decide) 6 (.rip 0x25a3b) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x10000288e 0x48 (by decide) 6 (.rip 0x25a3b) (by decide) (by decide) (by decide))

theorem pinned288e (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op288e wide).off (op288e wide).raw := by
  change Slice image 0x288e [0x48, 0x8D, 0x35, 0x3B, 0x5A, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2895 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2895 [0xBA, 0x48, 0x07, 0x00, 0x00]
    (mov_r32_imm32_effect_step 0x100002895 0xba (by decide) 0x748)
    (mov_r32_imm32_effect_exact 0x100002895 0xba (by decide) 0x748)

theorem pinned2895 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2895 wide).off (op2895 wide).raw := by
  change Slice image 0x2895 [0xBA, 0x48, 0x07, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op289a (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x289a [0x4C, 0x89, 0xEF]
    (mov_r64_r64_effect_step 0x10000289a 0x4c 0xef (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x10000289a 0x4c 0xef (by decide) (by decide))

theorem pinned289a (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op289a wide).off (op289a wide).raw := by
  change Slice image 0x289a [0x4C, 0x89, 0xEF]
  exact sectionAt (by decide +kernel)

noncomputable def op289d [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x289d [0xE8, 0xFC, 0xD7, 0xFF, 0xFF]
    (call_rel32_effect_step_data 0x10000289d 0xffffd7fc (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x10000289d 0xffffd7fc (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned289d [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op289d wide).off (op289d wide).raw := by
  change Slice image 0x289d [0xE8, 0xFC, 0xD7, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op28a2 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x28a2 [0x45, 0x31, 0xED]
    (xor_r32_r32_rex_effect_step 0x1000028a2 0x45 0xed (by decide) (by decide))
    (xor_r32_r32_rex_effect_exact 0x1000028a2 0x45 0xed (by decide) (by decide))

theorem pinned28a2 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op28a2 wide).off (op28a2 wide).raw := by
  change Slice image 0x28a2 [0x45, 0x31, 0xED]
  exact sectionAt (by decide +kernel)

noncomputable def op28a5 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x28a5 [0x85, 0xC0]
    (test_r32_r32_effect_step 0x1000028a5 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x1000028a5 0xc0 (by decide))

theorem pinned28a5 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op28a5 wide).off (op28a5 wide).raw := by
  change Slice image 0x28a5 [0x85, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op28a7 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x28a7 [0x75, 0xD1]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000028a7)
      (jcc_rel8_effect_step 0x1000028a7 5 0xd1) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000028a7)
      (jcc_rel8_effect_exact 0x1000028a7 5 0xd1) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned28a7 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op28a7 wide).off (op28a7 wide).raw := by
  change Slice image 0x28a7 [0x75, 0xD1]
  exact sectionAt (by decide +kernel)

noncomputable def op28a9 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x28a9 [0xBA, 0x00, 0x00, 0x00, 0x00]
    (mov_r32_imm32_effect_step 0x1000028a9 0xba (by decide) 0x0)
    (mov_r32_imm32_effect_exact 0x1000028a9 0xba (by decide) 0x0)

theorem pinned28a9 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op28a9 wide).off (op28a9 wide).raw := by
  change Slice image 0x28a9 [0xBA, 0x00, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op28ae (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x28ae [0x41, 0x81, 0xFF, 0x48, 0x07, 0x00, 0x00]
    (cmp_r32_imm32_rex_effect_step 0x1000028ae 0x41 0xff 0x748 (by decide) (by decide) (by decide))
    (cmp_r32_imm32_rex_effect_exact 0x1000028ae 0x41 0xff 0x748 (by decide) (by decide) (by decide))

theorem pinned28ae (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op28ae wide).off (op28ae wide).raw := by
  change Slice image 0x28ae [0x41, 0x81, 0xFF, 0x48, 0x07, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op28b5 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x28b5 [0x75, 0xC5]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000028b5)
      (jcc_rel8_effect_step 0x1000028b5 5 0xc5) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000028b5)
      (jcc_rel8_effect_exact 0x1000028b5 5 0xc5) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned28b5 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op28b5 wide).off (op28b5 wide).raw := by
  change Slice image 0x28b5 [0x75, 0xC5]
  exact sectionAt (by decide +kernel)

noncomputable def op28b7 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x28b7 [0x8B, 0x05, 0x73, 0x3E, 0x46, 0x00]
    (mov_r32_m32_low_effect_step_data 0x1000028b7 0 (.rip 0x463e73) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x1000028b7 0 (.rip 0x463e73) (by decide) (by decide) (by decide))

theorem pinned28b7 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op28b7 wide).off (op28b7 wide).raw := by
  change Slice image 0x28b7 [0x8B, 0x05, 0x73, 0x3E, 0x46, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op28bd (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x28bd [0x85, 0xDB]
    (test_r32_r32_effect_step 0x1000028bd 0xdb (by decide))
    (test_r32_r32_effect_exact 0x1000028bd 0xdb (by decide))

theorem pinned28bd (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op28bd wide).off (op28bd wide).raw := by
  change Slice image 0x28bd [0x85, 0xDB]
  exact sectionAt (by decide +kernel)

noncomputable def op28bf [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x28bf [0x75, 0x38]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000028bf)
      (jcc_rel8_effect_step 0x1000028bf 5 0x38) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000028bf)
      (jcc_rel8_effect_exact 0x1000028bf 5 0x38) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned28bf [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op28bf wide).off (op28bf wide).raw := by
  change Slice image 0x28bf [0x75, 0x38]
  exact sectionAt (by decide +kernel)

noncomputable def op28c1 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x28c1 [0x44, 0x8B, 0x35, 0xD8, 0x3D, 0x36, 0x00]
    (mov_r32_m32_effect_step_data 0x1000028c1 0x44 (by decide) 6 (.rip 0x363dd8) (by decide) (by decide) (by decide))
    (mov_r32_m32_effect_exact_data 0x1000028c1 0x44 (by decide) 6 (.rip 0x363dd8) (by decide) (by decide) (by decide))

theorem pinned28c1 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op28c1 wide).off (op28c1 wide).raw := by
  change Slice image 0x28c1 [0x44, 0x8B, 0x35, 0xD8, 0x3D, 0x36, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op28c8 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x28c8 [0xB9, 0x00, 0x00, 0x40, 0x00]
    (mov_r32_imm32_effect_step 0x1000028c8 0xb9 (by decide) 0x400000)
    (mov_r32_imm32_effect_exact 0x1000028c8 0xb9 (by decide) 0x400000)

theorem pinned28c8 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op28c8 wide).off (op28c8 wide).raw := by
  change Slice image 0x28c8 [0xB9, 0x00, 0x00, 0x40, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op28cd (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x28cd [0x48, 0x29, 0xC1]
    (sub_r64_r64_effect_step 0x1000028cd 0x48 0xc1 (by decide) (by decide))
    (sub_r64_r64_effect_exact 0x1000028cd 0x48 0xc1 (by decide) (by decide))

theorem pinned28cd (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op28cd wide).off (op28cd wide).raw := by
  change Slice image 0x28cd [0x48, 0x29, 0xC1]
  exact sectionAt (by decide +kernel)

noncomputable def op28d0 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x28d0 [0x4C, 0x39, 0xF1]
    (cmp_r64_r64_effect_step 0x1000028d0 0x4c 0xf1 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x1000028d0 0x4c 0xf1 (by decide) (by decide))

theorem pinned28d0 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op28d0 wide).off (op28d0 wide).raw := by
  change Slice image 0x28d0 [0x4C, 0x39, 0xF1]
  exact sectionAt (by decide +kernel)

noncomputable def op28d3 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x28d3 [0x72, 0xA2]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000028d3)
      (jcc_rel8_effect_step 0x1000028d3 2 0xa2) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000028d3)
      (jcc_rel8_effect_exact 0x1000028d3 2 0xa2) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned28d3 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op28d3 wide).off (op28d3 wide).raw := by
  change Slice image 0x28d3 [0x72, 0xA2]
  exact sectionAt (by decide +kernel)

noncomputable def op28d5 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x28d5 [0x48, 0x8D, 0x3D, 0x64, 0x3E, 0x46, 0x00]
    (lea_r64_effect_step 0x1000028d5 0x48 (by decide) 7 (.rip 0x463e64) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000028d5 0x48 (by decide) 7 (.rip 0x463e64) (by decide) (by decide) (by decide))

theorem pinned28d5 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op28d5 wide).off (op28d5 wide).raw := by
  change Slice image 0x28d5 [0x48, 0x8D, 0x3D, 0x64, 0x3E, 0x46, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op28dc (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x28dc [0x48, 0x01, 0xC7]
    (add_r64_r64_effect_step 0x1000028dc 0x48 0xc7 (by decide) (by decide))
    (add_r64_r64_effect_exact 0x1000028dc 0x48 0xc7 (by decide) (by decide))

theorem pinned28dc (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op28dc wide).off (op28dc wide).raw := by
  change Slice image 0x28dc [0x48, 0x01, 0xC7]
  exact sectionAt (by decide +kernel)

noncomputable def op28df (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x28df [0x4C, 0x89, 0xE6]
    (mov_r64_r64_effect_step 0x1000028df 0x4c 0xe6 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000028df 0x4c 0xe6 (by decide) (by decide))

theorem pinned28df (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op28df wide).off (op28df wide).raw := by
  change Slice image 0x28df [0x4C, 0x89, 0xE6]
  exact sectionAt (by decide +kernel)

noncomputable def op28e2 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x28e2 [0x4C, 0x89, 0xF2]
    (mov_r64_r64_effect_step 0x1000028e2 0x4c 0xf2 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000028e2 0x4c 0xf2 (by decide) (by decide))

theorem pinned28e2 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op28e2 wide).off (op28e2 wide).raw := by
  change Slice image 0x28e2 [0x4C, 0x89, 0xF2]
  exact sectionAt (by decide +kernel)

noncomputable def op28e5 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x28e5 [0xE8, 0x35, 0xD7, 0xFF, 0xFF]
    (call_rel32_effect_step_data 0x1000028e5 0xffffd735 (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x1000028e5 0xffffd735 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned28e5 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op28e5 wide).off (op28e5 wide).raw := by
  change Slice image 0x28e5 [0xE8, 0x35, 0xD7, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op28ea [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x28ea [0x8B, 0x05, 0x40, 0x3E, 0x46, 0x00]
    (mov_r32_m32_low_effect_step_data 0x1000028ea 0 (.rip 0x463e40) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x1000028ea 0 (.rip 0x463e40) (by decide) (by decide) (by decide))

theorem pinned28ea [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op28ea wide).off (op28ea wide).raw := by
  change Slice image 0x28ea [0x8B, 0x05, 0x40, 0x3E, 0x46, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op28f0 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x28f0 [0x44, 0x01, 0xF0]
    (add_r32_r32_rex_effect_step 0x1000028f0 0x44 0xf0 (by decide) (by decide))
    (add_r32_r32_rex_effect_exact 0x1000028f0 0x44 0xf0 (by decide) (by decide))

theorem pinned28f0 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op28f0 wide).off (op28f0 wide).raw := by
  change Slice image 0x28f0 [0x44, 0x01, 0xF0]
  exact sectionAt (by decide +kernel)

noncomputable def op28f3 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x28f3 [0x89, 0x05, 0x37, 0x3E, 0x46, 0x00]
    (mov_m32_r32_low_effect_step_data 0x1000028f3 0 (.rip 0x463e37) (by decide) (by decide) (by decide))
    (mov_m32_r32_low_effect_exact_data 0x1000028f3 0 (.rip 0x463e37) (by decide) (by decide) (by decide))

theorem pinned28f3 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op28f3 wide).off (op28f3 wide).raw := by
  change Slice image 0x28f3 [0x89, 0x05, 0x37, 0x3E, 0x46, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op28f9 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x28f9 [0x89, 0xC0]
    (mov_r32_r32_effect_step 0x1000028f9 0xc0 (by decide))
    (mov_r32_r32_effect_exact 0x1000028f9 0xc0 (by decide))

theorem pinned28f9 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op28f9 wide).off (op28f9 wide).raw := by
  change Slice image 0x28f9 [0x89, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op28fb (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x28fb [0x48, 0x05, 0xA7, 0x07, 0xC0, 0xFF]
    (add_rax_imm32_effect_step 0x1000028fb 0x48 0xffc007a7 (by decide))
    (add_rax_imm32_effect_exact 0x1000028fb 0x48 0xffc007a7 (by decide))

theorem pinned28fb (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op28fb wide).off (op28fb wide).raw := by
  change Slice image 0x28fb [0x48, 0x05, 0xA7, 0x07, 0xC0, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op2901 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2901 [0x48, 0x3D, 0xA8, 0x07, 0x00, 0x00]
    (cmp_rax_imm32_effect_step 0x100002901 0x48 0x7a8 (by decide))
    (cmp_rax_imm32_effect_exact 0x100002901 0x48 0x7a8 (by decide))

theorem pinned2901 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2901 wide).off (op2901 wide).raw := by
  change Slice image 0x2901 [0x48, 0x3D, 0xA8, 0x07, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2907 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2907 [0x0F, 0x82, 0x6A, 0xFF, 0xFF, 0xFF]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100002907)
      (jcc_rel32_effect_step 0x100002907 2 0xffffff6a) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100002907)
      (jcc_rel32_effect_exact 0x100002907 2 0xffffff6a) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned2907 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2907 wide).off (op2907 wide).raw := by
  change Slice image 0x2907 [0x0F, 0x82, 0x6A, 0xFF, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op290d [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x290d [0x8B, 0x15, 0x8D, 0x3D, 0x36, 0x00]
    (mov_r32_m32_low_effect_step_data 0x10000290d 2 (.rip 0x363d8d) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x10000290d 2 (.rip 0x363d8d) (by decide) (by decide) (by decide))

theorem pinned290d [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op290d wide).off (op290d wide).raw := by
  change Slice image 0x290d [0x8B, 0x15, 0x8D, 0x3D, 0x36, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2913 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2913 [0x48, 0x8D, 0x3D, 0x86, 0x3D, 0x16, 0x00]
    (lea_r64_effect_step 0x100002913 0x48 (by decide) 7 (.rip 0x163d86) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100002913 0x48 (by decide) 7 (.rip 0x163d86) (by decide) (by decide) (by decide))

theorem pinned2913 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2913 wide).off (op2913 wide).raw := by
  change Slice image 0x2913 [0x48, 0x8D, 0x3D, 0x86, 0x3D, 0x16, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op291a (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x291a [0x4C, 0x89, 0xE6]
    (mov_r64_r64_effect_step 0x10000291a 0x4c 0xe6 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x10000291a 0x4c 0xe6 (by decide) (by decide))

theorem pinned291a (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op291a wide).off (op291a wide).raw := by
  change Slice image 0x291a [0x4C, 0x89, 0xE6]
  exact sectionAt (by decide +kernel)

noncomputable def op291d [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x291d [0xE8, 0xFD, 0xD6, 0xFF, 0xFF]
    (call_rel32_effect_step_data 0x10000291d 0xffffd6fd (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x10000291d 0xffffd6fd (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned291d [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op291d wide).off (op291d wide).raw := by
  change Slice image 0x291d [0xE8, 0xFD, 0xD6, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op2922 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2922 [0x8B, 0x3D, 0x08, 0x3E, 0x46, 0x00]
    (mov_r32_m32_low_effect_step_data 0x100002922 7 (.rip 0x463e08) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x100002922 7 (.rip 0x463e08) (by decide) (by decide) (by decide))

theorem pinned2922 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2922 wide).off (op2922 wide).raw := by
  change Slice image 0x2922 [0x8B, 0x3D, 0x08, 0x3E, 0x46, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2928 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2928 [0x4C, 0x8D, 0x2D, 0x11, 0x3E, 0x46, 0x00]
    (lea_r64_effect_step 0x100002928 0x4c (by decide) 5 (.rip 0x463e11) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100002928 0x4c (by decide) 5 (.rip 0x463e11) (by decide) (by decide) (by decide))

theorem pinned2928 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2928 wide).off (op2928 wide).raw := by
  change Slice image 0x2928 [0x4C, 0x8D, 0x2D, 0x11, 0x3E, 0x46, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op292f (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x292f [0x4C, 0x01, 0xEF]
    (add_r64_r64_effect_step 0x10000292f 0x4c 0xef (by decide) (by decide))
    (add_r64_r64_effect_exact 0x10000292f 0x4c 0xef (by decide) (by decide))

theorem pinned292f (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op292f wide).off (op292f wide).raw := by
  change Slice image 0x292f [0x4C, 0x01, 0xEF]
  exact sectionAt (by decide +kernel)

noncomputable def op2932 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2932 [0x48, 0x8D, 0x35, 0xE7, 0x60, 0x02, 0x00]
    (lea_r64_effect_step 0x100002932 0x48 (by decide) 6 (.rip 0x260e7) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100002932 0x48 (by decide) 6 (.rip 0x260e7) (by decide) (by decide) (by decide))

theorem pinned2932 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2932 wide).off (op2932 wide).raw := by
  change Slice image 0x2932 [0x48, 0x8D, 0x35, 0xE7, 0x60, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2939 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2939 [0xBA, 0xA8, 0x07, 0x00, 0x00]
    (mov_r32_imm32_effect_step 0x100002939 0xba (by decide) 0x7a8)
    (mov_r32_imm32_effect_exact 0x100002939 0xba (by decide) 0x7a8)

theorem pinned2939 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2939 wide).off (op2939 wide).raw := by
  change Slice image 0x2939 [0xBA, 0xA8, 0x07, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op293e [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x293e [0xE8, 0xDC, 0xD6, 0xFF, 0xFF]
    (call_rel32_effect_step_data 0x10000293e 0xffffd6dc (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x10000293e 0xffffd6dc (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned293e [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op293e wide).off (op293e wide).raw := by
  change Slice image 0x293e [0xE8, 0xDC, 0xD6, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op2943 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2943 [0xC7, 0x05, 0x47, 0x3D, 0x16, 0x00, 0x01, 0x00, 0x00, 0x00]
    (mov_m32_imm32_effect_step_data 0x100002943 (.rip 0x163d47) (by decide) (by decide) (by decide) 0x1)
    (mov_m32_imm32_effect_exact_data 0x100002943 (.rip 0x163d47) (by decide) (by decide) (by decide) 0x1)

theorem pinned2943 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2943 wide).off (op2943 wide).raw := by
  change Slice image 0x2943 [0xC7, 0x05, 0x47, 0x3D, 0x16, 0x00, 0x01, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op294d (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x294d [0xBA, 0xA8, 0x07, 0x00, 0x00]
    (mov_r32_imm32_effect_step 0x10000294d 0xba (by decide) 0x7a8)
    (mov_r32_imm32_effect_exact 0x10000294d 0xba (by decide) 0x7a8)

theorem pinned294d (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op294d wide).off (op294d wide).raw := by
  change Slice image 0x294d [0xBA, 0xA8, 0x07, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2952 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2952 [0x03, 0x15, 0xD8, 0x3D, 0x46, 0x00]
    (add_r32_m32_effect_step_data 0x100002952 2 (.rip 0x463dd8) (by decide) (by decide) (by decide))
    (add_r32_m32_effect_exact_data 0x100002952 2 (.rip 0x463dd8) (by decide) (by decide) (by decide))

theorem pinned2952 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2952 wide).off (op2952 wide).raw := by
  change Slice image 0x2952 [0x03, 0x15, 0xD8, 0x3D, 0x46, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2958 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2958 [0xE9, 0x1F, 0xFF, 0xFF, 0xFF]
    (jmp_rel32_effect_step_data 0x100002958 0xffffff1f (Nat.lt_of_lt_of_le (by decide) wide))
    (jmp_rel32_effect_exact_data 0x100002958 0xffffff1f (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned2958 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2958 wide).off (op2958 wide).raw := by
  change Slice image 0x2958 [0xE9, 0x1F, 0xFF, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op2960 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2960 [0x85, 0xF6]
    (test_r32_r32_effect_step 0x100002960 0xf6 (by decide))
    (test_r32_r32_effect_exact 0x100002960 0xf6 (by decide))

theorem pinned2960 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2960 wide).off (op2960 wide).raw := by
  change Slice image 0x2960 [0x85, 0xF6]
  exact sectionAt (by decide +kernel)

noncomputable def op2962 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2962 [0x0F, 0x84, 0xAC, 0x00, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100002962)
      (jcc_rel32_effect_step 0x100002962 4 0xac) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100002962)
      (jcc_rel32_effect_exact 0x100002962 4 0xac) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned2962 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2962 wide).off (op2962 wide).raw := by
  change Slice image 0x2962 [0x0F, 0x84, 0xAC, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2968 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2968 [0x55]
    (push_r64_effect_step_data 0x100002968 0x55 (by decide))
    (push_r64_effect_exact_data 0x100002968 0x55 (by decide))

theorem pinned2968 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2968 wide).off (op2968 wide).raw := by
  change Slice image 0x2968 [0x55]
  exact sectionAt (by decide +kernel)

noncomputable def op2969 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2969 [0x48, 0x89, 0xE5]
    (mov_r64_r64_effect_step 0x100002969 0x48 0xe5 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100002969 0x48 0xe5 (by decide) (by decide))

theorem pinned2969 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2969 wide).off (op2969 wide).raw := by
  change Slice image 0x2969 [0x48, 0x89, 0xE5]
  exact sectionAt (by decide +kernel)

noncomputable def op296c (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x296c [0xB9, 0x01, 0x00, 0x00, 0x00]
    (mov_r32_imm32_effect_step 0x10000296c 0xb9 (by decide) 0x1)
    (mov_r32_imm32_effect_exact 0x10000296c 0xb9 (by decide) 0x1)

theorem pinned296c (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op296c wide).off (op296c wide).raw := by
  change Slice image 0x296c [0xB9, 0x01, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2971 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2971 [0x31, 0xC0]
    (xor_r32_r32_effect_step 0x100002971 0xc0 (by decide))
    (xor_r32_r32_effect_exact 0x100002971 0xc0 (by decide))

theorem pinned2971 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2971 wide).off (op2971 wide).raw := by
  change Slice image 0x2971 [0x31, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op2973 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2973 [0x44, 0x0F, 0xB6, 0x07]
    (movzx_r32_m8_rex_effect_step_data 0x100002973 0x44 (by decide) 0 (.base 7 .none) (by decide) (by decide) (by decide))
    (movzx_r32_m8_rex_effect_exact_data 0x100002973 0x44 (by decide) 0 (.base 7 .none) (by decide) (by decide) (by decide))

theorem pinned2973 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2973 wide).off (op2973 wide).raw := by
  change Slice image 0x2973 [0x44, 0x0F, 0xB6, 0x07]
  exact sectionAt (by decide +kernel)

noncomputable def op2977 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2977 [0x45, 0x85, 0xC0]
    (test_r32_r32_rex_effect_step 0x100002977 0x45 0xc0 (by decide) (by decide))
    (test_r32_r32_rex_effect_exact 0x100002977 0x45 0xc0 (by decide) (by decide))

theorem pinned2977 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2977 wide).off (op2977 wide).raw := by
  change Slice image 0x2977 [0x45, 0x85, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op297a [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x297a [0x0F, 0x84, 0x92, 0x00, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000297a)
      (jcc_rel32_effect_step 0x10000297a 4 0x92) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000297a)
      (jcc_rel32_effect_exact 0x10000297a 4 0x92) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned297a [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op297a wide).off (op297a wide).raw := by
  change Slice image 0x297a [0x0F, 0x84, 0x92, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2980 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2980 [0x48, 0xFF, 0xC7]
    (inc_r64_effect_step 0x100002980 0x48 0xc7 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x100002980 0x48 0xc7 (by decide) (by decide) (by decide))

theorem pinned2980 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2980 wide).off (op2980 wide).raw := by
  change Slice image 0x2980 [0x48, 0xFF, 0xC7]
  exact sectionAt (by decide +kernel)

noncomputable def op2983 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2983 [0xFF, 0xCE]
    (dec_r32_effect_step 0x100002983 0xce (by decide) (by decide))
    (dec_r32_effect_exact 0x100002983 0xce (by decide) (by decide))

theorem pinned2983 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2983 wide).off (op2983 wide).raw := by
  change Slice image 0x2983 [0xFF, 0xCE]
  exact sectionAt (by decide +kernel)

noncomputable def op2985 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2985 [0x45, 0x84, 0xC0]
    (test_r8_r8_rex_effect_step 0x100002985 0x45 0xc0 (by decide) (by decide))
    (test_r8_r8_rex_effect_exact 0x100002985 0x45 0xc0 (by decide) (by decide))

theorem pinned2985 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2985 wide).off (op2985 wide).raw := by
  change Slice image 0x2985 [0x45, 0x84, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op2988 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2988 [0x79, 0x7B]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100002988)
      (jcc_rel8_effect_step 0x100002988 9 0x7b) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100002988)
      (jcc_rel8_effect_exact 0x100002988 9 0x7b) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned2988 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2988 wide).off (op2988 wide).raw := by
  change Slice image 0x2988 [0x79, 0x7B]
  exact sectionAt (by decide +kernel)

noncomputable def op298a (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x298a [0x41, 0x8D, 0x50, 0x0B]
    (lea_r32_rex_effect_step 0x10000298a 0x41 (by decide) 2 (.base 8 (.d8 0xb)) (by decide) (by decide) (by decide))
    (lea_r32_rex_effect_exact 0x10000298a 0x41 (by decide) 2 (.base 8 (.d8 0xb)) (by decide) (by decide) (by decide))

theorem pinned298a (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op298a wide).off (op298a wide).raw := by
  change Slice image 0x298a [0x41, 0x8D, 0x50, 0x0B]
  exact sectionAt (by decide +kernel)

noncomputable def op298e (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x298e [0x80, 0xFA, 0xCD]
    (cmp_r8_imm8_effect_step 0x10000298e 0xfa 0xcd (by decide) (by decide) (by decide))
    (cmp_r8_imm8_effect_exact 0x10000298e 0xfa 0xcd (by decide) (by decide) (by decide))

theorem pinned298e (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op298e wide).off (op298e wide).raw := by
  change Slice image 0x298e [0x80, 0xFA, 0xCD]
  exact sectionAt (by decide +kernel)

noncomputable def op2991 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2991 [0x72, 0x7F]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100002991)
      (jcc_rel8_effect_step 0x100002991 2 0x7f) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100002991)
      (jcc_rel8_effect_exact 0x100002991 2 0x7f) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned2991 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2991 wide).off (op2991 wide).raw := by
  change Slice image 0x2991 [0x72, 0x7F]
  exact sectionAt (by decide +kernel)

noncomputable def op2993 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2993 [0x41, 0x80, 0xF8, 0xF0]
    (cmp_r8_imm8_rex_effect_step 0x100002993 0x41 0xf8 0xf0 (by decide) (by decide) (by decide))
    (cmp_r8_imm8_rex_effect_exact 0x100002993 0x41 0xf8 0xf0 (by decide) (by decide) (by decide))

theorem pinned2993 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2993 wide).off (op2993 wide).raw := by
  change Slice image 0x2993 [0x41, 0x80, 0xF8, 0xF0]
  exact sectionAt (by decide +kernel)

noncomputable def op2997 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2997 [0xBA, 0x03, 0x00, 0x00, 0x00]
    (mov_r32_imm32_effect_step 0x100002997 0xba (by decide) 0x3)
    (mov_r32_imm32_effect_exact 0x100002997 0xba (by decide) 0x3)

theorem pinned2997 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2997 wide).off (op2997 wide).raw := by
  change Slice image 0x2997 [0xBA, 0x03, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op299c (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x299c [0x83, 0xDA, 0x00]
    (StepEffect.atFlags fun c => (sbb_r32_imm8_effect_step 0x10000299c 0xda 0x0 c (by decide) (by decide)))
    (StepExact.atFlags fun c => (sbb_r32_imm8_effect_exact 0x10000299c 0xda 0x0 c (by decide) (by decide)))

theorem pinned299c (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op299c wide).off (op299c wide).raw := by
  change Slice image 0x299c [0x83, 0xDA, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op299f (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x299f [0x41, 0x80, 0xF8, 0xE0]
    (cmp_r8_imm8_rex_effect_step 0x10000299f 0x41 0xf8 0xe0 (by decide) (by decide) (by decide))
    (cmp_r8_imm8_rex_effect_exact 0x10000299f 0x41 0xf8 0xe0 (by decide) (by decide) (by decide))

theorem pinned299f (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op299f wide).off (op299f wide).raw := by
  change Slice image 0x299f [0x41, 0x80, 0xF8, 0xE0]
  exact sectionAt (by decide +kernel)

noncomputable def op29a3 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x29a3 [0x0F, 0x42, 0xD1]
    (StepEffect.atFlags fun c => (cmov_r32_r32_effect_step 0x1000029a3 2 0xd1 (by decide) c))
    (StepExact.atFlags fun c => (cmov_r32_r32_effect_exact 0x1000029a3 2 0xd1 (by decide) c))

theorem pinned29a3 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op29a3 wide).off (op29a3 wide).raw := by
  change Slice image 0x29a3 [0x0F, 0x42, 0xD1]
  exact sectionAt (by decide +kernel)

noncomputable def op29a6 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x29a6 [0x29, 0xD6]
    (sub_r32_r32_effect_step 0x1000029a6 0xd6 (by decide))
    (sub_r32_r32_effect_exact 0x1000029a6 0xd6 (by decide))

theorem pinned29a6 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op29a6 wide).off (op29a6 wide).raw := by
  change Slice image 0x29a6 [0x29, 0xD6]
  exact sectionAt (by decide +kernel)

noncomputable def op29a8 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x29a8 [0x72, 0x68]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000029a8)
      (jcc_rel8_effect_step 0x1000029a8 2 0x68) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000029a8)
      (jcc_rel8_effect_exact 0x1000029a8 2 0x68) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned29a8 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op29a8 wide).off (op29a8 wide).raw := by
  change Slice image 0x29a8 [0x72, 0x68]
  exact sectionAt (by decide +kernel)

noncomputable def op29aa (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x29aa [0x41, 0x81, 0xF8, 0xEF, 0x00, 0x00, 0x00]
    (cmp_r32_imm32_rex_effect_step 0x1000029aa 0x41 0xf8 0xef (by decide) (by decide) (by decide))
    (cmp_r32_imm32_rex_effect_exact 0x1000029aa 0x41 0xf8 0xef (by decide) (by decide) (by decide))

theorem pinned29aa (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op29aa wide).off (op29aa wide).raw := by
  change Slice image 0x29aa [0x41, 0x81, 0xF8, 0xEF, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op29b1 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x29b1 [0x7F, 0x19]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000029b1)
      (jcc_rel8_effect_step 0x1000029b1 15 0x19) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000029b1)
      (jcc_rel8_effect_exact 0x1000029b1 15 0x19) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned29b1 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op29b1 wide).off (op29b1 wide).raw := by
  change Slice image 0x29b1 [0x7F, 0x19]
  exact sectionAt (by decide +kernel)

noncomputable def op29b3 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x29b3 [0x41, 0x81, 0xF8, 0xE0, 0x00, 0x00, 0x00]
    (cmp_r32_imm32_rex_effect_step 0x1000029b3 0x41 0xf8 0xe0 (by decide) (by decide) (by decide))
    (cmp_r32_imm32_rex_effect_exact 0x1000029b3 0x41 0xf8 0xe0 (by decide) (by decide) (by decide))

theorem pinned29b3 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op29b3 wide).off (op29b3 wide).raw := by
  change Slice image 0x29b3 [0x41, 0x81, 0xF8, 0xE0, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op29ba [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x29ba [0x74, 0x29]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000029ba)
      (jcc_rel8_effect_step 0x1000029ba 4 0x29) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000029ba)
      (jcc_rel8_effect_exact 0x1000029ba 4 0x29) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned29ba [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op29ba wide).off (op29ba wide).raw := by
  change Slice image 0x29ba [0x74, 0x29]
  exact sectionAt (by decide +kernel)

noncomputable def op29bc (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x29bc [0x41, 0x81, 0xF8, 0xED, 0x00, 0x00, 0x00]
    (cmp_r32_imm32_rex_effect_step 0x1000029bc 0x41 0xf8 0xed (by decide) (by decide) (by decide))
    (cmp_r32_imm32_rex_effect_exact 0x1000029bc 0x41 0xf8 0xed (by decide) (by decide) (by decide))

theorem pinned29bc (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op29bc wide).off (op29bc wide).raw := by
  change Slice image 0x29bc [0x41, 0x81, 0xF8, 0xED, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op29c3 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x29c3 [0x75, 0x2C]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000029c3)
      (jcc_rel8_effect_step 0x1000029c3 5 0x2c) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000029c3)
      (jcc_rel8_effect_exact 0x1000029c3 5 0x2c) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned29c3 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op29c3 wide).off (op29c3 wide).raw := by
  change Slice image 0x29c3 [0x75, 0x2C]
  exact sectionAt (by decide +kernel)

noncomputable def op29c5 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x29c5 [0x80, 0x3F, 0x9F]
    (cmp_m8_imm8_effect_step_data 0x1000029c5 (.base 7 .none) (by decide) (by decide) (by decide) 0x9f)
    (cmp_m8_imm8_effect_exact_data 0x1000029c5 (.base 7 .none) (by decide) (by decide) (by decide) 0x9f)

theorem pinned29c5 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op29c5 wide).off (op29c5 wide).raw := by
  change Slice image 0x29c5 [0x80, 0x3F, 0x9F]
  exact sectionAt (by decide +kernel)

noncomputable def op29c8 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x29c8 [0x76, 0x27]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000029c8)
      (jcc_rel8_effect_step 0x1000029c8 6 0x27) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000029c8)
      (jcc_rel8_effect_exact 0x1000029c8 6 0x27) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned29c8 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op29c8 wide).off (op29c8 wide).raw := by
  change Slice image 0x29c8 [0x76, 0x27]
  exact sectionAt (by decide +kernel)

noncomputable def op29ca [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x29ca [0xEB, 0x46]
    (jmp_rel8_effect_step_data 0x1000029ca 0x46 (Nat.lt_of_lt_of_le (by decide) wide))
    (jmp_rel8_effect_exact_data 0x1000029ca 0x46 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned29ca [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op29ca wide).off (op29ca wide).raw := by
  change Slice image 0x29ca [0xEB, 0x46]
  exact sectionAt (by decide +kernel)

noncomputable def op29cc (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x29cc [0x41, 0x81, 0xF8, 0xF0, 0x00, 0x00, 0x00]
    (cmp_r32_imm32_rex_effect_step 0x1000029cc 0x41 0xf8 0xf0 (by decide) (by decide) (by decide))
    (cmp_r32_imm32_rex_effect_exact 0x1000029cc 0x41 0xf8 0xf0 (by decide) (by decide) (by decide))

theorem pinned29cc (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op29cc wide).off (op29cc wide).raw := by
  change Slice image 0x29cc [0x41, 0x81, 0xF8, 0xF0, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op29d3 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x29d3 [0x74, 0x17]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000029d3)
      (jcc_rel8_effect_step 0x1000029d3 4 0x17) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000029d3)
      (jcc_rel8_effect_exact 0x1000029d3 4 0x17) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned29d3 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op29d3 wide).off (op29d3 wide).raw := by
  change Slice image 0x29d3 [0x74, 0x17]
  exact sectionAt (by decide +kernel)

noncomputable def op29d5 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x29d5 [0x41, 0x81, 0xF8, 0xF4, 0x00, 0x00, 0x00]
    (cmp_r32_imm32_rex_effect_step 0x1000029d5 0x41 0xf8 0xf4 (by decide) (by decide) (by decide))
    (cmp_r32_imm32_rex_effect_exact 0x1000029d5 0x41 0xf8 0xf4 (by decide) (by decide) (by decide))

theorem pinned29d5 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op29d5 wide).off (op29d5 wide).raw := by
  change Slice image 0x29d5 [0x41, 0x81, 0xF8, 0xF4, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op29dc [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x29dc [0x75, 0x13]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000029dc)
      (jcc_rel8_effect_step 0x1000029dc 5 0x13) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000029dc)
      (jcc_rel8_effect_exact 0x1000029dc 5 0x13) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned29dc [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op29dc wide).off (op29dc wide).raw := by
  change Slice image 0x29dc [0x75, 0x13]
  exact sectionAt (by decide +kernel)

noncomputable def op29de [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x29de [0x80, 0x3F, 0x8F]
    (cmp_m8_imm8_effect_step_data 0x1000029de (.base 7 .none) (by decide) (by decide) (by decide) 0x8f)
    (cmp_m8_imm8_effect_exact_data 0x1000029de (.base 7 .none) (by decide) (by decide) (by decide) 0x8f)

theorem pinned29de [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op29de wide).off (op29de wide).raw := by
  change Slice image 0x29de [0x80, 0x3F, 0x8F]
  exact sectionAt (by decide +kernel)

noncomputable def op29e1 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x29e1 [0x76, 0x0E]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000029e1)
      (jcc_rel8_effect_step 0x1000029e1 6 0xe) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000029e1)
      (jcc_rel8_effect_exact 0x1000029e1 6 0xe) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned29e1 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op29e1 wide).off (op29e1 wide).raw := by
  change Slice image 0x29e1 [0x76, 0x0E]
  exact sectionAt (by decide +kernel)

noncomputable def op29e3 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x29e3 [0xEB, 0x2D]
    (jmp_rel8_effect_step_data 0x1000029e3 0x2d (Nat.lt_of_lt_of_le (by decide) wide))
    (jmp_rel8_effect_exact_data 0x1000029e3 0x2d (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned29e3 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op29e3 wide).off (op29e3 wide).raw := by
  change Slice image 0x29e3 [0xEB, 0x2D]
  exact sectionAt (by decide +kernel)

noncomputable def op29e5 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x29e5 [0x80, 0x3F, 0xA0]
    (cmp_m8_imm8_effect_step_data 0x1000029e5 (.base 7 .none) (by decide) (by decide) (by decide) 0xa0)
    (cmp_m8_imm8_effect_exact_data 0x1000029e5 (.base 7 .none) (by decide) (by decide) (by decide) 0xa0)

theorem pinned29e5 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op29e5 wide).off (op29e5 wide).raw := by
  change Slice image 0x29e5 [0x80, 0x3F, 0xA0]
  exact sectionAt (by decide +kernel)

noncomputable def op29e8 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x29e8 [0x73, 0x07]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000029e8)
      (jcc_rel8_effect_step 0x1000029e8 3 0x7) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000029e8)
      (jcc_rel8_effect_exact 0x1000029e8 3 0x7) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned29e8 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op29e8 wide).off (op29e8 wide).raw := by
  change Slice image 0x29e8 [0x73, 0x07]
  exact sectionAt (by decide +kernel)

noncomputable def op29ea [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x29ea [0xEB, 0x26]
    (jmp_rel8_effect_step_data 0x1000029ea 0x26 (Nat.lt_of_lt_of_le (by decide) wide))
    (jmp_rel8_effect_exact_data 0x1000029ea 0x26 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned29ea [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op29ea wide).off (op29ea wide).raw := by
  change Slice image 0x29ea [0xEB, 0x26]
  exact sectionAt (by decide +kernel)

noncomputable def op29ec [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x29ec [0x80, 0x3F, 0x90]
    (cmp_m8_imm8_effect_step_data 0x1000029ec (.base 7 .none) (by decide) (by decide) (by decide) 0x90)
    (cmp_m8_imm8_effect_exact_data 0x1000029ec (.base 7 .none) (by decide) (by decide) (by decide) 0x90)

theorem pinned29ec [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op29ec wide).off (op29ec wide).raw := by
  change Slice image 0x29ec [0x80, 0x3F, 0x90]
  exact sectionAt (by decide +kernel)

noncomputable def op29ef [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x29ef [0x72, 0x21]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000029ef)
      (jcc_rel8_effect_step 0x1000029ef 2 0x21) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000029ef)
      (jcc_rel8_effect_exact 0x1000029ef 2 0x21) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned29ef [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op29ef wide).off (op29ef wide).raw := by
  change Slice image 0x29ef [0x72, 0x21]
  exact sectionAt (by decide +kernel)

noncomputable def op29f1 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x29f1 [0x44, 0x8A, 0x07]
    (mov_r8_m8_rex_effect_step_data 0x1000029f1 0x44 (by decide) 0 (.base 7 .none) (by decide) (by decide) (by decide))
    (mov_r8_m8_rex_effect_exact_data 0x1000029f1 0x44 (by decide) 0 (.base 7 .none) (by decide) (by decide) (by decide))

theorem pinned29f1 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op29f1 wide).off (op29f1 wide).raw := by
  change Slice image 0x29f1 [0x44, 0x8A, 0x07]
  exact sectionAt (by decide +kernel)

noncomputable def op29f4 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x29f4 [0x41, 0x80, 0xE0, 0xC0]
    (and_r8_imm8_rex_effect_step 0x1000029f4 0x41 0xe0 0xc0 (by decide) (by decide) (by decide))
    (and_r8_imm8_rex_effect_exact 0x1000029f4 0x41 0xe0 0xc0 (by decide) (by decide) (by decide))

theorem pinned29f4 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op29f4 wide).off (op29f4 wide).raw := by
  change Slice image 0x29f4 [0x41, 0x80, 0xE0, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op29f8 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x29f8 [0x41, 0x80, 0xF8, 0x80]
    (cmp_r8_imm8_rex_effect_step 0x1000029f8 0x41 0xf8 0x80 (by decide) (by decide) (by decide))
    (cmp_r8_imm8_rex_effect_exact 0x1000029f8 0x41 0xf8 0x80 (by decide) (by decide) (by decide))

theorem pinned29f8 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op29f8 wide).off (op29f8 wide).raw := by
  change Slice image 0x29f8 [0x41, 0x80, 0xF8, 0x80]
  exact sectionAt (by decide +kernel)

noncomputable def op29fc [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x29fc [0x75, 0x14]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000029fc)
      (jcc_rel8_effect_step 0x1000029fc 5 0x14) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000029fc)
      (jcc_rel8_effect_exact 0x1000029fc 5 0x14) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned29fc [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op29fc wide).off (op29fc wide).raw := by
  change Slice image 0x29fc [0x75, 0x14]
  exact sectionAt (by decide +kernel)

noncomputable def op29fe (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x29fe [0x48, 0xFF, 0xC7]
    (inc_r64_effect_step 0x1000029fe 0x48 0xc7 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x1000029fe 0x48 0xc7 (by decide) (by decide) (by decide))

theorem pinned29fe (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op29fe wide).off (op29fe wide).raw := by
  change Slice image 0x29fe [0x48, 0xFF, 0xC7]
  exact sectionAt (by decide +kernel)

noncomputable def op2a01 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2a01 [0xFF, 0xCA]
    (dec_r32_effect_step 0x100002a01 0xca (by decide) (by decide))
    (dec_r32_effect_exact 0x100002a01 0xca (by decide) (by decide))

theorem pinned2a01 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2a01 wide).off (op2a01 wide).raw := by
  change Slice image 0x2a01 [0xFF, 0xCA]
  exact sectionAt (by decide +kernel)

noncomputable def op2a03 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2a03 [0x75, 0xEC]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100002a03)
      (jcc_rel8_effect_step 0x100002a03 5 0xec) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100002a03)
      (jcc_rel8_effect_exact 0x100002a03 5 0xec) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned2a03 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2a03 wide).off (op2a03 wide).raw := by
  change Slice image 0x2a03 [0x75, 0xEC]
  exact sectionAt (by decide +kernel)

noncomputable def op2a05 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2a05 [0x85, 0xF6]
    (test_r32_r32_effect_step 0x100002a05 0xf6 (by decide))
    (test_r32_r32_effect_exact 0x100002a05 0xf6 (by decide))

theorem pinned2a05 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2a05 wide).off (op2a05 wide).raw := by
  change Slice image 0x2a05 [0x85, 0xF6]
  exact sectionAt (by decide +kernel)

noncomputable def op2a07 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2a07 [0x0F, 0x85, 0x66, 0xFF, 0xFF, 0xFF]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100002a07)
      (jcc_rel32_effect_step 0x100002a07 5 0xffffff66) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100002a07)
      (jcc_rel32_effect_exact 0x100002a07 5 0xffffff66) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned2a07 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2a07 wide).off (op2a07 wide).raw := by
  change Slice image 0x2a07 [0x0F, 0x85, 0x66, 0xFF, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op2a0d (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2a0d [0xB8, 0x01, 0x00, 0x00, 0x00]
    (mov_r32_imm32_effect_step 0x100002a0d 0xb8 (by decide) 0x1)
    (mov_r32_imm32_effect_exact 0x100002a0d 0xb8 (by decide) 0x1)

theorem pinned2a0d (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2a0d wide).off (op2a0d wide).raw := by
  change Slice image 0x2a0d [0xB8, 0x01, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2a12 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2a12 [0x5D]
    (pop_r64_effect_step_data 0x100002a12 0x5d (by decide) (by decide))
    (pop_r64_effect_exact_data 0x100002a12 0x5d (by decide))

theorem pinned2a12 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2a12 wide).off (op2a12 wide).raw := by
  change Slice image 0x2a12 [0x5D]
  exact sectionAt (by decide +kernel)

noncomputable def op2a13 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2a13 [0xC3]
    (ret_effect_step_data 0x100002a13)
    (ret_effect_exact_data 0x100002a13)

theorem pinned2a13 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2a13 wide).off (op2a13 wide).raw := by
  change Slice image 0x2a13 [0xC3]
  exact sectionAt (by decide +kernel)

noncomputable def op2a14 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2a14 [0xB8, 0x01, 0x00, 0x00, 0x00]
    (mov_r32_imm32_effect_step 0x100002a14 0xb8 (by decide) 0x1)
    (mov_r32_imm32_effect_exact 0x100002a14 0xb8 (by decide) 0x1)

theorem pinned2a14 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2a14 wide).off (op2a14 wide).raw := by
  change Slice image 0x2a14 [0xB8, 0x01, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2a19 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2a19 [0xC3]
    (ret_effect_step_data 0x100002a19)
    (ret_effect_exact_data 0x100002a19)

theorem pinned2a19 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2a19 wide).off (op2a19 wide).raw := by
  change Slice image 0x2a19 [0xC3]
  exact sectionAt (by decide +kernel)

noncomputable def op2a1a [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2a1a [0x55]
    (push_r64_effect_step_data 0x100002a1a 0x55 (by decide))
    (push_r64_effect_exact_data 0x100002a1a 0x55 (by decide))

theorem pinned2a1a [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2a1a wide).off (op2a1a wide).raw := by
  change Slice image 0x2a1a [0x55]
  exact sectionAt (by decide +kernel)

noncomputable def op2a1b (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2a1b [0x48, 0x89, 0xE5]
    (mov_r64_r64_effect_step 0x100002a1b 0x48 0xe5 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100002a1b 0x48 0xe5 (by decide) (by decide))

theorem pinned2a1b (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2a1b wide).off (op2a1b wide).raw := by
  change Slice image 0x2a1b [0x48, 0x89, 0xE5]
  exact sectionAt (by decide +kernel)

noncomputable def op2a1e [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2a1e [0x41, 0x57]
    (push_r64_rex_effect_step_data 0x100002a1e 0x41 0x57 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x100002a1e 0x41 0x57 (by decide) (by decide))

theorem pinned2a1e [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2a1e wide).off (op2a1e wide).raw := by
  change Slice image 0x2a1e [0x41, 0x57]
  exact sectionAt (by decide +kernel)

noncomputable def op2a20 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2a20 [0x41, 0x56]
    (push_r64_rex_effect_step_data 0x100002a20 0x41 0x56 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x100002a20 0x41 0x56 (by decide) (by decide))

theorem pinned2a20 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2a20 wide).off (op2a20 wide).raw := by
  change Slice image 0x2a20 [0x41, 0x56]
  exact sectionAt (by decide +kernel)

noncomputable def op2a22 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2a22 [0x41, 0x54]
    (push_r64_rex_effect_step_data 0x100002a22 0x41 0x54 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x100002a22 0x41 0x54 (by decide) (by decide))

theorem pinned2a22 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2a22 wide).off (op2a22 wide).raw := by
  change Slice image 0x2a22 [0x41, 0x54]
  exact sectionAt (by decide +kernel)

noncomputable def op2a24 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2a24 [0x53]
    (push_r64_effect_step_data 0x100002a24 0x53 (by decide))
    (push_r64_effect_exact_data 0x100002a24 0x53 (by decide))

theorem pinned2a24 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2a24 wide).off (op2a24 wide).raw := by
  change Slice image 0x2a24 [0x53]
  exact sectionAt (by decide +kernel)

noncomputable def op2a25 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2a25 [0x31, 0xDB]
    (xor_r32_r32_effect_step 0x100002a25 0xdb (by decide))
    (xor_r32_r32_effect_exact 0x100002a25 0xdb (by decide))

theorem pinned2a25 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2a25 wide).off (op2a25 wide).raw := by
  change Slice image 0x2a25 [0x31, 0xDB]
  exact sectionAt (by decide +kernel)

noncomputable def op2a27 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2a27 [0x39, 0x57, 0x08]
    (cmp_m32_r32_effect_step_data 0x100002a27 2 (.base 7 (.d8 0x8)) (by decide) (by decide) (by decide))
    (cmp_m32_r32_effect_exact_data 0x100002a27 2 (.base 7 (.d8 0x8)) (by decide) (by decide) (by decide))

theorem pinned2a27 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2a27 wide).off (op2a27 wide).raw := by
  change Slice image 0x2a27 [0x39, 0x57, 0x08]
  exact sectionAt (by decide +kernel)

noncomputable def op2a2a [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2a2a [0x72, 0x24]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100002a2a)
      (jcc_rel8_effect_step 0x100002a2a 2 0x24) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100002a2a)
      (jcc_rel8_effect_exact 0x100002a2a 2 0x24) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned2a2a [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2a2a wide).off (op2a2a wide).raw := by
  change Slice image 0x2a2a [0x72, 0x24]
  exact sectionAt (by decide +kernel)

noncomputable def op2a2c (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2a2c [0x41, 0x89, 0xD6]
    (mov_r32_r32_rex_effect_step 0x100002a2c 0x41 0xd6 (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x100002a2c 0x41 0xd6 (by decide) (by decide))

theorem pinned2a2c (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2a2c wide).off (op2a2c wide).raw := by
  change Slice image 0x2a2c [0x41, 0x89, 0xD6]
  exact sectionAt (by decide +kernel)

noncomputable def op2a2f (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2a2f [0x49, 0x89, 0xFF]
    (mov_r64_r64_effect_step 0x100002a2f 0x49 0xff (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100002a2f 0x49 0xff (by decide) (by decide))

theorem pinned2a2f (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2a2f wide).off (op2a2f wide).raw := by
  change Slice image 0x2a2f [0x49, 0x89, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op2a32 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2a32 [0x48, 0x8B, 0x3F]
    (mov_r64_m64_effect_step_data 0x100002a32 0x48 (by decide) 7 (.base 7 .none) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x100002a32 0x48 (by decide) 7 (.base 7 .none) (by decide) (by decide) (by decide))

theorem pinned2a32 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2a32 wide).off (op2a32 wide).raw := by
  change Slice image 0x2a32 [0x48, 0x8B, 0x3F]
  exact sectionAt (by decide +kernel)

noncomputable def op2a35 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2a35 [0x41, 0x89, 0xD4]
    (mov_r32_r32_rex_effect_step 0x100002a35 0x41 0xd4 (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x100002a35 0x41 0xd4 (by decide) (by decide))

theorem pinned2a35 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2a35 wide).off (op2a35 wide).raw := by
  change Slice image 0x2a35 [0x41, 0x89, 0xD4]
  exact sectionAt (by decide +kernel)

noncomputable def op2a38 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2a38 [0x4C, 0x89, 0xE2]
    (mov_r64_r64_effect_step 0x100002a38 0x4c 0xe2 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100002a38 0x4c 0xe2 (by decide) (by decide))

theorem pinned2a38 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2a38 wide).off (op2a38 wide).raw := by
  change Slice image 0x2a38 [0x4C, 0x89, 0xE2]
  exact sectionAt (by decide +kernel)

noncomputable def op2a3b [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2a3b [0xE8, 0x5E, 0xD6, 0xFF, 0xFF]
    (call_rel32_effect_step_data 0x100002a3b 0xffffd65e (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x100002a3b 0xffffd65e (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned2a3b [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2a3b wide).off (op2a3b wide).raw := by
  change Slice image 0x2a3b [0xE8, 0x5E, 0xD6, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op2a40 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2a40 [0x85, 0xC0]
    (test_r32_r32_effect_step 0x100002a40 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x100002a40 0xc0 (by decide))

theorem pinned2a40 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2a40 wide).off (op2a40 wide).raw := by
  change Slice image 0x2a40 [0x85, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op2a42 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2a42 [0x75, 0x0C]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100002a42)
      (jcc_rel8_effect_step 0x100002a42 5 0xc) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100002a42)
      (jcc_rel8_effect_exact 0x100002a42 5 0xc) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned2a42 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2a42 wide).off (op2a42 wide).raw := by
  change Slice image 0x2a42 [0x75, 0x0C]
  exact sectionAt (by decide +kernel)

noncomputable def op2a44 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2a44 [0x4D, 0x01, 0x27]
    (add_m64_r64_effect_step_data 0x100002a44 0x4d (by decide) 4 (.base 15 .none) (by decide) (by decide) (by decide))
    (add_m64_r64_effect_exact_data 0x100002a44 0x4d (by decide) 4 (.base 15 .none) (by decide) (by decide) (by decide))

theorem pinned2a44 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2a44 wide).off (op2a44 wide).raw := by
  change Slice image 0x2a44 [0x4D, 0x01, 0x27]
  exact sectionAt (by decide +kernel)

noncomputable def op2a47 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2a47 [0x45, 0x29, 0x77, 0x08]
    (sub_m32_r32_rex_effect_step_data 0x100002a47 0x45 (by decide) 6 (.base 15 (.d8 0x8)) (by decide) (by decide) (by decide))
    (sub_m32_r32_rex_effect_exact_data 0x100002a47 0x45 (by decide) 6 (.base 15 (.d8 0x8)) (by decide) (by decide) (by decide))

theorem pinned2a47 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2a47 wide).off (op2a47 wide).raw := by
  change Slice image 0x2a47 [0x45, 0x29, 0x77, 0x08]
  exact sectionAt (by decide +kernel)

noncomputable def op2a4b (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2a4b [0xBB, 0x01, 0x00, 0x00, 0x00]
    (mov_r32_imm32_effect_step 0x100002a4b 0xbb (by decide) 0x1)
    (mov_r32_imm32_effect_exact 0x100002a4b 0xbb (by decide) 0x1)

theorem pinned2a4b (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2a4b wide).off (op2a4b wide).raw := by
  change Slice image 0x2a4b [0xBB, 0x01, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2a50 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2a50 [0x89, 0xD8]
    (mov_r32_r32_effect_step 0x100002a50 0xd8 (by decide))
    (mov_r32_r32_effect_exact 0x100002a50 0xd8 (by decide))

theorem pinned2a50 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2a50 wide).off (op2a50 wide).raw := by
  change Slice image 0x2a50 [0x89, 0xD8]
  exact sectionAt (by decide +kernel)

noncomputable def op2a52 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2a52 [0x5B]
    (pop_r64_effect_step_data 0x100002a52 0x5b (by decide) (by decide))
    (pop_r64_effect_exact_data 0x100002a52 0x5b (by decide))

theorem pinned2a52 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2a52 wide).off (op2a52 wide).raw := by
  change Slice image 0x2a52 [0x5B]
  exact sectionAt (by decide +kernel)

noncomputable def op2a53 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2a53 [0x41, 0x5C]
    (pop_r64_rex_effect_step_data 0x100002a53 0x41 0x5c (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x100002a53 0x41 0x5c (by decide) (by decide))

theorem pinned2a53 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2a53 wide).off (op2a53 wide).raw := by
  change Slice image 0x2a53 [0x41, 0x5C]
  exact sectionAt (by decide +kernel)

noncomputable def op2a55 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2a55 [0x41, 0x5E]
    (pop_r64_rex_effect_step_data 0x100002a55 0x41 0x5e (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x100002a55 0x41 0x5e (by decide) (by decide))

theorem pinned2a55 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2a55 wide).off (op2a55 wide).raw := by
  change Slice image 0x2a55 [0x41, 0x5E]
  exact sectionAt (by decide +kernel)

noncomputable def op2a57 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2a57 [0x41, 0x5F]
    (pop_r64_rex_effect_step_data 0x100002a57 0x41 0x5f (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x100002a57 0x41 0x5f (by decide) (by decide))

theorem pinned2a57 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2a57 wide).off (op2a57 wide).raw := by
  change Slice image 0x2a57 [0x41, 0x5F]
  exact sectionAt (by decide +kernel)

noncomputable def op2a59 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2a59 [0x5D]
    (pop_r64_effect_step_data 0x100002a59 0x5d (by decide) (by decide))
    (pop_r64_effect_exact_data 0x100002a59 0x5d (by decide))

theorem pinned2a59 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2a59 wide).off (op2a59 wide).raw := by
  change Slice image 0x2a59 [0x5D]
  exact sectionAt (by decide +kernel)

noncomputable def op2a5a [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2a5a [0xC3]
    (ret_effect_step_data 0x100002a5a)
    (ret_effect_exact_data 0x100002a5a)

theorem pinned2a5a [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2a5a wide).off (op2a5a wide).raw := by
  change Slice image 0x2a5a [0xC3]
  exact sectionAt (by decide +kernel)

noncomputable def op2a5b [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2a5b [0x55]
    (push_r64_effect_step_data 0x100002a5b 0x55 (by decide))
    (push_r64_effect_exact_data 0x100002a5b 0x55 (by decide))

theorem pinned2a5b [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2a5b wide).off (op2a5b wide).raw := by
  change Slice image 0x2a5b [0x55]
  exact sectionAt (by decide +kernel)

noncomputable def op2a5c (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2a5c [0x48, 0x89, 0xE5]
    (mov_r64_r64_effect_step 0x100002a5c 0x48 0xe5 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100002a5c 0x48 0xe5 (by decide) (by decide))

theorem pinned2a5c (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2a5c wide).off (op2a5c wide).raw := by
  change Slice image 0x2a5c [0x48, 0x89, 0xE5]
  exact sectionAt (by decide +kernel)

noncomputable def op2a5f [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2a5f [0x41, 0x57]
    (push_r64_rex_effect_step_data 0x100002a5f 0x41 0x57 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x100002a5f 0x41 0x57 (by decide) (by decide))

theorem pinned2a5f [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2a5f wide).off (op2a5f wide).raw := by
  change Slice image 0x2a5f [0x41, 0x57]
  exact sectionAt (by decide +kernel)

noncomputable def op2a61 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2a61 [0x41, 0x56]
    (push_r64_rex_effect_step_data 0x100002a61 0x41 0x56 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x100002a61 0x41 0x56 (by decide) (by decide))

theorem pinned2a61 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2a61 wide).off (op2a61 wide).raw := by
  change Slice image 0x2a61 [0x41, 0x56]
  exact sectionAt (by decide +kernel)

noncomputable def op2a63 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2a63 [0x41, 0x55]
    (push_r64_rex_effect_step_data 0x100002a63 0x41 0x55 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x100002a63 0x41 0x55 (by decide) (by decide))

theorem pinned2a63 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2a63 wide).off (op2a63 wide).raw := by
  change Slice image 0x2a63 [0x41, 0x55]
  exact sectionAt (by decide +kernel)

noncomputable def op2a65 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2a65 [0x41, 0x54]
    (push_r64_rex_effect_step_data 0x100002a65 0x41 0x54 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x100002a65 0x41 0x54 (by decide) (by decide))

theorem pinned2a65 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2a65 wide).off (op2a65 wide).raw := by
  change Slice image 0x2a65 [0x41, 0x54]
  exact sectionAt (by decide +kernel)

noncomputable def op2a67 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2a67 [0x53]
    (push_r64_effect_step_data 0x100002a67 0x53 (by decide))
    (push_r64_effect_exact_data 0x100002a67 0x53 (by decide))

theorem pinned2a67 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2a67 wide).off (op2a67 wide).raw := by
  change Slice image 0x2a67 [0x53]
  exact sectionAt (by decide +kernel)

noncomputable def op2a68 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2a68 [0x50]
    (push_r64_effect_step_data 0x100002a68 0x50 (by decide))
    (push_r64_effect_exact_data 0x100002a68 0x50 (by decide))

theorem pinned2a68 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2a68 wide).off (op2a68 wide).raw := by
  change Slice image 0x2a68 [0x50]
  exact sectionAt (by decide +kernel)

noncomputable def op2a69 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2a69 [0x89, 0xD3]
    (mov_r32_r32_effect_step 0x100002a69 0xd3 (by decide))
    (mov_r32_r32_effect_exact 0x100002a69 0xd3 (by decide))

theorem pinned2a69 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2a69 wide).off (op2a69 wide).raw := by
  change Slice image 0x2a69 [0x89, 0xD3]
  exact sectionAt (by decide +kernel)

noncomputable def op2a6b (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2a6b [0x41, 0x89, 0xF7]
    (mov_r32_r32_rex_effect_step 0x100002a6b 0x41 0xf7 (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x100002a6b 0x41 0xf7 (by decide) (by decide))

theorem pinned2a6b (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2a6b wide).off (op2a6b wide).raw := by
  change Slice image 0x2a6b [0x41, 0x89, 0xF7]
  exact sectionAt (by decide +kernel)

noncomputable def op2a6e (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2a6e [0x49, 0x89, 0xFC]
    (mov_r64_r64_effect_step 0x100002a6e 0x49 0xfc (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100002a6e 0x49 0xfc (by decide) (by decide))

theorem pinned2a6e (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2a6e wide).off (op2a6e wide).raw := by
  change Slice image 0x2a6e [0x49, 0x89, 0xFC]
  exact sectionAt (by decide +kernel)

noncomputable def op2a71 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2a71 [0x48, 0x8D, 0x35, 0x46, 0x4B, 0x02, 0x00]
    (lea_r64_effect_step 0x100002a71 0x48 (by decide) 6 (.rip 0x24b46) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100002a71 0x48 (by decide) 6 (.rip 0x24b46) (by decide) (by decide) (by decide))

theorem pinned2a71 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2a71 wide).off (op2a71 wide).raw := by
  change Slice image 0x2a71 [0x48, 0x8D, 0x35, 0x46, 0x4B, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2a78 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2a78 [0xBA, 0x01, 0x00, 0x00, 0x00]
    (mov_r32_imm32_effect_step 0x100002a78 0xba (by decide) 0x1)
    (mov_r32_imm32_effect_exact 0x100002a78 0xba (by decide) 0x1)

theorem pinned2a78 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2a78 wide).off (op2a78 wide).raw := by
  change Slice image 0x2a78 [0xBA, 0x01, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2a7d [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2a7d [0xE8, 0x98, 0xFF, 0xFF, 0xFF]
    (call_rel32_effect_step_data 0x100002a7d 0xffffff98 (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x100002a7d 0xffffff98 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned2a7d [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2a7d wide).off (op2a7d wide).raw := by
  change Slice image 0x2a7d [0xE8, 0x98, 0xFF, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op2a82 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2a82 [0x45, 0x31, 0xF6]
    (xor_r32_r32_rex_effect_step 0x100002a82 0x45 0xf6 (by decide) (by decide))
    (xor_r32_r32_rex_effect_exact 0x100002a82 0x45 0xf6 (by decide) (by decide))

theorem pinned2a82 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2a82 wide).off (op2a82 wide).raw := by
  change Slice image 0x2a82 [0x45, 0x31, 0xF6]
  exact sectionAt (by decide +kernel)

noncomputable def op2a85 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2a85 [0x85, 0xC0]
    (test_r32_r32_effect_step 0x100002a85 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x100002a85 0xc0 (by decide))

theorem pinned2a85 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2a85 wide).off (op2a85 wide).raw := by
  change Slice image 0x2a85 [0x85, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op2a87 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2a87 [0x0F, 0x84, 0x28, 0x01, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100002a87)
      (jcc_rel32_effect_step 0x100002a87 4 0x128) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100002a87)
      (jcc_rel32_effect_exact 0x100002a87 4 0x128) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned2a87 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2a87 wide).off (op2a87 wide).raw := by
  change Slice image 0x2a87 [0x0F, 0x84, 0x28, 0x01, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2a8d [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2a8d [0x41, 0x8B, 0x44, 0x24, 0x08]
    (mov_r32_m32_effect_step_data 0x100002a8d 0x41 (by decide) 0 (.sib 12 none 0 (.d8 0x8)) (by decide) (by decide) (by decide))
    (mov_r32_m32_effect_exact_data 0x100002a8d 0x41 (by decide) 0 (.sib 12 none 0 (.d8 0x8)) (by decide) (by decide) (by decide))

theorem pinned2a8d [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2a8d wide).off (op2a8d wide).raw := by
  change Slice image 0x2a8d [0x41, 0x8B, 0x44, 0x24, 0x08]
  exact sectionAt (by decide +kernel)

noncomputable def op2a92 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2a92 [0x85, 0xC0]
    (test_r32_r32_effect_step 0x100002a92 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x100002a92 0xc0 (by decide))

theorem pinned2a92 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2a92 wide).off (op2a92 wide).raw := by
  change Slice image 0x2a92 [0x85, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op2a94 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2a94 [0x0F, 0x84, 0x1B, 0x01, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100002a94)
      (jcc_rel32_effect_step 0x100002a94 4 0x11b) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100002a94)
      (jcc_rel32_effect_exact 0x100002a94 4 0x11b) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned2a94 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2a94 wide).off (op2a94 wide).raw := by
  change Slice image 0x2a94 [0x0F, 0x84, 0x1B, 0x01, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2a9a (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2a9a [0x45, 0x31, 0xED]
    (xor_r32_r32_rex_effect_step 0x100002a9a 0x45 0xed (by decide) (by decide))
    (xor_r32_r32_rex_effect_exact 0x100002a9a 0x45 0xed (by decide) (by decide))

theorem pinned2a9a (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2a9a wide).off (op2a9a wide).raw := by
  change Slice image 0x2a9a [0x45, 0x31, 0xED]
  exact sectionAt (by decide +kernel)

noncomputable def op2a9d (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2a9d [0x45, 0x31, 0xF6]
    (xor_r32_r32_rex_effect_step 0x100002a9d 0x45 0xf6 (by decide) (by decide))
    (xor_r32_r32_rex_effect_exact 0x100002a9d 0x45 0xf6 (by decide) (by decide))

theorem pinned2a9d (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2a9d wide).off (op2a9d wide).raw := by
  change Slice image 0x2a9d [0x45, 0x31, 0xF6]
  exact sectionAt (by decide +kernel)

noncomputable def op2aa0 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2aa0 [0x49, 0x8B, 0x0C, 0x24]
    (mov_r64_m64_effect_step_data 0x100002aa0 0x49 (by decide) 1 (.sib 12 none 0 .none) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x100002aa0 0x49 (by decide) 1 (.sib 12 none 0 .none) (by decide) (by decide) (by decide))

theorem pinned2aa0 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2aa0 wide).off (op2aa0 wide).raw := by
  change Slice image 0x2aa0 [0x49, 0x8B, 0x0C, 0x24]
  exact sectionAt (by decide +kernel)

noncomputable def op2aa4 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2aa4 [0x48, 0x8D, 0x51, 0x01]
    (lea_r64_effect_step 0x100002aa4 0x48 (by decide) 2 (.base 1 (.d8 0x1)) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100002aa4 0x48 (by decide) 2 (.base 1 (.d8 0x1)) (by decide) (by decide) (by decide))

theorem pinned2aa4 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2aa4 wide).off (op2aa4 wide).raw := by
  change Slice image 0x2aa4 [0x48, 0x8D, 0x51, 0x01]
  exact sectionAt (by decide +kernel)

noncomputable def op2aa8 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2aa8 [0x49, 0x89, 0x14, 0x24]
    (mov_m64_r64_effect_step_data 0x100002aa8 0x49 (by decide) 2 (.sib 12 none 0 .none) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x100002aa8 0x49 (by decide) 2 (.sib 12 none 0 .none) (by decide) (by decide) (by decide))

theorem pinned2aa8 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2aa8 wide).off (op2aa8 wide).raw := by
  change Slice image 0x2aa8 [0x49, 0x89, 0x14, 0x24]
  exact sectionAt (by decide +kernel)

noncomputable def op2aac [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2aac [0x8A, 0x09]
    (mov_r8_m8_effect_step_data 0x100002aac 1 (by decide) (.base 1 .none) (by decide) (by decide) (by decide))
    (mov_r8_m8_effect_exact_data 0x100002aac 1 (by decide) (.base 1 .none) (by decide) (by decide) (by decide))

theorem pinned2aac [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2aac wide).off (op2aac wide).raw := by
  change Slice image 0x2aac [0x8A, 0x09]
  exact sectionAt (by decide +kernel)

noncomputable def op2aae (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2aae [0xFF, 0xC8]
    (dec_r32_effect_step 0x100002aae 0xc8 (by decide) (by decide))
    (dec_r32_effect_exact 0x100002aae 0xc8 (by decide) (by decide))

theorem pinned2aae (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2aae wide).off (op2aae wide).raw := by
  change Slice image 0x2aae [0xFF, 0xC8]
  exact sectionAt (by decide +kernel)

noncomputable def op2ab0 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2ab0 [0x41, 0x89, 0x44, 0x24, 0x08]
    (mov_m32_r32_effect_step_data 0x100002ab0 0x41 (by decide) 0 (.sib 12 none 0 (.d8 0x8)) (by decide) (by decide) (by decide))
    (mov_m32_r32_effect_exact_data 0x100002ab0 0x41 (by decide) 0 (.sib 12 none 0 (.d8 0x8)) (by decide) (by decide) (by decide))

theorem pinned2ab0 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2ab0 wide).off (op2ab0 wide).raw := by
  change Slice image 0x2ab0 [0x41, 0x89, 0x44, 0x24, 0x08]
  exact sectionAt (by decide +kernel)

noncomputable def op2ab5 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2ab5 [0x80, 0xF9, 0x22]
    (cmp_r8_imm8_effect_step 0x100002ab5 0xf9 0x22 (by decide) (by decide) (by decide))
    (cmp_r8_imm8_effect_exact 0x100002ab5 0xf9 0x22 (by decide) (by decide) (by decide))

theorem pinned2ab5 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2ab5 wide).off (op2ab5 wide).raw := by
  change Slice image 0x2ab5 [0x80, 0xF9, 0x22]
  exact sectionAt (by decide +kernel)

noncomputable def op2ab8 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2ab8 [0x0F, 0x84, 0xED, 0x00, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100002ab8)
      (jcc_rel32_effect_step 0x100002ab8 4 0xed) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100002ab8)
      (jcc_rel32_effect_exact 0x100002ab8 4 0xed) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned2ab8 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2ab8 wide).off (op2ab8 wide).raw := by
  change Slice image 0x2ab8 [0x0F, 0x84, 0xED, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2abe (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2abe [0x80, 0xF9, 0x20]
    (cmp_r8_imm8_effect_step 0x100002abe 0xf9 0x20 (by decide) (by decide) (by decide))
    (cmp_r8_imm8_effect_exact 0x100002abe 0xf9 0x20 (by decide) (by decide) (by decide))

theorem pinned2abe (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2abe wide).off (op2abe wide).raw := by
  change Slice image 0x2abe [0x80, 0xF9, 0x20]
  exact sectionAt (by decide +kernel)

noncomputable def op2ac1 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2ac1 [0x0F, 0x82, 0xEE, 0x00, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100002ac1)
      (jcc_rel32_effect_step 0x100002ac1 2 0xee) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100002ac1)
      (jcc_rel32_effect_exact 0x100002ac1 2 0xee) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned2ac1 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2ac1 wide).off (op2ac1 wide).raw := by
  change Slice image 0x2ac1 [0x0F, 0x82, 0xEE, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2ac7 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2ac7 [0x41, 0xFF, 0xC5]
    (inc_r32_rex_effect_step 0x100002ac7 0x41 0xc5 (by decide) (by decide) (by decide))
    (inc_r32_rex_effect_exact 0x100002ac7 0x41 0xc5 (by decide) (by decide) (by decide))

theorem pinned2ac7 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2ac7 wide).off (op2ac7 wide).raw := by
  change Slice image 0x2ac7 [0x41, 0xFF, 0xC5]
  exact sectionAt (by decide +kernel)

noncomputable def op2aca (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2aca [0x45, 0x39, 0xFD]
    (cmp_r32_r32_rex_effect_step 0x100002aca 0x45 0xfd (by decide) (by decide))
    (cmp_r32_r32_rex_effect_exact 0x100002aca 0x45 0xfd (by decide) (by decide))

theorem pinned2aca (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2aca wide).off (op2aca wide).raw := by
  change Slice image 0x2aca [0x45, 0x39, 0xFD]
  exact sectionAt (by decide +kernel)

noncomputable def op2acd [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2acd [0x0F, 0x87, 0xE2, 0x00, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100002acd)
      (jcc_rel32_effect_step 0x100002acd 7 0xe2) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100002acd)
      (jcc_rel32_effect_exact 0x100002acd 7 0xe2) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned2acd [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2acd wide).off (op2acd wide).raw := by
  change Slice image 0x2acd [0x0F, 0x87, 0xE2, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2ad3 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2ad3 [0x80, 0xF9, 0x5C]
    (cmp_r8_imm8_effect_step 0x100002ad3 0xf9 0x5c (by decide) (by decide) (by decide))
    (cmp_r8_imm8_effect_exact 0x100002ad3 0xf9 0x5c (by decide) (by decide) (by decide))

theorem pinned2ad3 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2ad3 wide).off (op2ad3 wide).raw := by
  change Slice image 0x2ad3 [0x80, 0xF9, 0x5C]
  exact sectionAt (by decide +kernel)

noncomputable def op2ad6 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2ad6 [0x75, 0x30]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100002ad6)
      (jcc_rel8_effect_step 0x100002ad6 5 0x30) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100002ad6)
      (jcc_rel8_effect_exact 0x100002ad6 5 0x30) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned2ad6 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2ad6 wide).off (op2ad6 wide).raw := by
  change Slice image 0x2ad6 [0x75, 0x30]
  exact sectionAt (by decide +kernel)

noncomputable def op2ad8 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2ad8 [0x4C, 0x89, 0xE7]
    (mov_r64_r64_effect_step 0x100002ad8 0x4c 0xe7 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100002ad8 0x4c 0xe7 (by decide) (by decide))

theorem pinned2ad8 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2ad8 wide).off (op2ad8 wide).raw := by
  change Slice image 0x2ad8 [0x4C, 0x89, 0xE7]
  exact sectionAt (by decide +kernel)

noncomputable def op2adb (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2adb [0x48, 0x8D, 0x35, 0x2E, 0x47, 0x02, 0x00]
    (lea_r64_effect_step 0x100002adb 0x48 (by decide) 6 (.rip 0x2472e) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100002adb 0x48 (by decide) 6 (.rip 0x2472e) (by decide) (by decide) (by decide))

theorem pinned2adb (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2adb wide).off (op2adb wide).raw := by
  change Slice image 0x2adb [0x48, 0x8D, 0x35, 0x2E, 0x47, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2ae2 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2ae2 [0xBA, 0x01, 0x00, 0x00, 0x00]
    (mov_r32_imm32_effect_step 0x100002ae2 0xba (by decide) 0x1)
    (mov_r32_imm32_effect_exact 0x100002ae2 0xba (by decide) 0x1)

theorem pinned2ae2 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2ae2 wide).off (op2ae2 wide).raw := by
  change Slice image 0x2ae2 [0xBA, 0x01, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2ae7 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2ae7 [0xE8, 0x2E, 0xFF, 0xFF, 0xFF]
    (call_rel32_effect_step_data 0x100002ae7 0xffffff2e (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x100002ae7 0xffffff2e (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned2ae7 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2ae7 wide).off (op2ae7 wide).raw := by
  change Slice image 0x2ae7 [0xE8, 0x2E, 0xFF, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op2aec (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2aec [0x85, 0xC0]
    (test_r32_r32_effect_step 0x100002aec 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x100002aec 0xc0 (by decide))

theorem pinned2aec (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2aec wide).off (op2aec wide).raw := by
  change Slice image 0x2aec [0x85, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op2aee [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2aee [0x75, 0x18]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100002aee)
      (jcc_rel8_effect_step 0x100002aee 5 0x18) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100002aee)
      (jcc_rel8_effect_exact 0x100002aee 5 0x18) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned2aee [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2aee wide).off (op2aee wide).raw := by
  change Slice image 0x2aee [0x75, 0x18]
  exact sectionAt (by decide +kernel)

noncomputable def op2af0 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2af0 [0x4C, 0x89, 0xE7]
    (mov_r64_r64_effect_step 0x100002af0 0x4c 0xe7 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100002af0 0x4c 0xe7 (by decide) (by decide))

theorem pinned2af0 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2af0 wide).off (op2af0 wide).raw := by
  change Slice image 0x2af0 [0x4C, 0x89, 0xE7]
  exact sectionAt (by decide +kernel)

noncomputable def op2af3 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2af3 [0x48, 0x8D, 0x35, 0xC4, 0x4A, 0x02, 0x00]
    (lea_r64_effect_step 0x100002af3 0x48 (by decide) 6 (.rip 0x24ac4) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100002af3 0x48 (by decide) 6 (.rip 0x24ac4) (by decide) (by decide) (by decide))

theorem pinned2af3 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2af3 wide).off (op2af3 wide).raw := by
  change Slice image 0x2af3 [0x48, 0x8D, 0x35, 0xC4, 0x4A, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2afa (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2afa [0xBA, 0x01, 0x00, 0x00, 0x00]
    (mov_r32_imm32_effect_step 0x100002afa 0xba (by decide) 0x1)
    (mov_r32_imm32_effect_exact 0x100002afa 0xba (by decide) 0x1)

theorem pinned2afa (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2afa wide).off (op2afa wide).raw := by
  change Slice image 0x2afa [0xBA, 0x01, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2aff [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2aff [0xE8, 0x16, 0xFF, 0xFF, 0xFF]
    (call_rel32_effect_step_data 0x100002aff 0xffffff16 (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x100002aff 0xffffff16 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned2aff [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2aff wide).off (op2aff wide).raw := by
  change Slice image 0x2aff [0xE8, 0x16, 0xFF, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op2b04 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2b04 [0x85, 0xC0]
    (test_r32_r32_effect_step 0x100002b04 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x100002b04 0xc0 (by decide))

theorem pinned2b04 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2b04 wide).off (op2b04 wide).raw := by
  change Slice image 0x2b04 [0x85, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op2b06 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2b06 [0x74, 0x0E]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100002b06)
      (jcc_rel8_effect_step 0x100002b06 4 0xe) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100002b06)
      (jcc_rel8_effect_exact 0x100002b06 4 0xe) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned2b06 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2b06 wide).off (op2b06 wide).raw := by
  change Slice image 0x2b06 [0x74, 0x0E]
  exact sectionAt (by decide +kernel)

noncomputable def op2b08 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2b08 [0x41, 0x8B, 0x44, 0x24, 0x08]
    (mov_r32_m32_effect_step_data 0x100002b08 0x41 (by decide) 0 (.sib 12 none 0 (.d8 0x8)) (by decide) (by decide) (by decide))
    (mov_r32_m32_effect_exact_data 0x100002b08 0x41 (by decide) 0 (.sib 12 none 0 (.d8 0x8)) (by decide) (by decide) (by decide))

theorem pinned2b08 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2b08 wide).off (op2b08 wide).raw := by
  change Slice image 0x2b08 [0x41, 0x8B, 0x44, 0x24, 0x08]
  exact sectionAt (by decide +kernel)

noncomputable def op2b0d (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2b0d [0x85, 0xC0]
    (test_r32_r32_effect_step 0x100002b0d 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x100002b0d 0xc0 (by decide))

theorem pinned2b0d (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2b0d wide).off (op2b0d wide).raw := by
  change Slice image 0x2b0d [0x85, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op2b0f [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2b0f [0x75, 0x8F]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100002b0f)
      (jcc_rel8_effect_step 0x100002b0f 5 0x8f) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100002b0f)
      (jcc_rel8_effect_exact 0x100002b0f 5 0x8f) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned2b0f [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2b0f wide).off (op2b0f wide).raw := by
  change Slice image 0x2b0f [0x75, 0x8F]
  exact sectionAt (by decide +kernel)

noncomputable def op2b11 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2b11 [0xE9, 0x9F, 0x00, 0x00, 0x00]
    (jmp_rel32_effect_step_data 0x100002b11 0x9f (Nat.lt_of_lt_of_le (by decide) wide))
    (jmp_rel32_effect_exact_data 0x100002b11 0x9f (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned2b11 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2b11 wide).off (op2b11 wide).raw := by
  change Slice image 0x2b11 [0xE9, 0x9F, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2b16 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2b16 [0x4C, 0x89, 0xE7]
    (mov_r64_r64_effect_step 0x100002b16 0x4c 0xe7 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100002b16 0x4c 0xe7 (by decide) (by decide))

theorem pinned2b16 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2b16 wide).off (op2b16 wide).raw := by
  change Slice image 0x2b16 [0x4C, 0x89, 0xE7]
  exact sectionAt (by decide +kernel)

noncomputable def op2b19 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2b19 [0x48, 0x8D, 0x35, 0x0D, 0x47, 0x02, 0x00]
    (lea_r64_effect_step 0x100002b19 0x48 (by decide) 6 (.rip 0x2470d) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100002b19 0x48 (by decide) 6 (.rip 0x2470d) (by decide) (by decide) (by decide))

theorem pinned2b19 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2b19 wide).off (op2b19 wide).raw := by
  change Slice image 0x2b19 [0x48, 0x8D, 0x35, 0x0D, 0x47, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2b20 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2b20 [0xBA, 0x03, 0x00, 0x00, 0x00]
    (mov_r32_imm32_effect_step 0x100002b20 0xba (by decide) 0x3)
    (mov_r32_imm32_effect_exact 0x100002b20 0xba (by decide) 0x3)

theorem pinned2b20 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2b20 wide).off (op2b20 wide).raw := by
  change Slice image 0x2b20 [0xBA, 0x03, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2b25 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2b25 [0xE8, 0xF0, 0xFE, 0xFF, 0xFF]
    (call_rel32_effect_step_data 0x100002b25 0xfffffef0 (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x100002b25 0xfffffef0 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned2b25 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2b25 wide).off (op2b25 wide).raw := by
  change Slice image 0x2b25 [0xE8, 0xF0, 0xFE, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op2b2a (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2b2a [0x85, 0xC0]
    (test_r32_r32_effect_step 0x100002b2a 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x100002b2a 0xc0 (by decide))

theorem pinned2b2a (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2b2a wide).off (op2b2a wide).raw := by
  change Slice image 0x2b2a [0x85, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op2b2c [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2b2c [0x0F, 0x84, 0x83, 0x00, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100002b2c)
      (jcc_rel32_effect_step 0x100002b2c 4 0x83) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100002b2c)
      (jcc_rel32_effect_exact 0x100002b2c 4 0x83) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned2b2c [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2b2c wide).off (op2b2c wide).raw := by
  change Slice image 0x2b2c [0x0F, 0x84, 0x83, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2b32 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2b32 [0x41, 0x8B, 0x44, 0x24, 0x08]
    (mov_r32_m32_effect_step_data 0x100002b32 0x41 (by decide) 0 (.sib 12 none 0 (.d8 0x8)) (by decide) (by decide) (by decide))
    (mov_r32_m32_effect_exact_data 0x100002b32 0x41 (by decide) 0 (.sib 12 none 0 (.d8 0x8)) (by decide) (by decide) (by decide))

theorem pinned2b32 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2b32 wide).off (op2b32 wide).raw := by
  change Slice image 0x2b32 [0x41, 0x8B, 0x44, 0x24, 0x08]
  exact sectionAt (by decide +kernel)

noncomputable def op2b37 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2b37 [0x83, 0xF8, 0x02]
    (cmp_r32_imm8_effect_step 0x100002b37 0xf8 0x2 (by decide) (by decide))
    (cmp_r32_imm8_effect_exact 0x100002b37 0xf8 0x2 (by decide) (by decide))

theorem pinned2b37 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2b37 wide).off (op2b37 wide).raw := by
  change Slice image 0x2b37 [0x83, 0xF8, 0x02]
  exact sectionAt (by decide +kernel)

noncomputable def op2b3a [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2b3a [0x72, 0x79]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100002b3a)
      (jcc_rel8_effect_step 0x100002b3a 2 0x79) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100002b3a)
      (jcc_rel8_effect_exact 0x100002b3a 2 0x79) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned2b3a [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2b3a wide).off (op2b3a wide).raw := by
  change Slice image 0x2b3a [0x72, 0x79]
  exact sectionAt (by decide +kernel)

noncomputable def op2b3c [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2b3c [0x49, 0x8B, 0x0C, 0x24]
    (mov_r64_m64_effect_step_data 0x100002b3c 0x49 (by decide) 1 (.sib 12 none 0 .none) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x100002b3c 0x49 (by decide) 1 (.sib 12 none 0 .none) (by decide) (by decide) (by decide))

theorem pinned2b3c [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2b3c wide).off (op2b3c wide).raw := by
  change Slice image 0x2b3c [0x49, 0x8B, 0x0C, 0x24]
  exact sectionAt (by decide +kernel)

noncomputable def op2b40 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2b40 [0x0F, 0xB6, 0x11]
    (movzx_r32_m8_effect_step_data 0x100002b40 2 (.base 1 .none) (by decide) (by decide) (by decide))
    (movzx_r32_m8_effect_exact_data 0x100002b40 2 (.base 1 .none) (by decide) (by decide) (by decide))

theorem pinned2b40 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2b40 wide).off (op2b40 wide).raw := by
  change Slice image 0x2b40 [0x0F, 0xB6, 0x11]
  exact sectionAt (by decide +kernel)

noncomputable def op2b43 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2b43 [0x8D, 0x72, 0xD0]
    (lea_r32_effect_step 0x100002b43 6 (.base 2 (.d8 0xd0)) (by decide) (by decide) (by decide))
    (lea_r32_effect_exact 0x100002b43 6 (.base 2 (.d8 0xd0)) (by decide) (by decide) (by decide))

theorem pinned2b43 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2b43 wide).off (op2b43 wide).raw := by
  change Slice image 0x2b43 [0x8D, 0x72, 0xD0]
  exact sectionAt (by decide +kernel)

noncomputable def op2b46 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2b46 [0x40, 0x80, 0xFE, 0x09]
    (cmp_r8_imm8_rex_effect_step 0x100002b46 0x40 0xfe 0x9 (by decide) (by decide) (by decide))
    (cmp_r8_imm8_rex_effect_exact 0x100002b46 0x40 0xfe 0x9 (by decide) (by decide) (by decide))

theorem pinned2b46 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2b46 wide).off (op2b46 wide).raw := by
  change Slice image 0x2b46 [0x40, 0x80, 0xFE, 0x09]
  exact sectionAt (by decide +kernel)

noncomputable def op2b4a [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2b4a [0x77, 0x05]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100002b4a)
      (jcc_rel8_effect_step 0x100002b4a 7 0x5) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100002b4a)
      (jcc_rel8_effect_exact 0x100002b4a 7 0x5) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned2b4a [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2b4a wide).off (op2b4a wide).raw := by
  change Slice image 0x2b4a [0x77, 0x05]
  exact sectionAt (by decide +kernel)

noncomputable def op2b4c (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2b4c [0x83, 0xC2, 0xD0]
    (add_r32_imm8_effect_step 0x100002b4c 0xc2 0xd0 (by decide) (by decide))
    (add_r32_imm8_effect_exact 0x100002b4c 0xc2 0xd0 (by decide) (by decide))

theorem pinned2b4c (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2b4c wide).off (op2b4c wide).raw := by
  change Slice image 0x2b4c [0x83, 0xC2, 0xD0]
  exact sectionAt (by decide +kernel)

noncomputable def op2b4f [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2b4f [0xEB, 0x13]
    (jmp_rel8_effect_step_data 0x100002b4f 0x13 (Nat.lt_of_lt_of_le (by decide) wide))
    (jmp_rel8_effect_exact_data 0x100002b4f 0x13 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned2b4f [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2b4f wide).off (op2b4f wide).raw := by
  change Slice image 0x2b4f [0xEB, 0x13]
  exact sectionAt (by decide +kernel)

noncomputable def op2b51 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2b51 [0x8D, 0x72, 0x9F]
    (lea_r32_effect_step 0x100002b51 6 (.base 2 (.d8 0x9f)) (by decide) (by decide) (by decide))
    (lea_r32_effect_exact 0x100002b51 6 (.base 2 (.d8 0x9f)) (by decide) (by decide) (by decide))

theorem pinned2b51 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2b51 wide).off (op2b51 wide).raw := by
  change Slice image 0x2b51 [0x8D, 0x72, 0x9F]
  exact sectionAt (by decide +kernel)

noncomputable def op2b54 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2b54 [0x40, 0x80, 0xFE, 0x06]
    (cmp_r8_imm8_rex_effect_step 0x100002b54 0x40 0xfe 0x6 (by decide) (by decide) (by decide))
    (cmp_r8_imm8_rex_effect_exact 0x100002b54 0x40 0xfe 0x6 (by decide) (by decide) (by decide))

theorem pinned2b54 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2b54 wide).off (op2b54 wide).raw := by
  change Slice image 0x2b54 [0x40, 0x80, 0xFE, 0x06]
  exact sectionAt (by decide +kernel)

noncomputable def op2b58 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2b58 [0x72, 0x07]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100002b58)
      (jcc_rel8_effect_step 0x100002b58 2 0x7) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100002b58)
      (jcc_rel8_effect_exact 0x100002b58 2 0x7) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned2b58 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2b58 wide).off (op2b58 wide).raw := by
  change Slice image 0x2b58 [0x72, 0x07]
  exact sectionAt (by decide +kernel)

noncomputable def op2b5a (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2b5a [0xBA, 0xFF, 0xFF, 0xFF, 0xFF]
    (mov_r32_imm32_effect_step 0x100002b5a 0xba (by decide) 0xffffffff)
    (mov_r32_imm32_effect_exact 0x100002b5a 0xba (by decide) 0xffffffff)

theorem pinned2b5a (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2b5a wide).off (op2b5a wide).raw := by
  change Slice image 0x2b5a [0xBA, 0xFF, 0xFF, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op2b5f [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2b5f [0xEB, 0x03]
    (jmp_rel8_effect_step_data 0x100002b5f 0x3 (Nat.lt_of_lt_of_le (by decide) wide))
    (jmp_rel8_effect_exact_data 0x100002b5f 0x3 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned2b5f [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2b5f wide).off (op2b5f wide).raw := by
  change Slice image 0x2b5f [0xEB, 0x03]
  exact sectionAt (by decide +kernel)

noncomputable def op2b61 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2b61 [0x83, 0xC2, 0xA9]
    (add_r32_imm8_effect_step 0x100002b61 0xc2 0xa9 (by decide) (by decide))
    (add_r32_imm8_effect_exact 0x100002b61 0xc2 0xa9 (by decide) (by decide))

theorem pinned2b61 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2b61 wide).off (op2b61 wide).raw := by
  change Slice image 0x2b61 [0x83, 0xC2, 0xA9]
  exact sectionAt (by decide +kernel)

noncomputable def op2b64 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2b64 [0x0F, 0xB6, 0x71, 0x01]
    (movzx_r32_m8_effect_step_data 0x100002b64 6 (.base 1 (.d8 0x1)) (by decide) (by decide) (by decide))
    (movzx_r32_m8_effect_exact_data 0x100002b64 6 (.base 1 (.d8 0x1)) (by decide) (by decide) (by decide))

theorem pinned2b64 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2b64 wide).off (op2b64 wide).raw := by
  change Slice image 0x2b64 [0x0F, 0xB6, 0x71, 0x01]
  exact sectionAt (by decide +kernel)

noncomputable def op2b68 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2b68 [0x8D, 0x7E, 0xD0]
    (lea_r32_effect_step 0x100002b68 7 (.base 6 (.d8 0xd0)) (by decide) (by decide) (by decide))
    (lea_r32_effect_exact 0x100002b68 7 (.base 6 (.d8 0xd0)) (by decide) (by decide) (by decide))

theorem pinned2b68 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2b68 wide).off (op2b68 wide).raw := by
  change Slice image 0x2b68 [0x8D, 0x7E, 0xD0]
  exact sectionAt (by decide +kernel)

noncomputable def op2b6b (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2b6b [0x40, 0x80, 0xFF, 0x09]
    (cmp_r8_imm8_rex_effect_step 0x100002b6b 0x40 0xff 0x9 (by decide) (by decide) (by decide))
    (cmp_r8_imm8_rex_effect_exact 0x100002b6b 0x40 0xff 0x9 (by decide) (by decide) (by decide))

theorem pinned2b6b (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2b6b wide).off (op2b6b wide).raw := by
  change Slice image 0x2b6b [0x40, 0x80, 0xFF, 0x09]
  exact sectionAt (by decide +kernel)

noncomputable def op2b6f [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2b6f [0x77, 0x05]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100002b6f)
      (jcc_rel8_effect_step 0x100002b6f 7 0x5) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100002b6f)
      (jcc_rel8_effect_exact 0x100002b6f 7 0x5) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned2b6f [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2b6f wide).off (op2b6f wide).raw := by
  change Slice image 0x2b6f [0x77, 0x05]
  exact sectionAt (by decide +kernel)

noncomputable def op2b71 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2b71 [0x83, 0xC6, 0xD0]
    (add_r32_imm8_effect_step 0x100002b71 0xc6 0xd0 (by decide) (by decide))
    (add_r32_imm8_effect_exact 0x100002b71 0xc6 0xd0 (by decide) (by decide))

theorem pinned2b71 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2b71 wide).off (op2b71 wide).raw := by
  change Slice image 0x2b71 [0x83, 0xC6, 0xD0]
  exact sectionAt (by decide +kernel)

noncomputable def op2b74 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2b74 [0xEB, 0x13]
    (jmp_rel8_effect_step_data 0x100002b74 0x13 (Nat.lt_of_lt_of_le (by decide) wide))
    (jmp_rel8_effect_exact_data 0x100002b74 0x13 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned2b74 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2b74 wide).off (op2b74 wide).raw := by
  change Slice image 0x2b74 [0xEB, 0x13]
  exact sectionAt (by decide +kernel)

noncomputable def op2b76 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2b76 [0x8D, 0x7E, 0x9F]
    (lea_r32_effect_step 0x100002b76 7 (.base 6 (.d8 0x9f)) (by decide) (by decide) (by decide))
    (lea_r32_effect_exact 0x100002b76 7 (.base 6 (.d8 0x9f)) (by decide) (by decide) (by decide))

theorem pinned2b76 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2b76 wide).off (op2b76 wide).raw := by
  change Slice image 0x2b76 [0x8D, 0x7E, 0x9F]
  exact sectionAt (by decide +kernel)

noncomputable def op2b79 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2b79 [0x40, 0x80, 0xFF, 0x06]
    (cmp_r8_imm8_rex_effect_step 0x100002b79 0x40 0xff 0x6 (by decide) (by decide) (by decide))
    (cmp_r8_imm8_rex_effect_exact 0x100002b79 0x40 0xff 0x6 (by decide) (by decide) (by decide))

theorem pinned2b79 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2b79 wide).off (op2b79 wide).raw := by
  change Slice image 0x2b79 [0x40, 0x80, 0xFF, 0x06]
  exact sectionAt (by decide +kernel)

noncomputable def op2b7d [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2b7d [0x72, 0x07]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100002b7d)
      (jcc_rel8_effect_step 0x100002b7d 2 0x7) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100002b7d)
      (jcc_rel8_effect_exact 0x100002b7d 2 0x7) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned2b7d [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2b7d wide).off (op2b7d wide).raw := by
  change Slice image 0x2b7d [0x72, 0x07]
  exact sectionAt (by decide +kernel)

noncomputable def op2b7f (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2b7f [0xBE, 0xFF, 0xFF, 0xFF, 0xFF]
    (mov_r32_imm32_effect_step 0x100002b7f 0xbe (by decide) 0xffffffff)
    (mov_r32_imm32_effect_exact 0x100002b7f 0xbe (by decide) 0xffffffff)

theorem pinned2b7f (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2b7f wide).off (op2b7f wide).raw := by
  change Slice image 0x2b7f [0xBE, 0xFF, 0xFF, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op2b84 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2b84 [0xEB, 0x03]
    (jmp_rel8_effect_step_data 0x100002b84 0x3 (Nat.lt_of_lt_of_le (by decide) wide))
    (jmp_rel8_effect_exact_data 0x100002b84 0x3 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned2b84 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2b84 wide).off (op2b84 wide).raw := by
  change Slice image 0x2b84 [0xEB, 0x03]
  exact sectionAt (by decide +kernel)

noncomputable def op2b86 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2b86 [0x83, 0xC6, 0xA9]
    (add_r32_imm8_effect_step 0x100002b86 0xc6 0xa9 (by decide) (by decide))
    (add_r32_imm8_effect_exact 0x100002b86 0xc6 0xa9 (by decide) (by decide))

theorem pinned2b86 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2b86 wide).off (op2b86 wide).raw := by
  change Slice image 0x2b86 [0x83, 0xC6, 0xA9]
  exact sectionAt (by decide +kernel)

noncomputable def op2b89 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2b89 [0x83, 0xFA, 0x01]
    (cmp_r32_imm8_effect_step 0x100002b89 0xfa 0x1 (by decide) (by decide))
    (cmp_r32_imm8_effect_exact 0x100002b89 0xfa 0x1 (by decide) (by decide))

theorem pinned2b89 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2b89 wide).off (op2b89 wide).raw := by
  change Slice image 0x2b89 [0x83, 0xFA, 0x01]
  exact sectionAt (by decide +kernel)

noncomputable def op2b8c [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2b8c [0x77, 0x27]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100002b8c)
      (jcc_rel8_effect_step 0x100002b8c 7 0x27) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100002b8c)
      (jcc_rel8_effect_exact 0x100002b8c 7 0x27) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned2b8c [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2b8c wide).off (op2b8c wide).raw := by
  change Slice image 0x2b8c [0x77, 0x27]
  exact sectionAt (by decide +kernel)

noncomputable def op2b8e (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2b8e [0x85, 0xF6]
    (test_r32_r32_effect_step 0x100002b8e 0xf6 (by decide))
    (test_r32_r32_effect_exact 0x100002b8e 0xf6 (by decide))

theorem pinned2b8e (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2b8e wide).off (op2b8e wide).raw := by
  change Slice image 0x2b8e [0x85, 0xF6]
  exact sectionAt (by decide +kernel)

noncomputable def op2b90 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2b90 [0x78, 0x23]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100002b90)
      (jcc_rel8_effect_step 0x100002b90 8 0x23) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100002b90)
      (jcc_rel8_effect_exact 0x100002b90 8 0x23) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned2b90 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2b90 wide).off (op2b90 wide).raw := by
  change Slice image 0x2b90 [0x78, 0x23]
  exact sectionAt (by decide +kernel)

noncomputable def op2b92 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2b92 [0x09, 0xD6]
    (or_r32_r32_effect_step 0x100002b92 0xd6 (by decide))
    (or_r32_r32_effect_exact 0x100002b92 0xd6 (by decide))

theorem pinned2b92 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2b92 wide).off (op2b92 wide).raw := by
  change Slice image 0x2b92 [0x09, 0xD6]
  exact sectionAt (by decide +kernel)

noncomputable def op2b94 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2b94 [0x74, 0x1F]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100002b94)
      (jcc_rel8_effect_step 0x100002b94 4 0x1f) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100002b94)
      (jcc_rel8_effect_exact 0x100002b94 4 0x1f) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned2b94 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2b94 wide).off (op2b94 wide).raw := by
  change Slice image 0x2b94 [0x74, 0x1F]
  exact sectionAt (by decide +kernel)

noncomputable def op2b96 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2b96 [0x48, 0x83, 0xC1, 0x02]
    (add_r64_imm8_effect_step 0x100002b96 0x48 0xc1 0x2 (by decide) (by decide) (by decide))
    (add_r64_imm8_effect_exact 0x100002b96 0x48 0xc1 0x2 (by decide) (by decide) (by decide))

theorem pinned2b96 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2b96 wide).off (op2b96 wide).raw := by
  change Slice image 0x2b96 [0x48, 0x83, 0xC1, 0x02]
  exact sectionAt (by decide +kernel)

noncomputable def op2b9a [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2b9a [0x49, 0x89, 0x0C, 0x24]
    (mov_m64_r64_effect_step_data 0x100002b9a 0x49 (by decide) 1 (.sib 12 none 0 .none) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x100002b9a 0x49 (by decide) 1 (.sib 12 none 0 .none) (by decide) (by decide) (by decide))

theorem pinned2b9a [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2b9a wide).off (op2b9a wide).raw := by
  change Slice image 0x2b9a [0x49, 0x89, 0x0C, 0x24]
  exact sectionAt (by decide +kernel)

noncomputable def op2b9e (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2b9e [0x83, 0xC0, 0xFE]
    (add_r32_imm8_effect_step 0x100002b9e 0xc0 0xfe (by decide) (by decide))
    (add_r32_imm8_effect_exact 0x100002b9e 0xc0 0xfe (by decide) (by decide))

theorem pinned2b9e (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2b9e wide).off (op2b9e wide).raw := by
  change Slice image 0x2b9e [0x83, 0xC0, 0xFE]
  exact sectionAt (by decide +kernel)

noncomputable def op2ba1 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2ba1 [0x41, 0x89, 0x44, 0x24, 0x08]
    (mov_m32_r32_effect_step_data 0x100002ba1 0x41 (by decide) 0 (.sib 12 none 0 (.d8 0x8)) (by decide) (by decide) (by decide))
    (mov_m32_r32_effect_exact_data 0x100002ba1 0x41 (by decide) 0 (.sib 12 none 0 (.d8 0x8)) (by decide) (by decide) (by decide))

theorem pinned2ba1 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2ba1 wide).off (op2ba1 wide).raw := by
  change Slice image 0x2ba1 [0x41, 0x89, 0x44, 0x24, 0x08]
  exact sectionAt (by decide +kernel)

noncomputable def op2ba6 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2ba6 [0xE9, 0x62, 0xFF, 0xFF, 0xFF]
    (jmp_rel32_effect_step_data 0x100002ba6 0xffffff62 (Nat.lt_of_lt_of_le (by decide) wide))
    (jmp_rel32_effect_exact_data 0x100002ba6 0xffffff62 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned2ba6 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2ba6 wide).off (op2ba6 wide).raw := by
  change Slice image 0x2ba6 [0xE9, 0x62, 0xFF, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op2bab (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2bab [0x45, 0x31, 0xF6]
    (xor_r32_r32_rex_effect_step 0x100002bab 0x45 0xf6 (by decide) (by decide))
    (xor_r32_r32_rex_effect_exact 0x100002bab 0x45 0xf6 (by decide) (by decide))

theorem pinned2bab (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2bab wide).off (op2bab wide).raw := by
  change Slice image 0x2bab [0x45, 0x31, 0xF6]
  exact sectionAt (by decide +kernel)

noncomputable def op2bae (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2bae [0x41, 0x09, 0xDD]
    (or_r32_r32_rex_effect_step 0x100002bae 0x41 0xdd (by decide) (by decide))
    (or_r32_r32_rex_effect_exact 0x100002bae 0x41 0xdd (by decide) (by decide))

theorem pinned2bae (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2bae wide).off (op2bae wide).raw := by
  change Slice image 0x2bae [0x41, 0x09, 0xDD]
  exact sectionAt (by decide +kernel)

noncomputable def op2bb1 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2bb1 [0x41, 0x0F, 0x95, 0xC6]
    (StepEffect.atFlags fun c => (setcc_r8_rex_effect_step 0x100002bb1 5 0x41 (by decide) 0xc6 (by decide) c))
    (StepExact.atFlags fun c => (setcc_r8_rex_effect_exact 0x100002bb1 5 0x41 (by decide) 0xc6 (by decide) c))

theorem pinned2bb1 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2bb1 wide).off (op2bb1 wide).raw := by
  change Slice image 0x2bb1 [0x41, 0x0F, 0x95, 0xC6]
  exact sectionAt (by decide +kernel)

noncomputable def op2bb5 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2bb5 [0x44, 0x89, 0xF0]
    (mov_r32_r32_rex_effect_step 0x100002bb5 0x44 0xf0 (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x100002bb5 0x44 0xf0 (by decide) (by decide))

theorem pinned2bb5 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2bb5 wide).off (op2bb5 wide).raw := by
  change Slice image 0x2bb5 [0x44, 0x89, 0xF0]
  exact sectionAt (by decide +kernel)

noncomputable def op2bb8 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2bb8 [0x48, 0x83, 0xC4, 0x08]
    (add_r64_imm8_effect_step 0x100002bb8 0x48 0xc4 0x8 (by decide) (by decide) (by decide))
    (add_r64_imm8_effect_exact 0x100002bb8 0x48 0xc4 0x8 (by decide) (by decide) (by decide))

theorem pinned2bb8 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2bb8 wide).off (op2bb8 wide).raw := by
  change Slice image 0x2bb8 [0x48, 0x83, 0xC4, 0x08]
  exact sectionAt (by decide +kernel)

noncomputable def op2bbc [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2bbc [0x5B]
    (pop_r64_effect_step_data 0x100002bbc 0x5b (by decide) (by decide))
    (pop_r64_effect_exact_data 0x100002bbc 0x5b (by decide))

theorem pinned2bbc [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2bbc wide).off (op2bbc wide).raw := by
  change Slice image 0x2bbc [0x5B]
  exact sectionAt (by decide +kernel)

noncomputable def op2bbd [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2bbd [0x41, 0x5C]
    (pop_r64_rex_effect_step_data 0x100002bbd 0x41 0x5c (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x100002bbd 0x41 0x5c (by decide) (by decide))

theorem pinned2bbd [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2bbd wide).off (op2bbd wide).raw := by
  change Slice image 0x2bbd [0x41, 0x5C]
  exact sectionAt (by decide +kernel)

noncomputable def op2bbf [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2bbf [0x41, 0x5D]
    (pop_r64_rex_effect_step_data 0x100002bbf 0x41 0x5d (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x100002bbf 0x41 0x5d (by decide) (by decide))

theorem pinned2bbf [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2bbf wide).off (op2bbf wide).raw := by
  change Slice image 0x2bbf [0x41, 0x5D]
  exact sectionAt (by decide +kernel)

noncomputable def op2bc1 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2bc1 [0x41, 0x5E]
    (pop_r64_rex_effect_step_data 0x100002bc1 0x41 0x5e (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x100002bc1 0x41 0x5e (by decide) (by decide))

theorem pinned2bc1 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2bc1 wide).off (op2bc1 wide).raw := by
  change Slice image 0x2bc1 [0x41, 0x5E]
  exact sectionAt (by decide +kernel)

noncomputable def op2bc3 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2bc3 [0x41, 0x5F]
    (pop_r64_rex_effect_step_data 0x100002bc3 0x41 0x5f (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x100002bc3 0x41 0x5f (by decide) (by decide))

theorem pinned2bc3 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2bc3 wide).off (op2bc3 wide).raw := by
  change Slice image 0x2bc3 [0x41, 0x5F]
  exact sectionAt (by decide +kernel)

noncomputable def op2bc5 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2bc5 [0x5D]
    (pop_r64_effect_step_data 0x100002bc5 0x5d (by decide) (by decide))
    (pop_r64_effect_exact_data 0x100002bc5 0x5d (by decide))

theorem pinned2bc5 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2bc5 wide).off (op2bc5 wide).raw := by
  change Slice image 0x2bc5 [0x5D]
  exact sectionAt (by decide +kernel)

noncomputable def op2bc6 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2bc6 [0xC3]
    (ret_effect_step_data 0x100002bc6)
    (ret_effect_exact_data 0x100002bc6)

theorem pinned2bc6 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2bc6 wide).off (op2bc6 wide).raw := by
  change Slice image 0x2bc6 [0xC3]
  exact sectionAt (by decide +kernel)

noncomputable def op2bc7 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2bc7 [0x55]
    (push_r64_effect_step_data 0x100002bc7 0x55 (by decide))
    (push_r64_effect_exact_data 0x100002bc7 0x55 (by decide))

theorem pinned2bc7 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2bc7 wide).off (op2bc7 wide).raw := by
  change Slice image 0x2bc7 [0x55]
  exact sectionAt (by decide +kernel)

noncomputable def op2bc8 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2bc8 [0x48, 0x89, 0xE5]
    (mov_r64_r64_effect_step 0x100002bc8 0x48 0xe5 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100002bc8 0x48 0xe5 (by decide) (by decide))

theorem pinned2bc8 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2bc8 wide).off (op2bc8 wide).raw := by
  change Slice image 0x2bc8 [0x48, 0x89, 0xE5]
  exact sectionAt (by decide +kernel)

noncomputable def op2bcb [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2bcb [0x41, 0x57]
    (push_r64_rex_effect_step_data 0x100002bcb 0x41 0x57 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x100002bcb 0x41 0x57 (by decide) (by decide))

theorem pinned2bcb [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2bcb wide).off (op2bcb wide).raw := by
  change Slice image 0x2bcb [0x41, 0x57]
  exact sectionAt (by decide +kernel)

noncomputable def op2bcd [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2bcd [0x41, 0x56]
    (push_r64_rex_effect_step_data 0x100002bcd 0x41 0x56 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x100002bcd 0x41 0x56 (by decide) (by decide))

theorem pinned2bcd [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2bcd wide).off (op2bcd wide).raw := by
  change Slice image 0x2bcd [0x41, 0x56]
  exact sectionAt (by decide +kernel)

noncomputable def op2bcf [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2bcf [0x41, 0x55]
    (push_r64_rex_effect_step_data 0x100002bcf 0x41 0x55 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x100002bcf 0x41 0x55 (by decide) (by decide))

theorem pinned2bcf [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2bcf wide).off (op2bcf wide).raw := by
  change Slice image 0x2bcf [0x41, 0x55]
  exact sectionAt (by decide +kernel)

noncomputable def op2bd1 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2bd1 [0x41, 0x54]
    (push_r64_rex_effect_step_data 0x100002bd1 0x41 0x54 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x100002bd1 0x41 0x54 (by decide) (by decide))

theorem pinned2bd1 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2bd1 wide).off (op2bd1 wide).raw := by
  change Slice image 0x2bd1 [0x41, 0x54]
  exact sectionAt (by decide +kernel)

noncomputable def op2bd3 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2bd3 [0x53]
    (push_r64_effect_step_data 0x100002bd3 0x53 (by decide))
    (push_r64_effect_exact_data 0x100002bd3 0x53 (by decide))

theorem pinned2bd3 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2bd3 wide).off (op2bd3 wide).raw := by
  change Slice image 0x2bd3 [0x53]
  exact sectionAt (by decide +kernel)

noncomputable def op2bd4 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2bd4 [0x48, 0x83, 0xEC, 0x38]
    (sub_r64_imm8_effect_step 0x100002bd4 0x48 0xec 0x38 (by decide) (by decide) (by decide))
    (sub_r64_imm8_effect_exact 0x100002bd4 0x48 0xec 0x38 (by decide) (by decide) (by decide))

theorem pinned2bd4 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2bd4 wide).off (op2bd4 wide).raw := by
  change Slice image 0x2bd4 [0x48, 0x83, 0xEC, 0x38]
  exact sectionAt (by decide +kernel)

noncomputable def op2bd8 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2bd8 [0x89, 0xF3]
    (mov_r32_r32_effect_step 0x100002bd8 0xf3 (by decide))
    (mov_r32_r32_effect_exact 0x100002bd8 0xf3 (by decide))

theorem pinned2bd8 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2bd8 wide).off (op2bd8 wide).raw := by
  change Slice image 0x2bd8 [0x89, 0xF3]
  exact sectionAt (by decide +kernel)

noncomputable def op2bda [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2bda [0x48, 0x89, 0x7D, 0xB8]
    (mov_m64_r64_effect_step_data 0x100002bda 0x48 (by decide) 7 (.base 5 (.d8 0xb8)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x100002bda 0x48 (by decide) 7 (.base 5 (.d8 0xb8)) (by decide) (by decide) (by decide))

theorem pinned2bda [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2bda wide).off (op2bda wide).raw := by
  change Slice image 0x2bda [0x48, 0x89, 0x7D, 0xB8]
  exact sectionAt (by decide +kernel)

noncomputable def op2bde [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2bde [0x8B, 0x0D, 0xB0, 0x3A, 0x16, 0x00]
    (mov_r32_m32_low_effect_step_data 0x100002bde 1 (.rip 0x163ab0) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x100002bde 1 (.rip 0x163ab0) (by decide) (by decide) (by decide))

theorem pinned2bde [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2bde wide).off (op2bde wide).raw := by
  change Slice image 0x2bde [0x8B, 0x0D, 0xB0, 0x3A, 0x16, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2be4 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2be4 [0xC7, 0x05, 0xA6, 0x3A, 0x16, 0x00, 0x04, 0x00, 0x00, 0x00]
    (mov_m32_imm32_effect_step_data 0x100002be4 (.rip 0x163aa6) (by decide) (by decide) (by decide) 0x4)
    (mov_m32_imm32_effect_exact_data 0x100002be4 (.rip 0x163aa6) (by decide) (by decide) (by decide) 0x4)

theorem pinned2be4 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2be4 wide).off (op2be4 wide).raw := by
  change Slice image 0x2be4 [0xC7, 0x05, 0xA6, 0x3A, 0x16, 0x00, 0x04, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2bee (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2bee [0x8D, 0xB3, 0xFF, 0xFF, 0xBF, 0xFF]
    (lea_r32_effect_step 0x100002bee 6 (.base 3 (.d32 0xffbfffff)) (by decide) (by decide) (by decide))
    (lea_r32_effect_exact 0x100002bee 6 (.base 3 (.d32 0xffbfffff)) (by decide) (by decide) (by decide))

theorem pinned2bee (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2bee wide).off (op2bee wide).raw := by
  change Slice image 0x2bee [0x8D, 0xB3, 0xFF, 0xFF, 0xBF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op2bf4 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2bf4 [0x31, 0xD2]
    (xor_r32_r32_effect_step 0x100002bf4 0xd2 (by decide))
    (xor_r32_r32_effect_exact 0x100002bf4 0xd2 (by decide))

theorem pinned2bf4 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2bf4 wide).off (op2bf4 wide).raw := by
  change Slice image 0x2bf4 [0x31, 0xD2]
  exact sectionAt (by decide +kernel)

noncomputable def op2bf6 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2bf6 [0xB8, 0x00, 0x00, 0x00, 0x00]
    (mov_r32_imm32_effect_step 0x100002bf6 0xb8 (by decide) 0x0)
    (mov_r32_imm32_effect_exact 0x100002bf6 0xb8 (by decide) 0x0)

theorem pinned2bf6 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2bf6 wide).off (op2bf6 wide).raw := by
  change Slice image 0x2bf6 [0xB8, 0x00, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2bfb (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2bfb [0x81, 0xFE, 0x00, 0x00, 0xC0, 0xFF]
    (cmp_r32_imm32_effect_step 0x100002bfb 0xfe 0xffc00000 (by decide) (by decide))
    (cmp_r32_imm32_effect_exact 0x100002bfb 0xfe 0xffc00000 (by decide) (by decide))

theorem pinned2bfb (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2bfb wide).off (op2bfb wide).raw := by
  change Slice image 0x2bfb [0x81, 0xFE, 0x00, 0x00, 0xC0, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op2c01 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2c01 [0x0F, 0x82, 0x1C, 0x03, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100002c01)
      (jcc_rel32_effect_step 0x100002c01 2 0x31c) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100002c01)
      (jcc_rel32_effect_exact 0x100002c01 2 0x31c) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned2c01 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2c01 wide).off (op2c01 wide).raw := by
  change Slice image 0x2c01 [0x0F, 0x82, 0x1C, 0x03, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2c07 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2c07 [0x83, 0xF9, 0x01]
    (cmp_r32_imm8_effect_step 0x100002c07 0xf9 0x1 (by decide) (by decide))
    (cmp_r32_imm8_effect_exact 0x100002c07 0xf9 0x1 (by decide) (by decide))

theorem pinned2c07 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2c07 wide).off (op2c07 wide).raw := by
  change Slice image 0x2c07 [0x83, 0xF9, 0x01]
  exact sectionAt (by decide +kernel)

noncomputable def op2c0a [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2c0a [0x0F, 0x85, 0x13, 0x03, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100002c0a)
      (jcc_rel32_effect_step 0x100002c0a 5 0x313) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100002c0a)
      (jcc_rel32_effect_exact 0x100002c0a 5 0x313) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned2c0a [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2c0a wide).off (op2c0a wide).raw := by
  change Slice image 0x2c0a [0x0F, 0x85, 0x13, 0x03, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2c10 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2c10 [0x48, 0x8D, 0x15, 0x05, 0x45, 0x02, 0x00]
    (lea_r64_effect_step 0x100002c10 0x48 (by decide) 2 (.rip 0x24505) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100002c10 0x48 (by decide) 2 (.rip 0x24505) (by decide) (by decide) (by decide))

theorem pinned2c10 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2c10 wide).off (op2c10 wide).raw := by
  change Slice image 0x2c10 [0x48, 0x8D, 0x15, 0x05, 0x45, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2c17 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2c17 [0x4C, 0x8D, 0x25, 0x92, 0x3A, 0x36, 0x00]
    (lea_r64_effect_step 0x100002c17 0x4c (by decide) 4 (.rip 0x363a92) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100002c17 0x4c (by decide) 4 (.rip 0x363a92) (by decide) (by decide) (by decide))

theorem pinned2c17 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2c17 wide).off (op2c17 wide).raw := by
  change Slice image 0x2c17 [0x4C, 0x8D, 0x25, 0x92, 0x3A, 0x36, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2c1e [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2c1e [0x48, 0x8B, 0x7D, 0xB8]
    (mov_r64_m64_effect_step_data 0x100002c1e 0x48 (by decide) 7 (.base 5 (.d8 0xb8)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x100002c1e 0x48 (by decide) 7 (.base 5 (.d8 0xb8)) (by decide) (by decide) (by decide))

theorem pinned2c1e [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2c1e wide).off (op2c1e wide).raw := by
  change Slice image 0x2c1e [0x48, 0x8B, 0x7D, 0xB8]
  exact sectionAt (by decide +kernel)

noncomputable def op2c22 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2c22 [0x89, 0xDE]
    (mov_r32_r32_effect_step 0x100002c22 0xde (by decide))
    (mov_r32_r32_effect_exact 0x100002c22 0xde (by decide))

theorem pinned2c22 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2c22 wide).off (op2c22 wide).raw := by
  change Slice image 0x2c22 [0x89, 0xDE]
  exact sectionAt (by decide +kernel)

noncomputable def op2c24 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2c24 [0x4C, 0x89, 0xE1]
    (mov_r64_r64_effect_step 0x100002c24 0x4c 0xe1 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100002c24 0x4c 0xe1 (by decide) (by decide))

theorem pinned2c24 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2c24 wide).off (op2c24 wide).raw := by
  change Slice image 0x2c24 [0x4C, 0x89, 0xE1]
  exact sectionAt (by decide +kernel)

noncomputable def op2c27 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2c27 [0xE8, 0x14, 0x04, 0x00, 0x00]
    (call_rel32_effect_step_data 0x100002c27 0x414 (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x100002c27 0x414 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned2c27 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2c27 wide).off (op2c27 wide).raw := by
  change Slice image 0x2c27 [0xE8, 0x14, 0x04, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2c2c (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2c2c [0x89, 0xC6]
    (mov_r32_r32_effect_step 0x100002c2c 0xc6 (by decide))
    (mov_r32_r32_effect_exact 0x100002c2c 0xc6 (by decide))

theorem pinned2c2c (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2c2c wide).off (op2c2c wide).raw := by
  change Slice image 0x2c2c [0x89, 0xC6]
  exact sectionAt (by decide +kernel)

noncomputable def op2c2e (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2c2e [0x8D, 0x8E, 0xFF, 0xFF, 0xEF, 0xFF]
    (lea_r32_effect_step 0x100002c2e 1 (.base 6 (.d32 0xffefffff)) (by decide) (by decide) (by decide))
    (lea_r32_effect_exact 0x100002c2e 1 (.base 6 (.d32 0xffefffff)) (by decide) (by decide) (by decide))

theorem pinned2c2e (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2c2e wide).off (op2c2e wide).raw := by
  change Slice image 0x2c2e [0x8D, 0x8E, 0xFF, 0xFF, 0xEF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op2c34 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2c34 [0x31, 0xC0]
    (xor_r32_r32_effect_step 0x100002c34 0xc0 (by decide))
    (xor_r32_r32_effect_exact 0x100002c34 0xc0 (by decide))

theorem pinned2c34 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2c34 wide).off (op2c34 wide).raw := by
  change Slice image 0x2c34 [0x31, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op2c36 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2c36 [0x81, 0xF9, 0x00, 0x00, 0xF0, 0xFF]
    (cmp_r32_imm32_effect_step 0x100002c36 0xf9 0xfff00000 (by decide) (by decide))
    (cmp_r32_imm32_effect_exact 0x100002c36 0xf9 0xfff00000 (by decide) (by decide))

theorem pinned2c36 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2c36 wide).off (op2c36 wide).raw := by
  change Slice image 0x2c36 [0x81, 0xF9, 0x00, 0x00, 0xF0, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op2c3c [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2c3c [0x0F, 0x82, 0xDF, 0x02, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100002c3c)
      (jcc_rel32_effect_step 0x100002c3c 2 0x2df) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100002c3c)
      (jcc_rel32_effect_exact 0x100002c3c 2 0x2df) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned2c3c [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2c3c wide).off (op2c3c wide).raw := by
  change Slice image 0x2c3c [0x0F, 0x82, 0xDF, 0x02, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2c42 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2c42 [0x8A, 0x0D, 0x68, 0x3A, 0x36, 0x00]
    (mov_r8_m8_effect_step_data 0x100002c42 1 (by decide) (.rip 0x363a68) (by decide) (by decide) (by decide))
    (mov_r8_m8_effect_exact_data 0x100002c42 1 (by decide) (.rip 0x363a68) (by decide) (by decide) (by decide))

theorem pinned2c42 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2c42 wide).off (op2c42 wide).raw := by
  change Slice image 0x2c42 [0x8A, 0x0D, 0x68, 0x3A, 0x36, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2c48 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2c48 [0x84, 0xC9]
    (test_r8_r8_effect_step 0x100002c48 0xc9 (by decide) (by decide) (by decide))
    (test_r8_r8_effect_exact 0x100002c48 0xc9 (by decide) (by decide) (by decide))

theorem pinned2c48 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2c48 wide).off (op2c48 wide).raw := by
  change Slice image 0x2c48 [0x84, 0xC9]
  exact sectionAt (by decide +kernel)

noncomputable def op2c4a [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2c4a [0x0F, 0x84, 0xD1, 0x02, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100002c4a)
      (jcc_rel32_effect_step 0x100002c4a 4 0x2d1) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100002c4a)
      (jcc_rel32_effect_exact 0x100002c4a 4 0x2d1) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned2c4a [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2c4a wide).off (op2c4a wide).raw := by
  change Slice image 0x2c4a [0x0F, 0x84, 0xD1, 0x02, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2c50 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2c50 [0x80, 0xF9, 0x08]
    (cmp_r8_imm8_effect_step 0x100002c50 0xf9 0x8 (by decide) (by decide) (by decide))
    (cmp_r8_imm8_effect_exact 0x100002c50 0xf9 0x8 (by decide) (by decide) (by decide))

theorem pinned2c50 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2c50 wide).off (op2c50 wide).raw := by
  change Slice image 0x2c50 [0x80, 0xF9, 0x08]
  exact sectionAt (by decide +kernel)

noncomputable def op2c53 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2c53 [0x0F, 0x87, 0xC8, 0x02, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100002c53)
      (jcc_rel32_effect_step 0x100002c53 7 0x2c8) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100002c53)
      (jcc_rel32_effect_exact 0x100002c53 7 0x2c8) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned2c53 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2c53 wide).off (op2c53 wide).raw := by
  change Slice image 0x2c53 [0x0F, 0x87, 0xC8, 0x02, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2c59 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2c59 [0xBA, 0x00, 0x00, 0x00, 0x00]
    (mov_r32_imm32_effect_step 0x100002c59 0xba (by decide) 0x0)
    (mov_r32_imm32_effect_exact 0x100002c59 0xba (by decide) 0x0)

theorem pinned2c59 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2c59 wide).off (op2c59 wide).raw := by
  change Slice image 0x2c59 [0xBA, 0x00, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2c5e [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2c5e [0x48, 0x89, 0x75, 0xC8]
    (mov_m64_r64_effect_step_data 0x100002c5e 0x48 (by decide) 6 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x100002c5e 0x48 (by decide) 6 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))

theorem pinned2c5e [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2c5e wide).off (op2c5e wide).raw := by
  change Slice image 0x2c5e [0x48, 0x89, 0x75, 0xC8]
  exact sectionAt (by decide +kernel)

noncomputable def op2c62 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2c62 [0x83, 0xFE, 0x01]
    (cmp_r32_imm8_effect_step 0x100002c62 0xfe 0x1 (by decide) (by decide))
    (cmp_r32_imm8_effect_exact 0x100002c62 0xfe 0x1 (by decide) (by decide))

theorem pinned2c62 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2c62 wide).off (op2c62 wide).raw := by
  change Slice image 0x2c62 [0x83, 0xFE, 0x01]
  exact sectionAt (by decide +kernel)

noncomputable def op2c65 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2c65 [0x0F, 0x84, 0xB8, 0x02, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100002c65)
      (jcc_rel32_effect_step 0x100002c65 4 0x2b8) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100002c65)
      (jcc_rel32_effect_exact 0x100002c65 4 0x2b8) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned2c65 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2c65 wide).off (op2c65 wide).raw := by
  change Slice image 0x2c65 [0x0F, 0x84, 0xB8, 0x02, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2c6b [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2c6b [0x48, 0x89, 0x5D, 0xB0]
    (mov_m64_r64_effect_step_data 0x100002c6b 0x48 (by decide) 3 (.base 5 (.d8 0xb0)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x100002c6b 0x48 (by decide) 3 (.base 5 (.d8 0xb0)) (by decide) (by decide) (by decide))

theorem pinned2c6b [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2c6b wide).off (op2c6b wide).raw := by
  change Slice image 0x2c6b [0x48, 0x89, 0x5D, 0xB0]
  exact sectionAt (by decide +kernel)

noncomputable def op2c6f (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2c6f [0x41, 0xBD, 0x01, 0x00, 0x00, 0x00]
    (mov_r32_imm32_rex_effect_step 0x100002c6f 0x41 0xbd (by decide) (by decide) 0x1)
    (mov_r32_imm32_rex_effect_exact 0x100002c6f 0x41 0xbd (by decide) (by decide) 0x1)

theorem pinned2c6f (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2c6f wide).off (op2c6f wide).raw := by
  change Slice image 0x2c6f [0x41, 0xBD, 0x01, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2c75 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2c75 [0x48, 0x8D, 0x15, 0x34, 0x3A, 0x46, 0x00]
    (lea_r64_effect_step 0x100002c75 0x48 (by decide) 2 (.rip 0x463a34) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100002c75 0x48 (by decide) 2 (.rip 0x463a34) (by decide) (by decide) (by decide))

theorem pinned2c75 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2c75 wide).off (op2c75 wide).raw := by
  change Slice image 0x2c75 [0x48, 0x8D, 0x15, 0x34, 0x3A, 0x46, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2c7c (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2c7c [0x31, 0xF6]
    (xor_r32_r32_effect_step 0x100002c7c 0xf6 (by decide))
    (xor_r32_r32_effect_exact 0x100002c7c 0xf6 (by decide))

theorem pinned2c7c (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2c7c wide).off (op2c7c wide).raw := by
  change Slice image 0x2c7c [0x31, 0xF6]
  exact sectionAt (by decide +kernel)

noncomputable def op2c7e [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2c7e [0xC7, 0x45, 0xD4, 0x00, 0x00, 0x00, 0x00]
    (mov_m32_imm32_effect_step_data 0x100002c7e (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide) 0x0)
    (mov_m32_imm32_effect_exact_data 0x100002c7e (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide) 0x0)

theorem pinned2c7e [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2c7e wide).off (op2c7e wide).raw := by
  change Slice image 0x2c7e [0xC7, 0x45, 0xD4, 0x00, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2c85 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2c85 [0x4C, 0x8B, 0x7D, 0xC8]
    (mov_r64_m64_effect_step_data 0x100002c85 0x4c (by decide) 7 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x100002c85 0x4c (by decide) 7 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))

theorem pinned2c85 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2c85 wide).off (op2c85 wide).raw := by
  change Slice image 0x2c85 [0x4C, 0x8B, 0x7D, 0xC8]
  exact sectionAt (by decide +kernel)

noncomputable def op2c89 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2c89 [0x48, 0x89, 0xF1]
    (mov_r64_r64_effect_step 0x100002c89 0x48 0xf1 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100002c89 0x48 0xf1 (by decide) (by decide))

theorem pinned2c89 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2c89 wide).off (op2c89 wide).raw := by
  change Slice image 0x2c89 [0x48, 0x89, 0xF1]
  exact sectionAt (by decide +kernel)

noncomputable def op2c8c (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2c8c [0x48, 0xC1, 0xE1, 0x04]
    (shl_r64_imm8_effect_step 0x100002c8c 0x48 0xe1 0x4 (by decide) (by decide) (by decide))
    (shl_r64_imm8_effect_exact 0x100002c8c 0x48 0xe1 0x4 (by decide) (by decide) (by decide))

theorem pinned2c8c (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2c8c wide).off (op2c8c wide).raw := by
  change Slice image 0x2c8c [0x48, 0xC1, 0xE1, 0x04]
  exact sectionAt (by decide +kernel)

noncomputable def op2c90 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2c90 [0x44, 0x89, 0xE8]
    (mov_r32_r32_rex_effect_step 0x100002c90 0x44 0xe8 (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x100002c90 0x44 0xe8 (by decide) (by decide))

theorem pinned2c90 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2c90 wide).off (op2c90 wide).raw := by
  change Slice image 0x2c90 [0x44, 0x89, 0xE8]
  exact sectionAt (by decide +kernel)

noncomputable def op2c93 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2c93 [0x42, 0x0F, 0xB6, 0x04, 0x20]
    (movzx_r32_m8_rex_effect_step_data 0x100002c93 0x42 (by decide) 0 (.sib 0 (some 12) 0 .none) (by decide) (by decide) (by decide))
    (movzx_r32_m8_rex_effect_exact_data 0x100002c93 0x42 (by decide) 0 (.sib 0 (some 12) 0 .none) (by decide) (by decide) (by decide))

theorem pinned2c93 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2c93 wide).off (op2c93 wide).raw := by
  change Slice image 0x2c93 [0x42, 0x0F, 0xB6, 0x04, 0x20]
  exact sectionAt (by decide +kernel)

noncomputable def op2c98 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2c98 [0x89, 0x04, 0x11]
    (mov_m32_r32_low_effect_step_data 0x100002c98 0 (.sib 1 (some 2) 0 .none) (by decide) (by decide) (by decide))
    (mov_m32_r32_low_effect_exact_data 0x100002c98 0 (.sib 1 (some 2) 0 .none) (by decide) (by decide) (by decide))

theorem pinned2c98 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2c98 wide).off (op2c98 wide).raw := by
  change Slice image 0x2c98 [0x89, 0x04, 0x11]
  exact sectionAt (by decide +kernel)

noncomputable def op2c9b (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2c9b [0x83, 0xF8, 0x07]
    (cmp_r32_imm8_effect_step 0x100002c9b 0xf8 0x7 (by decide) (by decide))
    (cmp_r32_imm8_effect_exact 0x100002c9b 0xf8 0x7 (by decide) (by decide))

theorem pinned2c9b (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2c9b wide).off (op2c9b wide).raw := by
  change Slice image 0x2c9b [0x83, 0xF8, 0x07]
  exact sectionAt (by decide +kernel)

noncomputable def op2c9e [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2c9e [0x0F, 0x87, 0x7B, 0x02, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100002c9e)
      (jcc_rel32_effect_step 0x100002c9e 7 0x27b) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100002c9e)
      (jcc_rel32_effect_exact 0x100002c9e 7 0x27b) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned2c9e [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2c9e wide).off (op2c9e wide).raw := by
  change Slice image 0x2c9e [0x0F, 0x87, 0x7B, 0x02, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2ca4 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2ca4 [0x48, 0x89, 0x75, 0xA0]
    (mov_m64_r64_effect_step_data 0x100002ca4 0x48 (by decide) 6 (.base 5 (.d8 0xa0)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x100002ca4 0x48 (by decide) 6 (.base 5 (.d8 0xa0)) (by decide) (by decide) (by decide))

theorem pinned2ca4 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2ca4 wide).off (op2ca4 wide).raw := by
  change Slice image 0x2ca4 [0x48, 0x89, 0x75, 0xA0]
  exact sectionAt (by decide +kernel)

noncomputable def op2ca8 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2ca8 [0x41, 0x8D, 0x5D, 0x01]
    (lea_r32_rex_effect_step 0x100002ca8 0x41 (by decide) 3 (.base 13 (.d8 0x1)) (by decide) (by decide) (by decide))
    (lea_r32_rex_effect_exact 0x100002ca8 0x41 (by decide) 3 (.base 13 (.d8 0x1)) (by decide) (by decide) (by decide))

theorem pinned2ca8 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2ca8 wide).off (op2ca8 wide).raw := by
  change Slice image 0x2ca8 [0x41, 0x8D, 0x5D, 0x01]
  exact sectionAt (by decide +kernel)

noncomputable def op2cac (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2cac [0x3C, 0x07]
    (cmp_al_imm8_effect_step 0x100002cac 0x7)
    (cmp_al_imm8_effect_exact 0x100002cac 0x7)

theorem pinned2cac (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2cac wide).off (op2cac wide).raw := by
  change Slice image 0x2cac [0x3C, 0x07]
  exact sectionAt (by decide +kernel)

noncomputable def op2cae [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2cae [0x0F, 0x84, 0x4A, 0x01, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100002cae)
      (jcc_rel32_effect_step 0x100002cae 4 0x14a) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100002cae)
      (jcc_rel32_effect_exact 0x100002cae 4 0x14a) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned2cae [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2cae wide).off (op2cae wide).raw := by
  change Slice image 0x2cae [0x0F, 0x84, 0x4A, 0x01, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2cb4 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2cb4 [0x44, 0x39, 0xFB]
    (cmp_r32_r32_rex_effect_step 0x100002cb4 0x44 0xfb (by decide) (by decide))
    (cmp_r32_r32_rex_effect_exact 0x100002cb4 0x44 0xfb (by decide) (by decide))

theorem pinned2cb4 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2cb4 wide).off (op2cb4 wide).raw := by
  change Slice image 0x2cb4 [0x44, 0x39, 0xFB]
  exact sectionAt (by decide +kernel)

noncomputable def op2cb7 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2cb7 [0x0F, 0x84, 0x62, 0x02, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100002cb7)
      (jcc_rel32_effect_step 0x100002cb7 4 0x262) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100002cb7)
      (jcc_rel32_effect_exact 0x100002cb7 4 0x262) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned2cb7 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2cb7 wide).off (op2cb7 wide).raw := by
  change Slice image 0x2cb7 [0x0F, 0x84, 0x62, 0x02, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2cbd (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2cbd [0x41, 0x83, 0xC5, 0x02]
    (add_r32_imm8_rex_effect_step 0x100002cbd 0x41 0xc5 0x2 (by decide) (by decide) (by decide))
    (add_r32_imm8_rex_effect_exact 0x100002cbd 0x41 0xc5 0x2 (by decide) (by decide) (by decide))

theorem pinned2cbd (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2cbd wide).off (op2cbd wide).raw := by
  change Slice image 0x2cbd [0x41, 0x83, 0xC5, 0x02]
  exact sectionAt (by decide +kernel)

noncomputable def op2cc1 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2cc1 [0x89, 0xD8]
    (mov_r32_r32_effect_step 0x100002cc1 0xd8 (by decide))
    (mov_r32_r32_effect_exact 0x100002cc1 0xd8 (by decide))

theorem pinned2cc1 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2cc1 wide).off (op2cc1 wide).raw := by
  change Slice image 0x2cc1 [0x89, 0xD8]
  exact sectionAt (by decide +kernel)

noncomputable def op2cc3 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2cc3 [0x46, 0x8A, 0x04, 0x20]
    (mov_r8_m8_rex_effect_step_data 0x100002cc3 0x46 (by decide) 0 (.sib 0 (some 12) 0 .none) (by decide) (by decide) (by decide))
    (mov_r8_m8_rex_effect_exact_data 0x100002cc3 0x46 (by decide) 0 (.sib 0 (some 12) 0 .none) (by decide) (by decide) (by decide))

theorem pinned2cc3 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2cc3 wide).off (op2cc3 wide).raw := by
  change Slice image 0x2cc3 [0x46, 0x8A, 0x04, 0x20]
  exact sectionAt (by decide +kernel)

noncomputable def op2cc7 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2cc7 [0x4C, 0x89, 0xF8]
    (mov_r64_r64_effect_step 0x100002cc7 0x4c 0xf8 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100002cc7 0x4c 0xf8 (by decide) (by decide))

theorem pinned2cc7 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2cc7 wide).off (op2cc7 wide).raw := by
  change Slice image 0x2cc7 [0x4C, 0x89, 0xF8]
  exact sectionAt (by decide +kernel)

noncomputable def op2cca (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2cca [0x41, 0x0F, 0xB6, 0xD8]
    (movzx_r32_r8_rex_effect_step 0x100002cca 0x41 (by decide) 0xd8 (by decide))
    (movzx_r32_r8_rex_effect_exact 0x100002cca 0x41 (by decide) 0xd8 (by decide))

theorem pinned2cca (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2cca wide).off (op2cca wide).raw := by
  change Slice image 0x2cca [0x41, 0x0F, 0xB6, 0xD8]
  exact sectionAt (by decide +kernel)

noncomputable def op2cce (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2cce [0x44, 0x29, 0xE8]
    (sub_r32_r32_rex_effect_step 0x100002cce 0x44 0xe8 (by decide) (by decide))
    (sub_r32_r32_rex_effect_exact 0x100002cce 0x44 0xe8 (by decide) (by decide))

theorem pinned2cce (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2cce wide).off (op2cce wide).raw := by
  change Slice image 0x2cce [0x44, 0x29, 0xE8]
  exact sectionAt (by decide +kernel)

noncomputable def op2cd1 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2cd1 [0x39, 0xD8]
    (cmp_r32_r32_effect_step 0x100002cd1 0xd8 (by decide))
    (cmp_r32_r32_effect_exact 0x100002cd1 0xd8 (by decide))

theorem pinned2cd1 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2cd1 wide).off (op2cd1 wide).raw := by
  change Slice image 0x2cd1 [0x39, 0xD8]
  exact sectionAt (by decide +kernel)

noncomputable def op2cd3 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2cd3 [0x0F, 0x82, 0x46, 0x02, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100002cd3)
      (jcc_rel32_effect_step 0x100002cd3 2 0x246) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100002cd3)
      (jcc_rel32_effect_exact 0x100002cd3 2 0x246) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned2cd3 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2cd3 wide).off (op2cd3 wide).raw := by
  change Slice image 0x2cd3 [0x0F, 0x82, 0x46, 0x02, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2cd9 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2cd9 [0x48, 0x89, 0x4D, 0xA8]
    (mov_m64_r64_effect_step_data 0x100002cd9 0x48 (by decide) 1 (.base 5 (.d8 0xa8)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x100002cd9 0x48 (by decide) 1 (.base 5 (.d8 0xa8)) (by decide) (by decide) (by decide))

theorem pinned2cd9 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2cd9 wide).off (op2cd9 wide).raw := by
  change Slice image 0x2cd9 [0x48, 0x89, 0x4D, 0xA8]
  exact sectionAt (by decide +kernel)

noncomputable def op2cdd (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2cdd [0x8D, 0x4B, 0xBF]
    (lea_r32_effect_step 0x100002cdd 1 (.base 3 (.d8 0xbf)) (by decide) (by decide) (by decide))
    (lea_r32_effect_exact 0x100002cdd 1 (.base 3 (.d8 0xbf)) (by decide) (by decide) (by decide))

theorem pinned2cdd (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2cdd wide).off (op2cdd wide).raw := by
  change Slice image 0x2cdd [0x8D, 0x4B, 0xBF]
  exact sectionAt (by decide +kernel)

noncomputable def op2ce0 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2ce0 [0x31, 0xC0]
    (xor_r32_r32_effect_step 0x100002ce0 0xc0 (by decide))
    (xor_r32_r32_effect_exact 0x100002ce0 0xc0 (by decide))

theorem pinned2ce0 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2ce0 wide).off (op2ce0 wide).raw := by
  change Slice image 0x2ce0 [0x31, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op2ce2 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2ce2 [0x83, 0xF9, 0xC0]
    (cmp_r32_imm8_effect_step 0x100002ce2 0xf9 0xc0 (by decide) (by decide))
    (cmp_r32_imm8_effect_exact 0x100002ce2 0xf9 0xc0 (by decide) (by decide))

theorem pinned2ce2 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2ce2 wide).off (op2ce2 wide).raw := by
  change Slice image 0x2ce2 [0x83, 0xF9, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op2ce5 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2ce5 [0x0F, 0x82, 0x36, 0x02, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100002ce5)
      (jcc_rel32_effect_step 0x100002ce5 2 0x236) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100002ce5)
      (jcc_rel32_effect_exact 0x100002ce5 2 0x236) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned2ce5 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2ce5 wide).off (op2ce5 wide).raw := by
  change Slice image 0x2ce5 [0x0F, 0x82, 0x36, 0x02, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2ceb [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2ceb [0x8B, 0x0D, 0x4F, 0x4A, 0x8A, 0x00]
    (mov_r32_m32_low_effect_step_data 0x100002ceb 1 (.rip 0x8a4a4f) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x100002ceb 1 (.rip 0x8a4a4f) (by decide) (by decide) (by decide))

theorem pinned2ceb [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2ceb wide).off (op2ceb wide).raw := by
  change Slice image 0x2ceb [0x8B, 0x0D, 0x4F, 0x4A, 0x8A, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2cf1 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2cf1 [0xBA, 0x00, 0x00, 0x00, 0x00]
    (mov_r32_imm32_effect_step 0x100002cf1 0xba (by decide) 0x0)
    (mov_r32_imm32_effect_exact 0x100002cf1 0xba (by decide) 0x0)

theorem pinned2cf1 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2cf1 wide).off (op2cf1 wide).raw := by
  change Slice image 0x2cf1 [0xBA, 0x00, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2cf6 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2cf6 [0x81, 0xF9, 0x00, 0x10, 0x00, 0x00]
    (cmp_r32_imm32_effect_step 0x100002cf6 0xf9 0x1000 (by decide) (by decide))
    (cmp_r32_imm32_effect_exact 0x100002cf6 0xf9 0x1000 (by decide) (by decide))

theorem pinned2cf6 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2cf6 wide).off (op2cf6 wide).raw := by
  change Slice image 0x2cf6 [0x81, 0xF9, 0x00, 0x10, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2cfc [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2cfc [0x0F, 0x84, 0x21, 0x02, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100002cfc)
      (jcc_rel32_effect_step 0x100002cfc 4 0x221) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100002cfc)
      (jcc_rel32_effect_exact 0x100002cfc 4 0x221) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned2cfc [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2cfc wide).off (op2cfc wide).raw := by
  change Slice image 0x2cfc [0x0F, 0x84, 0x21, 0x02, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2d02 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2d02 [0x45, 0x89, 0xEE]
    (mov_r32_r32_rex_effect_step 0x100002d02 0x45 0xee (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x100002d02 0x45 0xee (by decide) (by decide))

theorem pinned2d02 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2d02 wide).off (op2d02 wide).raw := by
  change Slice image 0x2d02 [0x45, 0x89, 0xEE]
  exact sectionAt (by decide +kernel)

noncomputable def op2d05 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2d05 [0x4D, 0x01, 0xE6]
    (add_r64_r64_effect_step 0x100002d05 0x4d 0xe6 (by decide) (by decide))
    (add_r64_r64_effect_exact 0x100002d05 0x4d 0xe6 (by decide) (by decide))

theorem pinned2d05 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2d05 wide).off (op2d05 wide).raw := by
  change Slice image 0x2d05 [0x4D, 0x01, 0xE6]
  exact sectionAt (by decide +kernel)

noncomputable def op2d08 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2d08 [0x85, 0xC9]
    (test_r32_r32_effect_step 0x100002d08 0xc9 (by decide))
    (test_r32_r32_effect_exact 0x100002d08 0xc9 (by decide))

theorem pinned2d08 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2d08 wide).off (op2d08 wide).raw := by
  change Slice image 0x2d08 [0x85, 0xC9]
  exact sectionAt (by decide +kernel)

noncomputable def op2d0a [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2d0a [0x74, 0x57]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100002d0a)
      (jcc_rel8_effect_step 0x100002d0a 4 0x57) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100002d0a)
      (jcc_rel8_effect_exact 0x100002d0a 4 0x57) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned2d0a [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2d0a wide).off (op2d0a wide).raw := by
  change Slice image 0x2d0a [0x74, 0x57]
  exact sectionAt (by decide +kernel)

noncomputable def op2d0c [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2d0c [0x48, 0x89, 0x5D, 0xC0]
    (mov_m64_r64_effect_step_data 0x100002d0c 0x48 (by decide) 3 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x100002d0c 0x48 (by decide) 3 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide))

theorem pinned2d0c [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2d0c wide).off (op2d0c wide).raw := by
  change Slice image 0x2d0c [0x48, 0x89, 0x5D, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op2d10 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2d10 [0x4C, 0x8D, 0x25, 0x2A, 0x3A, 0x86, 0x00]
    (lea_r64_effect_step 0x100002d10 0x4c (by decide) 4 (.rip 0x863a2a) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100002d10 0x4c (by decide) 4 (.rip 0x863a2a) (by decide) (by decide) (by decide))

theorem pinned2d10 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2d10 wide).off (op2d10 wide).raw := by
  change Slice image 0x2d10 [0x4C, 0x8D, 0x25, 0x2A, 0x3A, 0x86, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2d17 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2d17 [0x31, 0xDB]
    (xor_r32_r32_effect_step 0x100002d17 0xdb (by decide))
    (xor_r32_r32_effect_exact 0x100002d17 0xdb (by decide))

theorem pinned2d17 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2d17 wide).off (op2d17 wide).raw := by
  change Slice image 0x2d17 [0x31, 0xDB]
  exact sectionAt (by decide +kernel)

noncomputable def op2d19 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2d19 [0x45, 0x38, 0x44, 0x24, 0xFF]
    (cmp_m8_r8_rex_effect_step_data 0x100002d19 0x45 (by decide) 0 (.sib 12 none 0 (.d8 0xff)) (by decide) (by decide) (by decide))
    (cmp_m8_r8_rex_effect_exact_data 0x100002d19 0x45 (by decide) 0 (.sib 12 none 0 (.d8 0xff)) (by decide) (by decide) (by decide))

theorem pinned2d19 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2d19 wide).off (op2d19 wide).raw := by
  change Slice image 0x2d19 [0x45, 0x38, 0x44, 0x24, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op2d1e [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2d1e [0x75, 0x23]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100002d1e)
      (jcc_rel8_effect_step 0x100002d1e 5 0x23) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100002d1e)
      (jcc_rel8_effect_exact 0x100002d1e 5 0x23) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned2d1e [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2d1e wide).off (op2d1e wide).raw := by
  change Slice image 0x2d1e [0x75, 0x23]
  exact sectionAt (by decide +kernel)

noncomputable def op2d20 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2d20 [0x45, 0x89, 0xC7]
    (mov_r32_r32_rex_effect_step 0x100002d20 0x45 0xc7 (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x100002d20 0x45 0xc7 (by decide) (by decide))

theorem pinned2d20 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2d20 wide).off (op2d20 wide).raw := by
  change Slice image 0x2d20 [0x45, 0x89, 0xC7]
  exact sectionAt (by decide +kernel)

noncomputable def op2d23 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2d23 [0x4C, 0x89, 0xF7]
    (mov_r64_r64_effect_step 0x100002d23 0x4c 0xf7 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100002d23 0x4c 0xf7 (by decide) (by decide))

theorem pinned2d23 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2d23 wide).off (op2d23 wide).raw := by
  change Slice image 0x2d23 [0x4C, 0x89, 0xF7]
  exact sectionAt (by decide +kernel)

noncomputable def op2d26 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2d26 [0x4C, 0x89, 0xE6]
    (mov_r64_r64_effect_step 0x100002d26 0x4c 0xe6 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100002d26 0x4c 0xe6 (by decide) (by decide))

theorem pinned2d26 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2d26 wide).off (op2d26 wide).raw := by
  change Slice image 0x2d26 [0x4C, 0x89, 0xE6]
  exact sectionAt (by decide +kernel)

noncomputable def op2d29 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2d29 [0x48, 0x8B, 0x55, 0xC0]
    (mov_r64_m64_effect_step_data 0x100002d29 0x48 (by decide) 2 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x100002d29 0x48 (by decide) 2 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide))

theorem pinned2d29 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2d29 wide).off (op2d29 wide).raw := by
  change Slice image 0x2d29 [0x48, 0x8B, 0x55, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op2d2d [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2d2d [0xE8, 0x6C, 0xD3, 0xFF, 0xFF]
    (call_rel32_effect_step_data 0x100002d2d 0xffffd36c (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x100002d2d 0xffffd36c (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned2d2d [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2d2d wide).off (op2d2d wide).raw := by
  change Slice image 0x2d2d [0xE8, 0x6C, 0xD3, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op2d32 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2d32 [0x85, 0xC0]
    (test_r32_r32_effect_step 0x100002d32 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x100002d32 0xc0 (by decide))

theorem pinned2d32 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2d32 wide).off (op2d32 wide).raw := by
  change Slice image 0x2d32 [0x85, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op2d34 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2d34 [0x0F, 0x84, 0xE5, 0x01, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100002d34)
      (jcc_rel32_effect_step 0x100002d34 4 0x1e5) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100002d34)
      (jcc_rel32_effect_exact 0x100002d34 4 0x1e5) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned2d34 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2d34 wide).off (op2d34 wide).raw := by
  change Slice image 0x2d34 [0x0F, 0x84, 0xE5, 0x01, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2d3a [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2d3a [0x8B, 0x0D, 0x00, 0x4A, 0x8A, 0x00]
    (mov_r32_m32_low_effect_step_data 0x100002d3a 1 (.rip 0x8a4a00) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x100002d3a 1 (.rip 0x8a4a00) (by decide) (by decide) (by decide))

theorem pinned2d3a [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2d3a wide).off (op2d3a wide).raw := by
  change Slice image 0x2d3a [0x8B, 0x0D, 0x00, 0x4A, 0x8A, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2d40 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2d40 [0x45, 0x89, 0xF8]
    (mov_r32_r32_rex_effect_step 0x100002d40 0x45 0xf8 (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x100002d40 0x45 0xf8 (by decide) (by decide))

theorem pinned2d40 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2d40 wide).off (op2d40 wide).raw := by
  change Slice image 0x2d40 [0x45, 0x89, 0xF8]
  exact sectionAt (by decide +kernel)

noncomputable def op2d43 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2d43 [0x48, 0xFF, 0xC3]
    (inc_r64_effect_step 0x100002d43 0x48 0xc3 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x100002d43 0x48 0xc3 (by decide) (by decide) (by decide))

theorem pinned2d43 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2d43 wide).off (op2d43 wide).raw := by
  change Slice image 0x2d43 [0x48, 0xFF, 0xC3]
  exact sectionAt (by decide +kernel)

noncomputable def op2d46 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2d46 [0x89, 0xC8]
    (mov_r32_r32_effect_step 0x100002d46 0xc8 (by decide))
    (mov_r32_r32_effect_exact 0x100002d46 0xc8 (by decide))

theorem pinned2d46 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2d46 wide).off (op2d46 wide).raw := by
  change Slice image 0x2d46 [0x89, 0xC8]
  exact sectionAt (by decide +kernel)

noncomputable def op2d48 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2d48 [0x49, 0x83, 0xC4, 0x41]
    (add_r64_imm8_effect_step 0x100002d48 0x49 0xc4 0x41 (by decide) (by decide) (by decide))
    (add_r64_imm8_effect_exact 0x100002d48 0x49 0xc4 0x41 (by decide) (by decide) (by decide))

theorem pinned2d48 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2d48 wide).off (op2d48 wide).raw := by
  change Slice image 0x2d48 [0x49, 0x83, 0xC4, 0x41]
  exact sectionAt (by decide +kernel)

noncomputable def op2d4c (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2d4c [0x48, 0x39, 0xC3]
    (cmp_r64_r64_effect_step 0x100002d4c 0x48 0xc3 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x100002d4c 0x48 0xc3 (by decide) (by decide))

theorem pinned2d4c (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2d4c wide).off (op2d4c wide).raw := by
  change Slice image 0x2d4c [0x48, 0x39, 0xC3]
  exact sectionAt (by decide +kernel)

noncomputable def op2d4f [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2d4f [0x72, 0xC8]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100002d4f)
      (jcc_rel8_effect_step 0x100002d4f 2 0xc8) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100002d4f)
      (jcc_rel8_effect_exact 0x100002d4f 2 0xc8) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned2d4f [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2d4f wide).off (op2d4f wide).raw := by
  change Slice image 0x2d4f [0x72, 0xC8]
  exact sectionAt (by decide +kernel)

noncomputable def op2d51 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2d51 [0x45, 0x84, 0xC0]
    (test_r8_r8_rex_effect_step 0x100002d51 0x45 0xc0 (by decide) (by decide))
    (test_r8_r8_rex_effect_exact 0x100002d51 0x45 0xc0 (by decide) (by decide))

theorem pinned2d51 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2d51 wide).off (op2d51 wide).raw := by
  change Slice image 0x2d51 [0x45, 0x84, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op2d54 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2d54 [0x74, 0x4C]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100002d54)
      (jcc_rel8_effect_step 0x100002d54 4 0x4c) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100002d54)
      (jcc_rel8_effect_exact 0x100002d54 4 0x4c) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned2d54 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2d54 wide).off (op2d54 wide).raw := by
  change Slice image 0x2d54 [0x74, 0x4C]
  exact sectionAt (by decide +kernel)

noncomputable def op2d56 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2d56 [0x4C, 0x8D, 0x25, 0x53, 0x39, 0x36, 0x00]
    (lea_r64_effect_step 0x100002d56 0x4c (by decide) 4 (.rip 0x363953) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100002d56 0x4c (by decide) 4 (.rip 0x363953) (by decide) (by decide) (by decide))

theorem pinned2d56 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2d56 wide).off (op2d56 wide).raw := by
  change Slice image 0x2d56 [0x4C, 0x8D, 0x25, 0x53, 0x39, 0x36, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2d5d [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2d5d [0x48, 0x8B, 0x5D, 0xC0]
    (mov_r64_m64_effect_step_data 0x100002d5d 0x48 (by decide) 3 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x100002d5d 0x48 (by decide) 3 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide))

theorem pinned2d5d [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2d5d wide).off (op2d5d wide).raw := by
  change Slice image 0x2d5d [0x48, 0x8B, 0x5D, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op2d61 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2d61 [0xEB, 0x02]
    (jmp_rel8_effect_step_data 0x100002d61 0x2 (Nat.lt_of_lt_of_le (by decide) wide))
    (jmp_rel8_effect_exact_data 0x100002d61 0x2 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned2d61 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2d61 wide).off (op2d61 wide).raw := by
  change Slice image 0x2d61 [0xEB, 0x02]
  exact sectionAt (by decide +kernel)

noncomputable def op2d63 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2d63 [0x31, 0xC0]
    (xor_r32_r32_effect_step 0x100002d63 0xc0 (by decide))
    (xor_r32_r32_effect_exact 0x100002d63 0xc0 (by decide))

theorem pinned2d63 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2d63 wide).off (op2d63 wide).raw := by
  change Slice image 0x2d63 [0x31, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op2d65 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2d65 [0x31, 0xC9]
    (xor_r32_r32_effect_step 0x100002d65 0xc9 (by decide))
    (xor_r32_r32_effect_exact 0x100002d65 0xc9 (by decide))

theorem pinned2d65 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2d65 wide).off (op2d65 wide).raw := by
  change Slice image 0x2d65 [0x31, 0xC9]
  exact sectionAt (by decide +kernel)

noncomputable def op2d67 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2d67 [0x41, 0x8A, 0x14, 0x0E]
    (mov_r8_m8_rex_effect_step_data 0x100002d67 0x41 (by decide) 2 (.sib 14 (some 1) 0 .none) (by decide) (by decide) (by decide))
    (mov_r8_m8_rex_effect_exact_data 0x100002d67 0x41 (by decide) 2 (.sib 14 (some 1) 0 .none) (by decide) (by decide) (by decide))

theorem pinned2d67 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2d67 wide).off (op2d67 wide).raw := by
  change Slice image 0x2d67 [0x41, 0x8A, 0x14, 0x0E]
  exact sectionAt (by decide +kernel)

noncomputable def op2d6b (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2d6b [0x8D, 0x72, 0xD0]
    (lea_r32_effect_step 0x100002d6b 6 (.base 2 (.d8 0xd0)) (by decide) (by decide) (by decide))
    (lea_r32_effect_exact 0x100002d6b 6 (.base 2 (.d8 0xd0)) (by decide) (by decide) (by decide))

theorem pinned2d6b (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2d6b wide).off (op2d6b wide).raw := by
  change Slice image 0x2d6b [0x8D, 0x72, 0xD0]
  exact sectionAt (by decide +kernel)

noncomputable def op2d6e (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2d6e [0x40, 0x80, 0xFE, 0x0A]
    (cmp_r8_imm8_rex_effect_step 0x100002d6e 0x40 0xfe 0xa (by decide) (by decide) (by decide))
    (cmp_r8_imm8_rex_effect_exact 0x100002d6e 0x40 0xfe 0xa (by decide) (by decide) (by decide))

theorem pinned2d6e (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2d6e wide).off (op2d6e wide).raw := by
  change Slice image 0x2d6e [0x40, 0x80, 0xFE, 0x0A]
  exact sectionAt (by decide +kernel)

noncomputable def op2d72 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2d72 [0x72, 0x21]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100002d72)
      (jcc_rel8_effect_step 0x100002d72 2 0x21) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100002d72)
      (jcc_rel8_effect_exact 0x100002d72 2 0x21) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned2d72 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2d72 wide).off (op2d72 wide).raw := by
  change Slice image 0x2d72 [0x72, 0x21]
  exact sectionAt (by decide +kernel)

noncomputable def op2d74 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2d74 [0x89, 0xD6]
    (mov_r32_r32_effect_step 0x100002d74 0xd6 (by decide))
    (mov_r32_r32_effect_exact 0x100002d74 0xd6 (by decide))

theorem pinned2d74 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2d74 wide).off (op2d74 wide).raw := by
  change Slice image 0x2d74 [0x89, 0xD6]
  exact sectionAt (by decide +kernel)

noncomputable def op2d76 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2d76 [0x40, 0x80, 0xE6, 0xDF]
    (and_r8_imm8_rex_effect_step 0x100002d76 0x40 0xe6 0xdf (by decide) (by decide) (by decide))
    (and_r8_imm8_rex_effect_exact 0x100002d76 0x40 0xe6 0xdf (by decide) (by decide) (by decide))

theorem pinned2d76 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2d76 wide).off (op2d76 wide).raw := by
  change Slice image 0x2d76 [0x40, 0x80, 0xE6, 0xDF]
  exact sectionAt (by decide +kernel)

noncomputable def op2d7a (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2d7a [0x40, 0x80, 0xC6, 0xBF]
    (add_r8_imm8_rex_effect_step 0x100002d7a 0x40 0xc6 0xbf (by decide) (by decide) (by decide))
    (add_r8_imm8_rex_effect_exact 0x100002d7a 0x40 0xc6 0xbf (by decide) (by decide) (by decide))

theorem pinned2d7a (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2d7a wide).off (op2d7a wide).raw := by
  change Slice image 0x2d7a [0x40, 0x80, 0xC6, 0xBF]
  exact sectionAt (by decide +kernel)

noncomputable def op2d7e (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2d7e [0x40, 0x80, 0xFE, 0x1A]
    (cmp_r8_imm8_rex_effect_step 0x100002d7e 0x40 0xfe 0x1a (by decide) (by decide) (by decide))
    (cmp_r8_imm8_rex_effect_exact 0x100002d7e 0x40 0xfe 0x1a (by decide) (by decide) (by decide))

theorem pinned2d7e (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2d7e wide).off (op2d7e wide).raw := by
  change Slice image 0x2d7e [0x40, 0x80, 0xFE, 0x1A]
  exact sectionAt (by decide +kernel)

noncomputable def op2d82 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2d82 [0x72, 0x11]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100002d82)
      (jcc_rel8_effect_step 0x100002d82 2 0x11) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100002d82)
      (jcc_rel8_effect_exact 0x100002d82 2 0x11) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned2d82 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2d82 wide).off (op2d82 wide).raw := by
  change Slice image 0x2d82 [0x72, 0x11]
  exact sectionAt (by decide +kernel)

noncomputable def op2d84 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2d84 [0x80, 0xFA, 0x5F]
    (cmp_r8_imm8_effect_step 0x100002d84 0xfa 0x5f (by decide) (by decide) (by decide))
    (cmp_r8_imm8_effect_exact 0x100002d84 0xfa 0x5f (by decide) (by decide) (by decide))

theorem pinned2d84 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2d84 wide).off (op2d84 wide).raw := by
  change Slice image 0x2d84 [0x80, 0xFA, 0x5F]
  exact sectionAt (by decide +kernel)

noncomputable def op2d87 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2d87 [0x74, 0x0C]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100002d87)
      (jcc_rel8_effect_step 0x100002d87 4 0xc) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100002d87)
      (jcc_rel8_effect_exact 0x100002d87 4 0xc) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned2d87 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2d87 wide).off (op2d87 wide).raw := by
  change Slice image 0x2d87 [0x74, 0x0C]
  exact sectionAt (by decide +kernel)

noncomputable def op2d89 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2d89 [0x0F, 0xB6, 0xD2]
    (movzx_r32_r8_effect_step 0x100002d89 0xd2 (by decide) (by decide))
    (movzx_r32_r8_effect_exact 0x100002d89 0xd2 (by decide) (by decide))

theorem pinned2d89 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2d89 wide).off (op2d89 wide).raw := by
  change Slice image 0x2d89 [0x0F, 0xB6, 0xD2]
  exact sectionAt (by decide +kernel)

noncomputable def op2d8c (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2d8c [0x83, 0xFA, 0x2D]
    (cmp_r32_imm8_effect_step 0x100002d8c 0xfa 0x2d (by decide) (by decide))
    (cmp_r32_imm8_effect_exact 0x100002d8c 0xfa 0x2d (by decide) (by decide))

theorem pinned2d8c (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2d8c wide).off (op2d8c wide).raw := by
  change Slice image 0x2d8c [0x83, 0xFA, 0x2D]
  exact sectionAt (by decide +kernel)

noncomputable def op2d8f [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2d8f [0x0F, 0x85, 0x8A, 0x01, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100002d8f)
      (jcc_rel32_effect_step 0x100002d8f 5 0x18a) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100002d8f)
      (jcc_rel32_effect_exact 0x100002d8f 5 0x18a) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned2d8f [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2d8f wide).off (op2d8f wide).raw := by
  change Slice image 0x2d8f [0x0F, 0x85, 0x8A, 0x01, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2d95 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2d95 [0x48, 0xFF, 0xC1]
    (inc_r64_effect_step 0x100002d95 0x48 0xc1 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x100002d95 0x48 0xc1 (by decide) (by decide) (by decide))

theorem pinned2d95 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2d95 wide).off (op2d95 wide).raw := by
  change Slice image 0x2d95 [0x48, 0xFF, 0xC1]
  exact sectionAt (by decide +kernel)

noncomputable def op2d98 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2d98 [0x48, 0x39, 0xCB]
    (cmp_r64_r64_effect_step 0x100002d98 0x48 0xcb (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x100002d98 0x48 0xcb (by decide) (by decide))

theorem pinned2d98 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2d98 wide).off (op2d98 wide).raw := by
  change Slice image 0x2d98 [0x48, 0x39, 0xCB]
  exact sectionAt (by decide +kernel)

noncomputable def op2d9b [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2d9b [0x75, 0xCA]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100002d9b)
      (jcc_rel8_effect_step 0x100002d9b 5 0xca) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100002d9b)
      (jcc_rel8_effect_exact 0x100002d9b 5 0xca) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned2d9b [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2d9b wide).off (op2d9b wide).raw := by
  change Slice image 0x2d9b [0x75, 0xCA]
  exact sectionAt (by decide +kernel)

noncomputable def op2d9d (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2d9d [0x48, 0x89, 0xDA]
    (mov_r64_r64_effect_step 0x100002d9d 0x48 0xda (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100002d9d 0x48 0xda (by decide) (by decide))

theorem pinned2d9d (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2d9d wide).off (op2d9d wide).raw := by
  change Slice image 0x2d9d [0x48, 0x89, 0xDA]
  exact sectionAt (by decide +kernel)

noncomputable def op2da0 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2da0 [0xEB, 0x0D]
    (jmp_rel8_effect_step_data 0x100002da0 0xd (Nat.lt_of_lt_of_le (by decide) wide))
    (jmp_rel8_effect_exact_data 0x100002da0 0xd (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned2da0 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2da0 wide).off (op2da0 wide).raw := by
  change Slice image 0x2da0 [0xEB, 0x0D]
  exact sectionAt (by decide +kernel)

noncomputable def op2da2 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2da2 [0x31, 0xD2]
    (xor_r32_r32_effect_step 0x100002da2 0xd2 (by decide))
    (xor_r32_r32_effect_exact 0x100002da2 0xd2 (by decide))

theorem pinned2da2 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2da2 wide).off (op2da2 wide).raw := by
  change Slice image 0x2da2 [0x31, 0xD2]
  exact sectionAt (by decide +kernel)

noncomputable def op2da4 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2da4 [0x4C, 0x8D, 0x25, 0x05, 0x39, 0x36, 0x00]
    (lea_r64_effect_step 0x100002da4 0x4c (by decide) 4 (.rip 0x363905) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100002da4 0x4c (by decide) 4 (.rip 0x363905) (by decide) (by decide) (by decide))

theorem pinned2da4 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2da4 wide).off (op2da4 wide).raw := by
  change Slice image 0x2da4 [0x4C, 0x8D, 0x25, 0x05, 0x39, 0x36, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2dab [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2dab [0x48, 0x8B, 0x5D, 0xC0]
    (mov_r64_m64_effect_step_data 0x100002dab 0x48 (by decide) 3 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x100002dab 0x48 (by decide) 3 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide))

theorem pinned2dab [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2dab wide).off (op2dab wide).raw := by
  change Slice image 0x2dab [0x48, 0x8B, 0x5D, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op2daf (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2daf [0x48, 0x89, 0xC1]
    (mov_r64_r64_effect_step 0x100002daf 0x48 0xc1 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100002daf 0x48 0xc1 (by decide) (by decide))

theorem pinned2daf (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2daf wide).off (op2daf wide).raw := by
  change Slice image 0x2daf [0x48, 0x89, 0xC1]
  exact sectionAt (by decide +kernel)

noncomputable def op2db2 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2db2 [0x48, 0xC1, 0xE1, 0x06]
    (shl_r64_imm8_effect_step 0x100002db2 0x48 0xe1 0x6 (by decide) (by decide) (by decide))
    (shl_r64_imm8_effect_exact 0x100002db2 0x48 0xe1 0x6 (by decide) (by decide) (by decide))

theorem pinned2db2 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2db2 wide).off (op2db2 wide).raw := by
  change Slice image 0x2db2 [0x48, 0xC1, 0xE1, 0x06]
  exact sectionAt (by decide +kernel)

noncomputable def op2db6 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2db6 [0x48, 0x01, 0xC1]
    (add_r64_r64_effect_step 0x100002db6 0x48 0xc1 (by decide) (by decide))
    (add_r64_r64_effect_exact 0x100002db6 0x48 0xc1 (by decide) (by decide))

theorem pinned2db6 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2db6 wide).off (op2db6 wide).raw := by
  change Slice image 0x2db6 [0x48, 0x01, 0xC1]
  exact sectionAt (by decide +kernel)

noncomputable def op2db9 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2db9 [0x48, 0x8D, 0x05, 0x80, 0x39, 0x86, 0x00]
    (lea_r64_effect_step 0x100002db9 0x48 (by decide) 0 (.rip 0x863980) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100002db9 0x48 (by decide) 0 (.rip 0x863980) (by decide) (by decide) (by decide))

theorem pinned2db9 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2db9 wide).off (op2db9 wide).raw := by
  change Slice image 0x2db9 [0x48, 0x8D, 0x05, 0x80, 0x39, 0x86, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2dc0 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2dc0 [0x48, 0x8D, 0x3C, 0x08]
    (lea_r64_effect_step 0x100002dc0 0x48 (by decide) 7 (.sib 0 (some 1) 0 .none) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100002dc0 0x48 (by decide) 7 (.sib 0 (some 1) 0 .none) (by decide) (by decide) (by decide))

theorem pinned2dc0 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2dc0 wide).off (op2dc0 wide).raw := by
  change Slice image 0x2dc0 [0x48, 0x8D, 0x3C, 0x08]
  exact sectionAt (by decide +kernel)

noncomputable def op2dc4 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2dc4 [0x48, 0xFF, 0xC7]
    (inc_r64_effect_step 0x100002dc4 0x48 0xc7 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x100002dc4 0x48 0xc7 (by decide) (by decide) (by decide))

theorem pinned2dc4 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2dc4 wide).off (op2dc4 wide).raw := by
  change Slice image 0x2dc4 [0x48, 0xFF, 0xC7]
  exact sectionAt (by decide +kernel)

noncomputable def op2dc7 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2dc7 [0x44, 0x88, 0x47, 0xFF]
    (mov_m8_r8_rex_effect_step_data 0x100002dc7 0x44 (by decide) 0 (.base 7 (.d8 0xff)) (by decide) (by decide) (by decide))
    (mov_m8_r8_rex_effect_exact_data 0x100002dc7 0x44 (by decide) 0 (.base 7 (.d8 0xff)) (by decide) (by decide) (by decide))

theorem pinned2dc7 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2dc7 wide).off (op2dc7 wide).raw := by
  change Slice image 0x2dc7 [0x44, 0x88, 0x47, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op2dcb (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2dcb [0x4C, 0x89, 0xF6]
    (mov_r64_r64_effect_step 0x100002dcb 0x4c 0xf6 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100002dcb 0x4c 0xf6 (by decide) (by decide))

theorem pinned2dcb (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2dcb wide).off (op2dcb wide).raw := by
  change Slice image 0x2dcb [0x4C, 0x89, 0xF6]
  exact sectionAt (by decide +kernel)

noncomputable def op2dce [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2dce [0xE8, 0x4C, 0xD2, 0xFF, 0xFF]
    (call_rel32_effect_step_data 0x100002dce 0xffffd24c (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x100002dce 0xffffd24c (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned2dce [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2dce wide).off (op2dce wide).raw := by
  change Slice image 0x2dce [0xE8, 0x4C, 0xD2, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op2dd3 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2dd3 [0x8B, 0x05, 0x67, 0x49, 0x8A, 0x00]
    (mov_r32_m32_low_effect_step_data 0x100002dd3 0 (.rip 0x8a4967) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x100002dd3 0 (.rip 0x8a4967) (by decide) (by decide) (by decide))

theorem pinned2dd3 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2dd3 wide).off (op2dd3 wide).raw := by
  change Slice image 0x2dd3 [0x8B, 0x05, 0x67, 0x49, 0x8A, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2dd9 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2dd9 [0x8D, 0x48, 0x01]
    (lea_r32_effect_step 0x100002dd9 1 (.base 0 (.d8 0x1)) (by decide) (by decide) (by decide))
    (lea_r32_effect_exact 0x100002dd9 1 (.base 0 (.d8 0x1)) (by decide) (by decide) (by decide))

theorem pinned2dd9 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2dd9 wide).off (op2dd9 wide).raw := by
  change Slice image 0x2dd9 [0x8D, 0x48, 0x01]
  exact sectionAt (by decide +kernel)

noncomputable def op2ddc [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2ddc [0x89, 0x0D, 0x5E, 0x49, 0x8A, 0x00]
    (mov_m32_r32_low_effect_step_data 0x100002ddc 1 (.rip 0x8a495e) (by decide) (by decide) (by decide))
    (mov_m32_r32_low_effect_exact_data 0x100002ddc 1 (.rip 0x8a495e) (by decide) (by decide) (by decide))

theorem pinned2ddc [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2ddc wide).off (op2ddc wide).raw := by
  change Slice image 0x2ddc [0x89, 0x0D, 0x5E, 0x49, 0x8A, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2de2 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2de2 [0x48, 0x8D, 0x15, 0xC7, 0x38, 0x46, 0x00]
    (lea_r64_effect_step 0x100002de2 0x48 (by decide) 2 (.rip 0x4638c7) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100002de2 0x48 (by decide) 2 (.rip 0x4638c7) (by decide) (by decide) (by decide))

theorem pinned2de2 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2de2 wide).off (op2de2 wide).raw := by
  change Slice image 0x2de2 [0x48, 0x8D, 0x15, 0xC7, 0x38, 0x46, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2de9 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2de9 [0x48, 0x8B, 0x4D, 0xA8]
    (mov_r64_m64_effect_step_data 0x100002de9 0x48 (by decide) 1 (.base 5 (.d8 0xa8)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x100002de9 0x48 (by decide) 1 (.base 5 (.d8 0xa8)) (by decide) (by decide) (by decide))

theorem pinned2de9 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2de9 wide).off (op2de9 wide).raw := by
  change Slice image 0x2de9 [0x48, 0x8B, 0x4D, 0xA8]
  exact sectionAt (by decide +kernel)

noncomputable def op2ded [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2ded [0x89, 0x44, 0x11, 0x04]
    (mov_m32_r32_low_effect_step_data 0x100002ded 0 (.sib 1 (some 2) 0 (.d8 0x4)) (by decide) (by decide) (by decide))
    (mov_m32_r32_low_effect_exact_data 0x100002ded 0 (.sib 1 (some 2) 0 (.d8 0x4)) (by decide) (by decide) (by decide))

theorem pinned2ded [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2ded wide).off (op2ded wide).raw := by
  change Slice image 0x2ded [0x89, 0x44, 0x11, 0x04]
  exact sectionAt (by decide +kernel)

noncomputable def op2df1 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2df1 [0x41, 0x01, 0xDD]
    (add_r32_r32_rex_effect_step 0x100002df1 0x41 0xdd (by decide) (by decide))
    (add_r32_r32_rex_effect_exact 0x100002df1 0x41 0xdd (by decide) (by decide))

theorem pinned2df1 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2df1 wide).off (op2df1 wide).raw := by
  change Slice image 0x2df1 [0x41, 0x01, 0xDD]
  exact sectionAt (by decide +kernel)

noncomputable def op2df4 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2df4 [0xFF, 0x45, 0xD4]
    (inc_m32_effect_step_data 0x100002df4 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide))
    (inc_m32_effect_exact_data 0x100002df4 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide))

theorem pinned2df4 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2df4 wide).off (op2df4 wide).raw := by
  change Slice image 0x2df4 [0xFF, 0x45, 0xD4]
  exact sectionAt (by decide +kernel)

noncomputable def op2df7 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2df7 [0x44, 0x89, 0xEB]
    (mov_r32_r32_rex_effect_step 0x100002df7 0x44 0xeb (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x100002df7 0x44 0xeb (by decide) (by decide))

theorem pinned2df7 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2df7 wide).off (op2df7 wide).raw := by
  change Slice image 0x2df7 [0x44, 0x89, 0xEB]
  exact sectionAt (by decide +kernel)

noncomputable def op2dfa [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2dfa [0x4C, 0x8B, 0x7D, 0xC8]
    (mov_r64_m64_effect_step_data 0x100002dfa 0x4c (by decide) 7 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x100002dfa 0x4c (by decide) 7 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))

theorem pinned2dfa [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2dfa wide).off (op2dfa wide).raw := by
  change Slice image 0x2dfa [0x4C, 0x8B, 0x7D, 0xC8]
  exact sectionAt (by decide +kernel)

noncomputable def op2dfe (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2dfe [0x44, 0x89, 0xF8]
    (mov_r32_r32_rex_effect_step 0x100002dfe 0x44 0xf8 (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x100002dfe 0x44 0xf8 (by decide) (by decide))

theorem pinned2dfe (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2dfe wide).off (op2dfe wide).raw := by
  change Slice image 0x2dfe [0x44, 0x89, 0xF8]
  exact sectionAt (by decide +kernel)

noncomputable def op2e01 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2e01 [0x29, 0xD8]
    (sub_r32_r32_effect_step 0x100002e01 0xd8 (by decide))
    (sub_r32_r32_effect_exact 0x100002e01 0xd8 (by decide))

theorem pinned2e01 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2e01 wide).off (op2e01 wide).raw := by
  change Slice image 0x2e01 [0x29, 0xD8]
  exact sectionAt (by decide +kernel)

noncomputable def op2e03 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2e03 [0x83, 0xF8, 0x04]
    (cmp_r32_imm8_effect_step 0x100002e03 0xf8 0x4 (by decide) (by decide))
    (cmp_r32_imm8_effect_exact 0x100002e03 0xf8 0x4 (by decide) (by decide))

theorem pinned2e03 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2e03 wide).off (op2e03 wide).raw := by
  change Slice image 0x2e03 [0x83, 0xF8, 0x04]
  exact sectionAt (by decide +kernel)

noncomputable def op2e06 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2e06 [0x0F, 0x82, 0x13, 0x01, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100002e06)
      (jcc_rel32_effect_step 0x100002e06 2 0x113) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100002e06)
      (jcc_rel32_effect_exact 0x100002e06 2 0x113) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned2e06 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2e06 wide).off (op2e06 wide).raw := by
  change Slice image 0x2e06 [0x0F, 0x82, 0x13, 0x01, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2e0c (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2e0c [0x49, 0x89, 0xCE]
    (mov_r64_r64_effect_step 0x100002e0c 0x49 0xce (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100002e0c 0x49 0xce (by decide) (by decide))

theorem pinned2e0c (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2e0c wide).off (op2e0c wide).raw := by
  change Slice image 0x2e0c [0x49, 0x89, 0xCE]
  exact sectionAt (by decide +kernel)

noncomputable def op2e0f (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2e0f [0x48, 0x8D, 0x04, 0x0A]
    (lea_r64_effect_step 0x100002e0f 0x48 (by decide) 0 (.sib 2 (some 1) 0 .none) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100002e0f 0x48 (by decide) 0 (.sib 2 (some 1) 0 .none) (by decide) (by decide) (by decide))

theorem pinned2e0f (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2e0f wide).off (op2e0f wide).raw := by
  change Slice image 0x2e0f [0x48, 0x8D, 0x04, 0x0A]
  exact sectionAt (by decide +kernel)

noncomputable def op2e13 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2e13 [0x31, 0xC9]
    (xor_r32_r32_effect_step 0x100002e13 0xc9 (by decide))
    (xor_r32_r32_effect_exact 0x100002e13 0xc9 (by decide))

theorem pinned2e13 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2e13 wide).off (op2e13 wide).raw := by
  change Slice image 0x2e13 [0x31, 0xC9]
  exact sectionAt (by decide +kernel)

noncomputable def op2e15 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2e15 [0x89, 0xDA]
    (mov_r32_r32_effect_step 0x100002e15 0xda (by decide))
    (mov_r32_r32_effect_exact 0x100002e15 0xda (by decide))

theorem pinned2e15 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2e15 wide).off (op2e15 wide).raw := by
  change Slice image 0x2e15 [0x89, 0xDA]
  exact sectionAt (by decide +kernel)

noncomputable def op2e17 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2e17 [0x45, 0x31, 0xED]
    (xor_r32_r32_rex_effect_step 0x100002e17 0x45 0xed (by decide) (by decide))
    (xor_r32_r32_rex_effect_exact 0x100002e17 0x45 0xed (by decide) (by decide))

theorem pinned2e17 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2e17 wide).off (op2e17 wide).raw := by
  change Slice image 0x2e17 [0x45, 0x31, 0xED]
  exact sectionAt (by decide +kernel)

noncomputable def op2e1a (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2e1a [0x89, 0xD6]
    (mov_r32_r32_effect_step 0x100002e1a 0xd6 (by decide))
    (mov_r32_r32_effect_exact 0x100002e1a 0xd6 (by decide))

theorem pinned2e1a (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2e1a wide).off (op2e1a wide).raw := by
  change Slice image 0x2e1a [0x89, 0xD6]
  exact sectionAt (by decide +kernel)

noncomputable def op2e1c [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2e1c [0x42, 0x0F, 0xB6, 0x34, 0x26]
    (movzx_r32_m8_rex_effect_step_data 0x100002e1c 0x42 (by decide) 6 (.sib 6 (some 12) 0 .none) (by decide) (by decide) (by decide))
    (movzx_r32_m8_rex_effect_exact_data 0x100002e1c 0x42 (by decide) 6 (.sib 6 (some 12) 0 .none) (by decide) (by decide) (by decide))

theorem pinned2e1c [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2e1c wide).off (op2e1c wide).raw := by
  change Slice image 0x2e1c [0x42, 0x0F, 0xB6, 0x34, 0x26]
  exact sectionAt (by decide +kernel)

noncomputable def op2e21 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2e21 [0xD3, 0xE6]
    (shl_r32_cl_effect_step 0x100002e21 0xe6 (by decide) (by decide))
    (shl_r32_cl_effect_exact 0x100002e21 0xe6 (by decide) (by decide))

theorem pinned2e21 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2e21 wide).off (op2e21 wide).raw := by
  change Slice image 0x2e21 [0xD3, 0xE6]
  exact sectionAt (by decide +kernel)

noncomputable def op2e23 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2e23 [0x41, 0x09, 0xF5]
    (or_r32_r32_rex_effect_step 0x100002e23 0x41 0xf5 (by decide) (by decide))
    (or_r32_r32_rex_effect_exact 0x100002e23 0x41 0xf5 (by decide) (by decide))

theorem pinned2e23 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2e23 wide).off (op2e23 wide).raw := by
  change Slice image 0x2e23 [0x41, 0x09, 0xF5]
  exact sectionAt (by decide +kernel)

noncomputable def op2e26 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2e26 [0x48, 0x83, 0xC1, 0x08]
    (add_r64_imm8_effect_step 0x100002e26 0x48 0xc1 0x8 (by decide) (by decide) (by decide))
    (add_r64_imm8_effect_exact 0x100002e26 0x48 0xc1 0x8 (by decide) (by decide) (by decide))

theorem pinned2e26 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2e26 wide).off (op2e26 wide).raw := by
  change Slice image 0x2e26 [0x48, 0x83, 0xC1, 0x08]
  exact sectionAt (by decide +kernel)

noncomputable def op2e2a (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2e2a [0xFF, 0xC2]
    (inc_r32_effect_step 0x100002e2a 0xc2 (by decide) (by decide))
    (inc_r32_effect_exact 0x100002e2a 0xc2 (by decide) (by decide))

theorem pinned2e2a (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2e2a wide).off (op2e2a wide).raw := by
  change Slice image 0x2e2a [0xFF, 0xC2]
  exact sectionAt (by decide +kernel)

noncomputable def op2e2c (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2e2c [0x48, 0x83, 0xF9, 0x20]
    (cmp_r64_imm8_effect_step 0x100002e2c 0x48 0xf9 0x20 (by decide) (by decide) (by decide))
    (cmp_r64_imm8_effect_exact 0x100002e2c 0x48 0xf9 0x20 (by decide) (by decide) (by decide))

theorem pinned2e2c (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2e2c wide).off (op2e2c wide).raw := by
  change Slice image 0x2e2c [0x48, 0x83, 0xF9, 0x20]
  exact sectionAt (by decide +kernel)

noncomputable def op2e30 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2e30 [0x75, 0xE8]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100002e30)
      (jcc_rel8_effect_step 0x100002e30 5 0xe8) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100002e30)
      (jcc_rel8_effect_exact 0x100002e30 5 0xe8) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned2e30 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2e30 wide).off (op2e30 wide).raw := by
  change Slice image 0x2e30 [0x75, 0xE8]
  exact sectionAt (by decide +kernel)

noncomputable def op2e32 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2e32 [0x83, 0xC3, 0x04]
    (add_r32_imm8_effect_step 0x100002e32 0xc3 0x4 (by decide) (by decide))
    (add_r32_imm8_effect_exact 0x100002e32 0xc3 0x4 (by decide) (by decide))

theorem pinned2e32 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2e32 wide).off (op2e32 wide).raw := by
  change Slice image 0x2e32 [0x83, 0xC3, 0x04]
  exact sectionAt (by decide +kernel)

noncomputable def op2e35 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2e35 [0x44, 0x89, 0xF9]
    (mov_r32_r32_rex_effect_step 0x100002e35 0x44 0xf9 (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x100002e35 0x44 0xf9 (by decide) (by decide))

theorem pinned2e35 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2e35 wide).off (op2e35 wide).raw := by
  change Slice image 0x2e35 [0x44, 0x89, 0xF9]
  exact sectionAt (by decide +kernel)

noncomputable def op2e38 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2e38 [0x29, 0xD9]
    (sub_r32_r32_effect_step 0x100002e38 0xd9 (by decide))
    (sub_r32_r32_effect_exact 0x100002e38 0xd9 (by decide))

theorem pinned2e38 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2e38 wide).off (op2e38 wide).raw := by
  change Slice image 0x2e38 [0x29, 0xD9]
  exact sectionAt (by decide +kernel)

noncomputable def op2e3a (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2e3a [0x41, 0x8D, 0x55, 0xFF]
    (lea_r32_rex_effect_step 0x100002e3a 0x41 (by decide) 2 (.base 13 (.d8 0xff)) (by decide) (by decide) (by decide))
    (lea_r32_rex_effect_exact 0x100002e3a 0x41 (by decide) 2 (.base 13 (.d8 0xff)) (by decide) (by decide) (by decide))

theorem pinned2e3a (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2e3a wide).off (op2e3a wide).raw := by
  change Slice image 0x2e3a [0x41, 0x8D, 0x55, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op2e3e (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2e3e [0x39, 0xCA]
    (cmp_r32_r32_effect_step 0x100002e3e 0xca (by decide))
    (cmp_r32_r32_effect_exact 0x100002e3e 0xca (by decide))

theorem pinned2e3e (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2e3e wide).off (op2e3e wide).raw := by
  change Slice image 0x2e3e [0x39, 0xCA]
  exact sectionAt (by decide +kernel)

noncomputable def op2e40 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2e40 [0x0F, 0x83, 0xD9, 0x00, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100002e40)
      (jcc_rel32_effect_step 0x100002e40 3 0xd9) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100002e40)
      (jcc_rel32_effect_exact 0x100002e40 3 0xd9) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned2e40 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2e40 wide).off (op2e40 wide).raw := by
  change Slice image 0x2e40 [0x0F, 0x83, 0xD9, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2e46 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2e46 [0x83, 0x38, 0x06]
    (cmp_m32_imm8_effect_step_data 0x100002e46 (.base 0 .none) (by decide) (by decide) (by decide) 0x6)
    (cmp_m32_imm8_effect_exact_data 0x100002e46 (.base 0 .none) (by decide) (by decide) (by decide) 0x6)

theorem pinned2e46 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2e46 wide).off (op2e46 wide).raw := by
  change Slice image 0x2e46 [0x83, 0x38, 0x06]
  exact sectionAt (by decide +kernel)

noncomputable def op2e49 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2e49 [0x77, 0x0D]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100002e49)
      (jcc_rel8_effect_step 0x100002e49 7 0xd) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100002e49)
      (jcc_rel8_effect_exact 0x100002e49 7 0xd) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned2e49 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2e49 wide).off (op2e49 wide).raw := by
  change Slice image 0x2e49 [0x77, 0x0D]
  exact sectionAt (by decide +kernel)

noncomputable def op2e4b (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2e4b [0x41, 0x81, 0xFD, 0x00, 0x00, 0x01, 0x00]
    (cmp_r32_imm32_rex_effect_step 0x100002e4b 0x41 0xfd 0x10000 (by decide) (by decide) (by decide))
    (cmp_r32_imm32_rex_effect_exact 0x100002e4b 0x41 0xfd 0x10000 (by decide) (by decide) (by decide))

theorem pinned2e4b (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2e4b wide).off (op2e4b wide).raw := by
  change Slice image 0x2e4b [0x41, 0x81, 0xFD, 0x00, 0x00, 0x01, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2e52 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2e52 [0x0F, 0x87, 0xC7, 0x00, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100002e52)
      (jcc_rel32_effect_step 0x100002e52 7 0xc7) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100002e52)
      (jcc_rel32_effect_exact 0x100002e52 7 0xc7) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned2e52 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2e52 wide).off (op2e52 wide).raw := by
  change Slice image 0x2e52 [0x0F, 0x87, 0xC7, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2e58 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2e58 [0x89, 0xDF]
    (mov_r32_r32_effect_step 0x100002e58 0xdf (by decide))
    (mov_r32_r32_effect_exact 0x100002e58 0xdf (by decide))

theorem pinned2e58 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2e58 wide).off (op2e58 wide).raw := by
  change Slice image 0x2e58 [0x89, 0xDF]
  exact sectionAt (by decide +kernel)

noncomputable def op2e5a (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2e5a [0x4C, 0x01, 0xE7]
    (add_r64_r64_effect_step 0x100002e5a 0x4c 0xe7 (by decide) (by decide))
    (add_r64_r64_effect_exact 0x100002e5a 0x4c 0xe7 (by decide) (by decide))

theorem pinned2e5a (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2e5a wide).off (op2e5a wide).raw := by
  change Slice image 0x2e5a [0x4C, 0x01, 0xE7]
  exact sectionAt (by decide +kernel)

noncomputable def op2e5d (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2e5d [0x44, 0x89, 0xEE]
    (mov_r32_r32_rex_effect_step 0x100002e5d 0x44 0xee (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x100002e5d 0x44 0xee (by decide) (by decide))

theorem pinned2e5d (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2e5d wide).off (op2e5d wide).raw := by
  change Slice image 0x2e5d [0x44, 0x89, 0xEE]
  exact sectionAt (by decide +kernel)

noncomputable def op2e60 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2e60 [0xE8, 0xFB, 0xFA, 0xFF, 0xFF]
    (call_rel32_effect_step_data 0x100002e60 0xfffffafb (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x100002e60 0xfffffafb (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned2e60 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2e60 wide).off (op2e60 wide).raw := by
  change Slice image 0x2e60 [0xE8, 0xFB, 0xFA, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op2e65 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2e65 [0x85, 0xC0]
    (test_r32_r32_effect_step 0x100002e65 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x100002e65 0xc0 (by decide))

theorem pinned2e65 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2e65 wide).off (op2e65 wide).raw := by
  change Slice image 0x2e65 [0x85, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op2e67 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2e67 [0x0F, 0x84, 0xB2, 0x00, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100002e67)
      (jcc_rel32_effect_step 0x100002e67 4 0xb2) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100002e67)
      (jcc_rel32_effect_exact 0x100002e67 4 0xb2) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned2e67 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2e67 wide).off (op2e67 wide).raw := by
  change Slice image 0x2e67 [0x0F, 0x84, 0xB2, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2e6d (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2e6d [0x48, 0x8D, 0x15, 0x3C, 0x38, 0x46, 0x00]
    (lea_r64_effect_step 0x100002e6d 0x48 (by decide) 2 (.rip 0x46383c) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100002e6d 0x48 (by decide) 2 (.rip 0x46383c) (by decide) (by decide) (by decide))

theorem pinned2e6d (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2e6d wide).off (op2e6d wide).raw := by
  change Slice image 0x2e6d [0x48, 0x8D, 0x15, 0x3C, 0x38, 0x46, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2e74 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2e74 [0x41, 0x89, 0x5C, 0x16, 0x08]
    (mov_m32_r32_effect_step_data 0x100002e74 0x41 (by decide) 3 (.sib 14 (some 2) 0 (.d8 0x8)) (by decide) (by decide) (by decide))
    (mov_m32_r32_effect_exact_data 0x100002e74 0x41 (by decide) 3 (.sib 14 (some 2) 0 (.d8 0x8)) (by decide) (by decide) (by decide))

theorem pinned2e74 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2e74 wide).off (op2e74 wide).raw := by
  change Slice image 0x2e74 [0x41, 0x89, 0x5C, 0x16, 0x08]
  exact sectionAt (by decide +kernel)

noncomputable def op2e79 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2e79 [0x45, 0x89, 0x6C, 0x16, 0x0C]
    (mov_m32_r32_effect_step_data 0x100002e79 0x45 (by decide) 5 (.sib 14 (some 2) 0 (.d8 0xc)) (by decide) (by decide) (by decide))
    (mov_m32_r32_effect_exact_data 0x100002e79 0x45 (by decide) 5 (.sib 14 (some 2) 0 (.d8 0xc)) (by decide) (by decide) (by decide))

theorem pinned2e79 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2e79 wide).off (op2e79 wide).raw := by
  change Slice image 0x2e79 [0x45, 0x89, 0x6C, 0x16, 0x0C]
  exact sectionAt (by decide +kernel)

noncomputable def op2e7e (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2e7e [0x41, 0x01, 0xDD]
    (add_r32_r32_rex_effect_step 0x100002e7e 0x41 0xdd (by decide) (by decide))
    (add_r32_r32_rex_effect_exact 0x100002e7e 0x41 0xdd (by decide) (by decide))

theorem pinned2e7e (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2e7e wide).off (op2e7e wide).raw := by
  change Slice image 0x2e7e [0x41, 0x01, 0xDD]
  exact sectionAt (by decide +kernel)

noncomputable def op2e81 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2e81 [0x48, 0x8B, 0x75, 0xA0]
    (mov_r64_m64_effect_step_data 0x100002e81 0x48 (by decide) 6 (.base 5 (.d8 0xa0)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x100002e81 0x48 (by decide) 6 (.base 5 (.d8 0xa0)) (by decide) (by decide) (by decide))

theorem pinned2e81 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2e81 wide).off (op2e81 wide).raw := by
  change Slice image 0x2e81 [0x48, 0x8B, 0x75, 0xA0]
  exact sectionAt (by decide +kernel)

noncomputable def op2e85 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2e85 [0x48, 0xFF, 0xC6]
    (inc_r64_effect_step 0x100002e85 0x48 0xc6 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x100002e85 0x48 0xc6 (by decide) (by decide) (by decide))

theorem pinned2e85 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2e85 wide).off (op2e85 wide).raw := by
  change Slice image 0x2e85 [0x48, 0xFF, 0xC6]
  exact sectionAt (by decide +kernel)

noncomputable def op2e88 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2e88 [0x0F, 0xB6, 0x0D, 0x21, 0x38, 0x36, 0x00]
    (movzx_r32_m8_effect_step_data 0x100002e88 1 (.rip 0x363821) (by decide) (by decide) (by decide))
    (movzx_r32_m8_effect_exact_data 0x100002e88 1 (.rip 0x363821) (by decide) (by decide) (by decide))

theorem pinned2e88 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2e88 wide).off (op2e88 wide).raw := by
  change Slice image 0x2e88 [0x0F, 0xB6, 0x0D, 0x21, 0x38, 0x36, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2e8f (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2e8f [0x48, 0x39, 0xCE]
    (cmp_r64_r64_effect_step 0x100002e8f 0x48 0xce (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x100002e8f 0x48 0xce (by decide) (by decide))

theorem pinned2e8f (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2e8f wide).off (op2e8f wide).raw := by
  change Slice image 0x2e8f [0x48, 0x39, 0xCE]
  exact sectionAt (by decide +kernel)

noncomputable def op2e92 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2e92 [0x73, 0x09]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100002e92)
      (jcc_rel8_effect_step 0x100002e92 3 0x9) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100002e92)
      (jcc_rel8_effect_exact 0x100002e92 3 0x9) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned2e92 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2e92 wide).off (op2e92 wide).raw := by
  change Slice image 0x2e92 [0x73, 0x09]
  exact sectionAt (by decide +kernel)

noncomputable def op2e94 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2e94 [0x45, 0x39, 0xFD]
    (cmp_r32_r32_rex_effect_step 0x100002e94 0x45 0xfd (by decide) (by decide))
    (cmp_r32_r32_rex_effect_exact 0x100002e94 0x45 0xfd (by decide) (by decide))

theorem pinned2e94 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2e94 wide).off (op2e94 wide).raw := by
  change Slice image 0x2e94 [0x45, 0x39, 0xFD]
  exact sectionAt (by decide +kernel)

noncomputable def op2e97 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2e97 [0x0F, 0x85, 0xEC, 0xFD, 0xFF, 0xFF]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100002e97)
      (jcc_rel32_effect_step 0x100002e97 5 0xfffffdec) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100002e97)
      (jcc_rel32_effect_exact 0x100002e97 5 0xfffffdec) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned2e97 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2e97 wide).off (op2e97 wide).raw := by
  change Slice image 0x2e97 [0x0F, 0x85, 0xEC, 0xFD, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op2e9d (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2e9d [0x31, 0xC0]
    (xor_r32_r32_effect_step 0x100002e9d 0xc0 (by decide))
    (xor_r32_r32_effect_exact 0x100002e9d 0xc0 (by decide))

theorem pinned2e9d (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2e9d wide).off (op2e9d wide).raw := by
  change Slice image 0x2e9d [0x31, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op2e9f (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2e9f [0x48, 0x39, 0xCE]
    (cmp_r64_r64_effect_step 0x100002e9f 0x48 0xce (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x100002e9f 0x48 0xce (by decide) (by decide))

theorem pinned2e9f (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2e9f wide).off (op2e9f wide).raw := by
  change Slice image 0x2e9f [0x48, 0x39, 0xCE]
  exact sectionAt (by decide +kernel)

noncomputable def op2ea2 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2ea2 [0x72, 0x7D]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100002ea2)
      (jcc_rel8_effect_step 0x100002ea2 2 0x7d) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100002ea2)
      (jcc_rel8_effect_exact 0x100002ea2 2 0x7d) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned2ea2 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2ea2 wide).off (op2ea2 wide).raw := by
  change Slice image 0x2ea2 [0x72, 0x7D]
  exact sectionAt (by decide +kernel)

noncomputable def op2ea4 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2ea4 [0xBA, 0x00, 0x00, 0x00, 0x00]
    (mov_r32_imm32_effect_step 0x100002ea4 0xba (by decide) 0x0)
    (mov_r32_imm32_effect_exact 0x100002ea4 0xba (by decide) 0x0)

theorem pinned2ea4 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2ea4 wide).off (op2ea4 wide).raw := by
  change Slice image 0x2ea4 [0xBA, 0x00, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2ea9 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2ea9 [0x45, 0x39, 0xFD]
    (cmp_r32_r32_rex_effect_step 0x100002ea9 0x45 0xfd (by decide) (by decide))
    (cmp_r32_r32_rex_effect_exact 0x100002ea9 0x45 0xfd (by decide) (by decide))

theorem pinned2ea9 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2ea9 wide).off (op2ea9 wide).raw := by
  change Slice image 0x2ea9 [0x45, 0x39, 0xFD]
  exact sectionAt (by decide +kernel)

noncomputable def op2eac [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2eac [0x48, 0x8B, 0x75, 0xB0]
    (mov_r64_m64_effect_step_data 0x100002eac 0x48 (by decide) 6 (.base 5 (.d8 0xb0)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x100002eac 0x48 (by decide) 6 (.base 5 (.d8 0xb0)) (by decide) (by decide) (by decide))

theorem pinned2eac [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2eac wide).off (op2eac wide).raw := by
  change Slice image 0x2eac [0x48, 0x8B, 0x75, 0xB0]
  exact sectionAt (by decide +kernel)

noncomputable def op2eb0 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2eb0 [0x75, 0x71]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100002eb0)
      (jcc_rel8_effect_step 0x100002eb0 5 0x71) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100002eb0)
      (jcc_rel8_effect_exact 0x100002eb0 5 0x71) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned2eb0 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2eb0 wide).off (op2eb0 wide).raw := by
  change Slice image 0x2eb0 [0x75, 0x71]
  exact sectionAt (by decide +kernel)

noncomputable def op2eb2 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2eb2 [0x8B, 0x45, 0xD4]
    (mov_r32_m32_low_effect_step_data 0x100002eb2 0 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x100002eb2 0 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide))

theorem pinned2eb2 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2eb2 wide).off (op2eb2 wide).raw := by
  change Slice image 0x2eb2 [0x8B, 0x45, 0xD4]
  exact sectionAt (by decide +kernel)

noncomputable def op2eb5 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2eb5 [0x85, 0xC0]
    (test_r32_r32_effect_step 0x100002eb5 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x100002eb5 0xc0 (by decide))

theorem pinned2eb5 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2eb5 wide).off (op2eb5 wide).raw := by
  change Slice image 0x2eb5 [0x85, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op2eb7 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2eb7 [0x74, 0x09]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100002eb7)
      (jcc_rel8_effect_step 0x100002eb7 4 0x9) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100002eb7)
      (jcc_rel8_effect_exact 0x100002eb7 4 0x9) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned2eb7 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2eb7 wide).off (op2eb7 wide).raw := by
  change Slice image 0x2eb7 [0x74, 0x09]
  exact sectionAt (by decide +kernel)

noncomputable def op2eb9 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2eb9 [0x83, 0x3D, 0x80, 0x48, 0x8A, 0x00, 0x00]
    (cmp_m32_imm8_effect_step_data 0x100002eb9 (.rip 0x8a4880) (by decide) (by decide) (by decide) 0x0)
    (cmp_m32_imm8_effect_exact_data 0x100002eb9 (.rip 0x8a4880) (by decide) (by decide) (by decide) 0x0)

theorem pinned2eb9 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2eb9 wide).off (op2eb9 wide).raw := by
  change Slice image 0x2eb9 [0x83, 0x3D, 0x80, 0x48, 0x8A, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2ec0 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2ec0 [0x74, 0x5D]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100002ec0)
      (jcc_rel8_effect_step 0x100002ec0 4 0x5d) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100002ec0)
      (jcc_rel8_effect_exact 0x100002ec0 4 0x5d) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned2ec0 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2ec0 wide).off (op2ec0 wide).raw := by
  change Slice image 0x2ec0 [0x74, 0x5D]
  exact sectionAt (by decide +kernel)

noncomputable def op2ec2 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2ec2 [0x85, 0xC0]
    (test_r32_r32_effect_step 0x100002ec2 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x100002ec2 0xc0 (by decide))

theorem pinned2ec2 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2ec2 wide).off (op2ec2 wide).raw := by
  change Slice image 0x2ec2 [0x85, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op2ec4 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2ec4 [0x74, 0x6C]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100002ec4)
      (jcc_rel8_effect_step 0x100002ec4 4 0x6c) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100002ec4)
      (jcc_rel8_effect_exact 0x100002ec4 4 0x6c) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned2ec4 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2ec4 wide).off (op2ec4 wide).raw := by
  change Slice image 0x2ec4 [0x74, 0x6C]
  exact sectionAt (by decide +kernel)

noncomputable def op2ec6 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2ec6 [0x8B, 0x05, 0x64, 0x38, 0x46, 0x00]
    (mov_r32_m32_low_effect_step_data 0x100002ec6 0 (.rip 0x463864) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x100002ec6 0 (.rip 0x463864) (by decide) (by decide) (by decide))

theorem pinned2ec6 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2ec6 wide).off (op2ec6 wide).raw := by
  change Slice image 0x2ec6 [0x8B, 0x05, 0x64, 0x38, 0x46, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2ecc (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2ecc [0x48, 0x3D, 0xFF, 0xFF, 0x3F, 0x00]
    (cmp_rax_imm32_effect_step 0x100002ecc 0x48 0x3fffff (by decide))
    (cmp_rax_imm32_effect_exact 0x100002ecc 0x48 0x3fffff (by decide))

theorem pinned2ecc (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2ecc wide).off (op2ecc wide).raw := by
  change Slice image 0x2ecc [0x48, 0x3D, 0xFF, 0xFF, 0x3F, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2ed2 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2ed2 [0x77, 0x4B]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100002ed2)
      (jcc_rel8_effect_step 0x100002ed2 7 0x4b) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100002ed2)
      (jcc_rel8_effect_exact 0x100002ed2 7 0x4b) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned2ed2 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2ed2 wide).off (op2ed2 wide).raw := by
  change Slice image 0x2ed2 [0x77, 0x4B]
  exact sectionAt (by decide +kernel)

noncomputable def op2ed4 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2ed4 [0x48, 0x8D, 0x48, 0x01]
    (lea_r64_effect_step 0x100002ed4 0x48 (by decide) 1 (.base 0 (.d8 0x1)) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100002ed4 0x48 (by decide) 1 (.base 0 (.d8 0x1)) (by decide) (by decide) (by decide))

theorem pinned2ed4 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2ed4 wide).off (op2ed4 wide).raw := by
  change Slice image 0x2ed4 [0x48, 0x8D, 0x48, 0x01]
  exact sectionAt (by decide +kernel)

noncomputable def op2ed8 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2ed8 [0x89, 0x0D, 0x52, 0x38, 0x46, 0x00]
    (mov_m32_r32_low_effect_step_data 0x100002ed8 1 (.rip 0x463852) (by decide) (by decide) (by decide))
    (mov_m32_r32_low_effect_exact_data 0x100002ed8 1 (.rip 0x463852) (by decide) (by decide) (by decide))

theorem pinned2ed8 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2ed8 wide).off (op2ed8 wide).raw := by
  change Slice image 0x2ed8 [0x89, 0x0D, 0x52, 0x38, 0x46, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2ede (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2ede [0x48, 0x8D, 0x0D, 0x5B, 0x38, 0x46, 0x00]
    (lea_r64_effect_step 0x100002ede 0x48 (by decide) 1 (.rip 0x46385b) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100002ede 0x48 (by decide) 1 (.rip 0x46385b) (by decide) (by decide) (by decide))

theorem pinned2ede (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2ede wide).off (op2ede wide).raw := by
  change Slice image 0x2ede [0x48, 0x8D, 0x0D, 0x5B, 0x38, 0x46, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2ee5 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2ee5 [0xC6, 0x04, 0x08, 0x2C]
    (mov_m8_imm8_effect_step_data 0x100002ee5 (.sib 0 (some 1) 0 .none) (by decide) (by decide) (by decide) 0x2c)
    (mov_m8_imm8_effect_exact_data 0x100002ee5 (.sib 0 (some 1) 0 .none) (by decide) (by decide) (by decide) 0x2c)

theorem pinned2ee5 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2ee5 wide).off (op2ee5 wide).raw := by
  change Slice image 0x2ee5 [0xC6, 0x04, 0x08, 0x2C]
  exact sectionAt (by decide +kernel)

noncomputable def op2ee9 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2ee9 [0x41, 0x89, 0xC6]
    (mov_r32_r32_rex_effect_step 0x100002ee9 0x41 0xc6 (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x100002ee9 0x41 0xc6 (by decide) (by decide))

theorem pinned2ee9 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2ee9 wide).off (op2ee9 wide).raw := by
  change Slice image 0x2ee9 [0x41, 0x89, 0xC6]
  exact sectionAt (by decide +kernel)

noncomputable def op2eec (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2eec [0x41, 0x81, 0xF6, 0xFF, 0xFF, 0x3F, 0x00]
    (xor_r32_imm32_rex_effect_step 0x100002eec 0x41 0xf6 0x3fffff (by decide) (by decide) (by decide))
    (xor_r32_imm32_rex_effect_exact 0x100002eec 0x41 0xf6 0x3fffff (by decide) (by decide) (by decide))

theorem pinned2eec (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2eec wide).off (op2eec wide).raw := by
  change Slice image 0x2eec [0x41, 0x81, 0xF6, 0xFF, 0xFF, 0x3F, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2ef3 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2ef3 [0x48, 0x8D, 0x14, 0x08]
    (lea_r64_effect_step 0x100002ef3 0x48 (by decide) 2 (.sib 0 (some 1) 0 .none) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100002ef3 0x48 (by decide) 2 (.sib 0 (some 1) 0 .none) (by decide) (by decide) (by decide))

theorem pinned2ef3 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2ef3 wide).off (op2ef3 wide).raw := by
  change Slice image 0x2ef3 [0x48, 0x8D, 0x14, 0x08]
  exact sectionAt (by decide +kernel)

noncomputable def op2ef7 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2ef7 [0x48, 0xFF, 0xC2]
    (inc_r64_effect_step 0x100002ef7 0x48 0xc2 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x100002ef7 0x48 0xc2 (by decide) (by decide) (by decide))

theorem pinned2ef7 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2ef7 wide).off (op2ef7 wide).raw := by
  change Slice image 0x2ef7 [0x48, 0xFF, 0xC2]
  exact sectionAt (by decide +kernel)

noncomputable def op2efa [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2efa [0x48, 0x8B, 0x7D, 0xB8]
    (mov_r64_m64_effect_step_data 0x100002efa 0x48 (by decide) 7 (.base 5 (.d8 0xb8)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x100002efa 0x48 (by decide) 7 (.base 5 (.d8 0xb8)) (by decide) (by decide) (by decide))

theorem pinned2efa [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2efa wide).off (op2efa wide).raw := by
  change Slice image 0x2efa [0x48, 0x8B, 0x7D, 0xB8]
  exact sectionAt (by decide +kernel)

noncomputable def op2efe (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2efe [0x44, 0x89, 0xF1]
    (mov_r32_r32_rex_effect_step 0x100002efe 0x44 0xf1 (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x100002efe 0x44 0xf1 (by decide) (by decide))

theorem pinned2efe (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2efe wide).off (op2efe wide).raw := by
  change Slice image 0x2efe [0x44, 0x89, 0xF1]
  exact sectionAt (by decide +kernel)

noncomputable def op2f01 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2f01 [0xE8, 0xB8, 0x10, 0x00, 0x00]
    (call_rel32_effect_step_data 0x100002f01 0x10b8 (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x100002f01 0x10b8 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned2f01 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2f01 wide).off (op2f01 wide).raw := by
  change Slice image 0x2f01 [0xE8, 0xB8, 0x10, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2f06 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2f06 [0x8D, 0x48, 0xFF]
    (lea_r32_effect_step 0x100002f06 1 (.base 0 (.d8 0xff)) (by decide) (by decide) (by decide))
    (lea_r32_effect_exact 0x100002f06 1 (.base 0 (.d8 0xff)) (by decide) (by decide) (by decide))

theorem pinned2f06 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2f06 wide).off (op2f06 wide).raw := by
  change Slice image 0x2f06 [0x8D, 0x48, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op2f09 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2f09 [0x44, 0x39, 0xF1]
    (cmp_r32_r32_rex_effect_step 0x100002f09 0x44 0xf1 (by decide) (by decide))
    (cmp_r32_r32_rex_effect_exact 0x100002f09 0x44 0xf1 (by decide) (by decide))

theorem pinned2f09 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2f09 wide).off (op2f09 wide).raw := by
  change Slice image 0x2f09 [0x44, 0x39, 0xF1]
  exact sectionAt (by decide +kernel)

noncomputable def op2f0c [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2f0c [0x48, 0x8B, 0x4D, 0xC8]
    (mov_r64_m64_effect_step_data 0x100002f0c 0x48 (by decide) 1 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x100002f0c 0x48 (by decide) 1 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))

theorem pinned2f0c [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2f0c wide).off (op2f0c wide).raw := by
  change Slice image 0x2f0c [0x48, 0x8B, 0x4D, 0xC8]
  exact sectionAt (by decide +kernel)

noncomputable def op2f10 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2f10 [0x73, 0x0D]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100002f10)
      (jcc_rel8_effect_step 0x100002f10 3 0xd) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100002f10)
      (jcc_rel8_effect_exact 0x100002f10 3 0xd) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned2f10 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2f10 wide).off (op2f10 wide).raw := by
  change Slice image 0x2f10 [0x73, 0x0D]
  exact sectionAt (by decide +kernel)

noncomputable def op2f12 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2f12 [0x01, 0x05, 0x18, 0x38, 0x46, 0x00]
    (add_m32_r32_effect_step_data 0x100002f12 0 (.rip 0x463818) (by decide) (by decide) (by decide))
    (add_m32_r32_effect_exact_data 0x100002f12 0 (.rip 0x463818) (by decide) (by decide) (by decide))

theorem pinned2f12 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2f12 wide).off (op2f12 wide).raw := by
  change Slice image 0x2f12 [0x01, 0x05, 0x18, 0x38, 0x46, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2f18 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2f18 [0xB8, 0x02, 0x00, 0x00, 0x00]
    (mov_r32_imm32_effect_step 0x100002f18 0xb8 (by decide) 0x2)
    (mov_r32_imm32_effect_exact 0x100002f18 0xb8 (by decide) 0x2)

theorem pinned2f18 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2f18 wide).off (op2f18 wide).raw := by
  change Slice image 0x2f18 [0xB8, 0x02, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2f1d [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2f1d [0xEB, 0x1C]
    (jmp_rel8_effect_step_data 0x100002f1d 0x1c (Nat.lt_of_lt_of_le (by decide) wide))
    (jmp_rel8_effect_exact_data 0x100002f1d 0x1c (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned2f1d [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2f1d wide).off (op2f1d wide).raw := by
  change Slice image 0x2f1d [0xEB, 0x1C]
  exact sectionAt (by decide +kernel)

noncomputable def op2f1f (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2f1f [0x31, 0xC0]
    (xor_r32_r32_effect_step 0x100002f1f 0xc0 (by decide))
    (xor_r32_r32_effect_exact 0x100002f1f 0xc0 (by decide))

theorem pinned2f1f (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2f1f wide).off (op2f1f wide).raw := by
  change Slice image 0x2f1f [0x31, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op2f21 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2f21 [0x31, 0xD2]
    (xor_r32_r32_effect_step 0x100002f21 0xd2 (by decide))
    (xor_r32_r32_effect_exact 0x100002f21 0xd2 (by decide))

theorem pinned2f21 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2f21 wide).off (op2f21 wide).raw := by
  change Slice image 0x2f21 [0x31, 0xD2]
  exact sectionAt (by decide +kernel)

noncomputable def op2f23 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2f23 [0x48, 0x83, 0xC4, 0x38]
    (add_r64_imm8_effect_step 0x100002f23 0x48 0xc4 0x38 (by decide) (by decide) (by decide))
    (add_r64_imm8_effect_exact 0x100002f23 0x48 0xc4 0x38 (by decide) (by decide) (by decide))

theorem pinned2f23 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2f23 wide).off (op2f23 wide).raw := by
  change Slice image 0x2f23 [0x48, 0x83, 0xC4, 0x38]
  exact sectionAt (by decide +kernel)

noncomputable def op2f27 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2f27 [0x5B]
    (pop_r64_effect_step_data 0x100002f27 0x5b (by decide) (by decide))
    (pop_r64_effect_exact_data 0x100002f27 0x5b (by decide))

theorem pinned2f27 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2f27 wide).off (op2f27 wide).raw := by
  change Slice image 0x2f27 [0x5B]
  exact sectionAt (by decide +kernel)

noncomputable def op2f28 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2f28 [0x41, 0x5C]
    (pop_r64_rex_effect_step_data 0x100002f28 0x41 0x5c (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x100002f28 0x41 0x5c (by decide) (by decide))

theorem pinned2f28 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2f28 wide).off (op2f28 wide).raw := by
  change Slice image 0x2f28 [0x41, 0x5C]
  exact sectionAt (by decide +kernel)

noncomputable def op2f2a [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2f2a [0x41, 0x5D]
    (pop_r64_rex_effect_step_data 0x100002f2a 0x41 0x5d (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x100002f2a 0x41 0x5d (by decide) (by decide))

theorem pinned2f2a [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2f2a wide).off (op2f2a wide).raw := by
  change Slice image 0x2f2a [0x41, 0x5D]
  exact sectionAt (by decide +kernel)

noncomputable def op2f2c [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2f2c [0x41, 0x5E]
    (pop_r64_rex_effect_step_data 0x100002f2c 0x41 0x5e (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x100002f2c 0x41 0x5e (by decide) (by decide))

theorem pinned2f2c [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2f2c wide).off (op2f2c wide).raw := by
  change Slice image 0x2f2c [0x41, 0x5E]
  exact sectionAt (by decide +kernel)

noncomputable def op2f2e [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2f2e [0x41, 0x5F]
    (pop_r64_rex_effect_step_data 0x100002f2e 0x41 0x5f (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x100002f2e 0x41 0x5f (by decide) (by decide))

theorem pinned2f2e [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2f2e wide).off (op2f2e wide).raw := by
  change Slice image 0x2f2e [0x41, 0x5F]
  exact sectionAt (by decide +kernel)

noncomputable def op2f30 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2f30 [0x5D]
    (pop_r64_effect_step_data 0x100002f30 0x5d (by decide) (by decide))
    (pop_r64_effect_exact_data 0x100002f30 0x5d (by decide))

theorem pinned2f30 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2f30 wide).off (op2f30 wide).raw := by
  change Slice image 0x2f30 [0x5D]
  exact sectionAt (by decide +kernel)

noncomputable def op2f31 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2f31 [0xC3]
    (ret_effect_step_data 0x100002f31)
    (ret_effect_exact_data 0x100002f31)

theorem pinned2f31 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2f31 wide).off (op2f31 wide).raw := by
  change Slice image 0x2f31 [0xC3]
  exact sectionAt (by decide +kernel)

noncomputable def op2f32 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2f32 [0xB8, 0x03, 0x00, 0x00, 0x00]
    (mov_r32_imm32_effect_step 0x100002f32 0xb8 (by decide) 0x3)
    (mov_r32_imm32_effect_exact 0x100002f32 0xb8 (by decide) 0x3)

theorem pinned2f32 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2f32 wide).off (op2f32 wide).raw := by
  change Slice image 0x2f32 [0xB8, 0x03, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2f37 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2f37 [0x48, 0x8B, 0x4D, 0xC8]
    (mov_r64_m64_effect_step_data 0x100002f37 0x48 (by decide) 1 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x100002f37 0x48 (by decide) 1 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))

theorem pinned2f37 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2f37 wide).off (op2f37 wide).raw := by
  change Slice image 0x2f37 [0x48, 0x8B, 0x4D, 0xC8]
  exact sectionAt (by decide +kernel)

noncomputable def op2f3b [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2f3b [0x89, 0x05, 0x53, 0x37, 0x16, 0x00]
    (mov_m32_r32_low_effect_step_data 0x100002f3b 0 (.rip 0x163753) (by decide) (by decide) (by decide))
    (mov_m32_r32_low_effect_exact_data 0x100002f3b 0 (.rip 0x163753) (by decide) (by decide) (by decide))

theorem pinned2f3b [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2f3b wide).off (op2f3b wide).raw := by
  change Slice image 0x2f3b [0x89, 0x05, 0x53, 0x37, 0x16, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2f41 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2f41 [0x4C, 0x89, 0xE0]
    (mov_r64_r64_effect_step 0x100002f41 0x4c 0xe0 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100002f41 0x4c 0xe0 (by decide) (by decide))

theorem pinned2f41 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2f41 wide).off (op2f41 wide).raw := by
  change Slice image 0x2f41 [0x4C, 0x89, 0xE0]
  exact sectionAt (by decide +kernel)

noncomputable def op2f44 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2f44 [0x89, 0xCA]
    (mov_r32_r32_effect_step 0x100002f44 0xca (by decide))
    (mov_r32_r32_effect_exact 0x100002f44 0xca (by decide))

theorem pinned2f44 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2f44 wide).off (op2f44 wide).raw := by
  change Slice image 0x2f44 [0x89, 0xCA]
  exact sectionAt (by decide +kernel)

noncomputable def op2f46 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2f46 [0xEB, 0xDB]
    (jmp_rel8_effect_step_data 0x100002f46 0xdb (Nat.lt_of_lt_of_le (by decide) wide))
    (jmp_rel8_effect_exact_data 0x100002f46 0xdb (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned2f46 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2f46 wide).off (op2f46 wide).raw := by
  change Slice image 0x2f46 [0xEB, 0xDB]
  exact sectionAt (by decide +kernel)

noncomputable def op2f48 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2f48 [0x55]
    (push_r64_effect_step_data 0x100002f48 0x55 (by decide))
    (push_r64_effect_exact_data 0x100002f48 0x55 (by decide))

theorem pinned2f48 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2f48 wide).off (op2f48 wide).raw := by
  change Slice image 0x2f48 [0x55]
  exact sectionAt (by decide +kernel)

noncomputable def op2f49 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2f49 [0x48, 0x89, 0xE5]
    (mov_r64_r64_effect_step 0x100002f49 0x48 0xe5 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100002f49 0x48 0xe5 (by decide) (by decide))

theorem pinned2f49 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2f49 wide).off (op2f49 wide).raw := by
  change Slice image 0x2f49 [0x48, 0x89, 0xE5]
  exact sectionAt (by decide +kernel)

noncomputable def op2f4c (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2f4c [0x31, 0xC0]
    (xor_r32_r32_effect_step 0x100002f4c 0xc0 (by decide))
    (xor_r32_r32_effect_exact 0x100002f4c 0xc0 (by decide))

theorem pinned2f4c (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2f4c wide).off (op2f4c wide).raw := by
  change Slice image 0x2f4c [0x31, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op2f4e [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2f4e [0x83, 0x3D, 0x3F, 0x37, 0x16, 0x00, 0x03]
    (cmp_m32_imm8_effect_step_data 0x100002f4e (.rip 0x16373f) (by decide) (by decide) (by decide) 0x3)
    (cmp_m32_imm8_effect_exact_data 0x100002f4e (.rip 0x16373f) (by decide) (by decide) (by decide) 0x3)

theorem pinned2f4e [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2f4e wide).off (op2f4e wide).raw := by
  change Slice image 0x2f4e [0x83, 0x3D, 0x3F, 0x37, 0x16, 0x00, 0x03]
  exact sectionAt (by decide +kernel)

noncomputable def op2f55 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2f55 [0x0F, 0x94, 0xC0]
    (StepEffect.atFlags fun c => (setcc_r8_effect_step 0x100002f55 4 0xc0 (by decide) (by decide) c))
    (StepExact.atFlags fun c => (setcc_r8_effect_exact 0x100002f55 4 0xc0 (by decide) (by decide) c))

theorem pinned2f55 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2f55 wide).off (op2f55 wide).raw := by
  change Slice image 0x2f55 [0x0F, 0x94, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op2f58 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2f58 [0x5D]
    (pop_r64_effect_step_data 0x100002f58 0x5d (by decide) (by decide))
    (pop_r64_effect_exact_data 0x100002f58 0x5d (by decide))

theorem pinned2f58 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2f58 wide).off (op2f58 wide).raw := by
  change Slice image 0x2f58 [0x5D]
  exact sectionAt (by decide +kernel)

noncomputable def op2f59 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2f59 [0xC3]
    (ret_effect_step_data 0x100002f59)
    (ret_effect_exact_data 0x100002f59)

theorem pinned2f59 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2f59 wide).off (op2f59 wide).raw := by
  change Slice image 0x2f59 [0xC3]
  exact sectionAt (by decide +kernel)

noncomputable def op2f5a [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2f5a [0x55]
    (push_r64_effect_step_data 0x100002f5a 0x55 (by decide))
    (push_r64_effect_exact_data 0x100002f5a 0x55 (by decide))

theorem pinned2f5a [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2f5a wide).off (op2f5a wide).raw := by
  change Slice image 0x2f5a [0x55]
  exact sectionAt (by decide +kernel)

noncomputable def op2f5b (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2f5b [0x48, 0x89, 0xE5]
    (mov_r64_r64_effect_step 0x100002f5b 0x48 0xe5 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100002f5b 0x48 0xe5 (by decide) (by decide))

theorem pinned2f5b (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2f5b wide).off (op2f5b wide).raw := by
  change Slice image 0x2f5b [0x48, 0x89, 0xE5]
  exact sectionAt (by decide +kernel)

noncomputable def op2f5e [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2f5e [0x41, 0x57]
    (push_r64_rex_effect_step_data 0x100002f5e 0x41 0x57 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x100002f5e 0x41 0x57 (by decide) (by decide))

theorem pinned2f5e [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2f5e wide).off (op2f5e wide).raw := by
  change Slice image 0x2f5e [0x41, 0x57]
  exact sectionAt (by decide +kernel)

noncomputable def op2f60 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2f60 [0x41, 0x56]
    (push_r64_rex_effect_step_data 0x100002f60 0x41 0x56 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x100002f60 0x41 0x56 (by decide) (by decide))

theorem pinned2f60 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2f60 wide).off (op2f60 wide).raw := by
  change Slice image 0x2f60 [0x41, 0x56]
  exact sectionAt (by decide +kernel)

noncomputable def op2f62 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2f62 [0x41, 0x55]
    (push_r64_rex_effect_step_data 0x100002f62 0x41 0x55 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x100002f62 0x41 0x55 (by decide) (by decide))

theorem pinned2f62 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2f62 wide).off (op2f62 wide).raw := by
  change Slice image 0x2f62 [0x41, 0x55]
  exact sectionAt (by decide +kernel)

noncomputable def op2f64 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2f64 [0x41, 0x54]
    (push_r64_rex_effect_step_data 0x100002f64 0x41 0x54 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x100002f64 0x41 0x54 (by decide) (by decide))

theorem pinned2f64 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2f64 wide).off (op2f64 wide).raw := by
  change Slice image 0x2f64 [0x41, 0x54]
  exact sectionAt (by decide +kernel)

noncomputable def op2f66 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2f66 [0x53]
    (push_r64_effect_step_data 0x100002f66 0x53 (by decide))
    (push_r64_effect_exact_data 0x100002f66 0x53 (by decide))

theorem pinned2f66 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2f66 wide).off (op2f66 wide).raw := by
  change Slice image 0x2f66 [0x53]
  exact sectionAt (by decide +kernel)

noncomputable def op2f67 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2f67 [0x50]
    (push_r64_effect_step_data 0x100002f67 0x50 (by decide))
    (push_r64_effect_exact_data 0x100002f67 0x50 (by decide))

theorem pinned2f67 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2f67 wide).off (op2f67 wide).raw := by
  change Slice image 0x2f67 [0x50]
  exact sectionAt (by decide +kernel)

noncomputable def op2f68 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2f68 [0x41, 0x89, 0xD7]
    (mov_r32_r32_rex_effect_step 0x100002f68 0x41 0xd7 (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x100002f68 0x41 0xd7 (by decide) (by decide))

theorem pinned2f68 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2f68 wide).off (op2f68 wide).raw := by
  change Slice image 0x2f68 [0x41, 0x89, 0xD7]
  exact sectionAt (by decide +kernel)

noncomputable def op2f6b (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2f6b [0x49, 0x89, 0xF6]
    (mov_r64_r64_effect_step 0x100002f6b 0x49 0xf6 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100002f6b 0x49 0xf6 (by decide) (by decide))

theorem pinned2f6b (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2f6b wide).off (op2f6b wide).raw := by
  change Slice image 0x2f6b [0x49, 0x89, 0xF6]
  exact sectionAt (by decide +kernel)

noncomputable def op2f6e (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2f6e [0x48, 0x89, 0xFB]
    (mov_r64_r64_effect_step 0x100002f6e 0x48 0xfb (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100002f6e 0x48 0xfb (by decide) (by decide))

theorem pinned2f6e (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2f6e wide).off (op2f6e wide).raw := by
  change Slice image 0x2f6e [0x48, 0x89, 0xFB]
  exact sectionAt (by decide +kernel)

noncomputable def op2f71 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2f71 [0x48, 0x8D, 0x35, 0x46, 0x46, 0x02, 0x00]
    (lea_r64_effect_step 0x100002f71 0x48 (by decide) 6 (.rip 0x24646) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100002f71 0x48 (by decide) 6 (.rip 0x24646) (by decide) (by decide) (by decide))

theorem pinned2f71 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2f71 wide).off (op2f71 wide).raw := by
  change Slice image 0x2f71 [0x48, 0x8D, 0x35, 0x46, 0x46, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2f78 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2f78 [0xBA, 0x01, 0x00, 0x00, 0x00]
    (mov_r32_imm32_effect_step 0x100002f78 0xba (by decide) 0x1)
    (mov_r32_imm32_effect_exact 0x100002f78 0xba (by decide) 0x1)

theorem pinned2f78 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2f78 wide).off (op2f78 wide).raw := by
  change Slice image 0x2f78 [0xBA, 0x01, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2f7d [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2f7d [0xE8, 0x98, 0xFA, 0xFF, 0xFF]
    (call_rel32_effect_step_data 0x100002f7d 0xfffffa98 (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x100002f7d 0xfffffa98 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned2f7d [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2f7d wide).off (op2f7d wide).raw := by
  change Slice image 0x2f7d [0xE8, 0x98, 0xFA, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op2f82 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2f82 [0x85, 0xC0]
    (test_r32_r32_effect_step 0x100002f82 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x100002f82 0xc0 (by decide))

theorem pinned2f82 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2f82 wide).off (op2f82 wide).raw := by
  change Slice image 0x2f82 [0x85, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op2f84 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2f84 [0x0F, 0x84, 0xA5, 0x00, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100002f84)
      (jcc_rel32_effect_step 0x100002f84 4 0xa5) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100002f84)
      (jcc_rel32_effect_exact 0x100002f84 4 0xa5) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned2f84 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2f84 wide).off (op2f84 wide).raw := by
  change Slice image 0x2f84 [0x0F, 0x84, 0xA5, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2f8a (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2f8a [0x45, 0x85, 0xFF]
    (test_r32_r32_rex_effect_step 0x100002f8a 0x45 0xff (by decide) (by decide))
    (test_r32_r32_rex_effect_exact 0x100002f8a 0x45 0xff (by decide) (by decide))

theorem pinned2f8a (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2f8a wide).off (op2f8a wide).raw := by
  change Slice image 0x2f8a [0x45, 0x85, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op2f8d [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2f8d [0x0F, 0x84, 0x86, 0x00, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100002f8d)
      (jcc_rel32_effect_step 0x100002f8d 4 0x86) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100002f8d)
      (jcc_rel32_effect_exact 0x100002f8d 4 0x86) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned2f8d [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2f8d wide).off (op2f8d wide).raw := by
  change Slice image 0x2f8d [0x0F, 0x84, 0x86, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2f93 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2f93 [0x45, 0x89, 0xFC]
    (mov_r32_r32_rex_effect_step 0x100002f93 0x45 0xfc (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x100002f93 0x45 0xfc (by decide) (by decide))

theorem pinned2f93 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2f93 wide).off (op2f93 wide).raw := by
  change Slice image 0x2f93 [0x45, 0x89, 0xFC]
  exact sectionAt (by decide +kernel)

noncomputable def op2f96 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2f96 [0x45, 0x31, 0xFF]
    (xor_r32_r32_rex_effect_step 0x100002f96 0x45 0xff (by decide) (by decide))
    (xor_r32_r32_rex_effect_exact 0x100002f96 0x45 0xff (by decide) (by decide))

theorem pinned2f96 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2f96 wide).off (op2f96 wide).raw := by
  change Slice image 0x2f96 [0x45, 0x31, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op2f99 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2f99 [0x4C, 0x8D, 0x2D, 0x30, 0x62, 0x02, 0x00]
    (lea_r64_effect_step 0x100002f99 0x4c (by decide) 5 (.rip 0x26230) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100002f99 0x4c (by decide) 5 (.rip 0x26230) (by decide) (by decide) (by decide))

theorem pinned2f99 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2f99 wide).off (op2f99 wide).raw := by
  change Slice image 0x2f99 [0x4C, 0x8D, 0x2D, 0x30, 0x62, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2fa0 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2fa0 [0x43, 0x0F, 0xB6, 0x04, 0x3E]
    (movzx_r32_m8_rex_effect_step_data 0x100002fa0 0x43 (by decide) 0 (.sib 14 (some 15) 0 .none) (by decide) (by decide) (by decide))
    (movzx_r32_m8_rex_effect_exact_data 0x100002fa0 0x43 (by decide) 0 (.sib 14 (some 15) 0 .none) (by decide) (by decide) (by decide))

theorem pinned2fa0 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2fa0 wide).off (op2fa0 wide).raw := by
  change Slice image 0x2fa0 [0x43, 0x0F, 0xB6, 0x04, 0x3E]
  exact sectionAt (by decide +kernel)

noncomputable def op2fa5 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2fa5 [0x88, 0x45, 0xD7]
    (mov_m8_r8_effect_step_data 0x100002fa5 0 (by decide) (.base 5 (.d8 0xd7)) (by decide) (by decide) (by decide))
    (mov_m8_r8_effect_exact_data 0x100002fa5 0 (by decide) (.base 5 (.d8 0xd7)) (by decide) (by decide) (by decide))

theorem pinned2fa5 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2fa5 wide).off (op2fa5 wide).raw := by
  change Slice image 0x2fa5 [0x88, 0x45, 0xD7]
  exact sectionAt (by decide +kernel)

noncomputable def op2fa8 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2fa8 [0x48, 0x83, 0xF8, 0x1F]
    (cmp_r64_imm8_effect_step 0x100002fa8 0x48 0xf8 0x1f (by decide) (by decide) (by decide))
    (cmp_r64_imm8_effect_exact 0x100002fa8 0x48 0xf8 0x1f (by decide) (by decide) (by decide))

theorem pinned2fa8 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2fa8 wide).off (op2fa8 wide).raw := by
  change Slice image 0x2fa8 [0x48, 0x83, 0xF8, 0x1F]
  exact sectionAt (by decide +kernel)

noncomputable def op2fac [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2fac [0x77, 0x2B]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100002fac)
      (jcc_rel8_effect_step 0x100002fac 7 0x2b) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100002fac)
      (jcc_rel8_effect_exact 0x100002fac 7 0x2b) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned2fac [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2fac wide).off (op2fac wide).raw := by
  change Slice image 0x2fac [0x77, 0x2B]
  exact sectionAt (by decide +kernel)

noncomputable def op2fae [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2fae [0xC7, 0x45, 0xD1, 0x5C, 0x75, 0x30, 0x30]
    (mov_m32_imm32_effect_step_data 0x100002fae (.base 5 (.d8 0xd1)) (by decide) (by decide) (by decide) 0x3030755c)
    (mov_m32_imm32_effect_exact_data 0x100002fae (.base 5 (.d8 0xd1)) (by decide) (by decide) (by decide) 0x3030755c)

theorem pinned2fae [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2fae wide).off (op2fae wide).raw := by
  change Slice image 0x2fae [0xC7, 0x45, 0xD1, 0x5C, 0x75, 0x30, 0x30]
  exact sectionAt (by decide +kernel)

noncomputable def op2fb5 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2fb5 [0x89, 0xC1]
    (mov_r32_r32_effect_step 0x100002fb5 0xc1 (by decide))
    (mov_r32_r32_effect_exact 0x100002fb5 0xc1 (by decide))

theorem pinned2fb5 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2fb5 wide).off (op2fb5 wide).raw := by
  change Slice image 0x2fb5 [0x89, 0xC1]
  exact sectionAt (by decide +kernel)

noncomputable def op2fb7 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2fb7 [0xC1, 0xE9, 0x04]
    (shr_r32_imm8_effect_step 0x100002fb7 0xe9 0x4 (by decide) (by decide))
    (shr_r32_imm8_effect_exact 0x100002fb7 0xe9 0x4 (by decide) (by decide))

theorem pinned2fb7 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2fb7 wide).off (op2fb7 wide).raw := by
  change Slice image 0x2fb7 [0xC1, 0xE9, 0x04]
  exact sectionAt (by decide +kernel)

noncomputable def op2fba [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2fba [0x42, 0x8A, 0x0C, 0x29]
    (mov_r8_m8_rex_effect_step_data 0x100002fba 0x42 (by decide) 1 (.sib 1 (some 13) 0 .none) (by decide) (by decide) (by decide))
    (mov_r8_m8_rex_effect_exact_data 0x100002fba 0x42 (by decide) 1 (.sib 1 (some 13) 0 .none) (by decide) (by decide) (by decide))

theorem pinned2fba [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2fba wide).off (op2fba wide).raw := by
  change Slice image 0x2fba [0x42, 0x8A, 0x0C, 0x29]
  exact sectionAt (by decide +kernel)

noncomputable def op2fbe [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2fbe [0x88, 0x4D, 0xD5]
    (mov_m8_r8_effect_step_data 0x100002fbe 1 (by decide) (.base 5 (.d8 0xd5)) (by decide) (by decide) (by decide))
    (mov_m8_r8_effect_exact_data 0x100002fbe 1 (by decide) (.base 5 (.d8 0xd5)) (by decide) (by decide) (by decide))

theorem pinned2fbe [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2fbe wide).off (op2fbe wide).raw := by
  change Slice image 0x2fbe [0x88, 0x4D, 0xD5]
  exact sectionAt (by decide +kernel)

noncomputable def op2fc1 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2fc1 [0x83, 0xE0, 0x0F]
    (and_r32_imm8_effect_step 0x100002fc1 0xe0 0xf (by decide) (by decide))
    (and_r32_imm8_effect_exact 0x100002fc1 0xe0 0xf (by decide) (by decide))

theorem pinned2fc1 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2fc1 wide).off (op2fc1 wide).raw := by
  change Slice image 0x2fc1 [0x83, 0xE0, 0x0F]
  exact sectionAt (by decide +kernel)

noncomputable def op2fc4 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2fc4 [0x42, 0x8A, 0x04, 0x28]
    (mov_r8_m8_rex_effect_step_data 0x100002fc4 0x42 (by decide) 0 (.sib 0 (some 13) 0 .none) (by decide) (by decide) (by decide))
    (mov_r8_m8_rex_effect_exact_data 0x100002fc4 0x42 (by decide) 0 (.sib 0 (some 13) 0 .none) (by decide) (by decide) (by decide))

theorem pinned2fc4 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2fc4 wide).off (op2fc4 wide).raw := by
  change Slice image 0x2fc4 [0x42, 0x8A, 0x04, 0x28]
  exact sectionAt (by decide +kernel)

noncomputable def op2fc8 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2fc8 [0x88, 0x45, 0xD6]
    (mov_m8_r8_effect_step_data 0x100002fc8 0 (by decide) (.base 5 (.d8 0xd6)) (by decide) (by decide) (by decide))
    (mov_m8_r8_effect_exact_data 0x100002fc8 0 (by decide) (.base 5 (.d8 0xd6)) (by decide) (by decide) (by decide))

theorem pinned2fc8 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2fc8 wide).off (op2fc8 wide).raw := by
  change Slice image 0x2fc8 [0x88, 0x45, 0xD6]
  exact sectionAt (by decide +kernel)

noncomputable def op2fcb (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2fcb [0x48, 0x89, 0xDF]
    (mov_r64_r64_effect_step 0x100002fcb 0x48 0xdf (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100002fcb 0x48 0xdf (by decide) (by decide))

theorem pinned2fcb (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2fcb wide).off (op2fcb wide).raw := by
  change Slice image 0x2fcb [0x48, 0x89, 0xDF]
  exact sectionAt (by decide +kernel)

noncomputable def op2fce (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2fce [0x48, 0x8D, 0x75, 0xD1]
    (lea_r64_effect_step 0x100002fce 0x48 (by decide) 6 (.base 5 (.d8 0xd1)) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100002fce 0x48 (by decide) 6 (.base 5 (.d8 0xd1)) (by decide) (by decide) (by decide))

theorem pinned2fce (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2fce wide).off (op2fce wide).raw := by
  change Slice image 0x2fce [0x48, 0x8D, 0x75, 0xD1]
  exact sectionAt (by decide +kernel)

noncomputable def op2fd2 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2fd2 [0xBA, 0x06, 0x00, 0x00, 0x00]
    (mov_r32_imm32_effect_step 0x100002fd2 0xba (by decide) 0x6)
    (mov_r32_imm32_effect_exact 0x100002fd2 0xba (by decide) 0x6)

theorem pinned2fd2 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2fd2 wide).off (op2fd2 wide).raw := by
  change Slice image 0x2fd2 [0xBA, 0x06, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2fd7 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2fd7 [0xEB, 0x2F]
    (jmp_rel8_effect_step_data 0x100002fd7 0x2f (Nat.lt_of_lt_of_le (by decide) wide))
    (jmp_rel8_effect_exact_data 0x100002fd7 0x2f (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned2fd7 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2fd7 wide).off (op2fd7 wide).raw := by
  change Slice image 0x2fd7 [0xEB, 0x2F]
  exact sectionAt (by decide +kernel)

noncomputable def op2fd9 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2fd9 [0x48, 0x83, 0xF8, 0x5C]
    (cmp_r64_imm8_effect_step 0x100002fd9 0x48 0xf8 0x5c (by decide) (by decide) (by decide))
    (cmp_r64_imm8_effect_exact 0x100002fd9 0x48 0xf8 0x5c (by decide) (by decide) (by decide))

theorem pinned2fd9 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2fd9 wide).off (op2fd9 wide).raw := by
  change Slice image 0x2fd9 [0x48, 0x83, 0xF8, 0x5C]
  exact sectionAt (by decide +kernel)

noncomputable def op2fdd [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2fdd [0x74, 0x05]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100002fdd)
      (jcc_rel8_effect_step 0x100002fdd 4 0x5) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100002fdd)
      (jcc_rel8_effect_exact 0x100002fdd 4 0x5) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned2fdd [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2fdd wide).off (op2fdd wide).raw := by
  change Slice image 0x2fdd [0x74, 0x05]
  exact sectionAt (by decide +kernel)

noncomputable def op2fdf (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2fdf [0x83, 0xF8, 0x22]
    (cmp_r32_imm8_effect_step 0x100002fdf 0xf8 0x22 (by decide) (by decide))
    (cmp_r32_imm8_effect_exact 0x100002fdf 0xf8 0x22 (by decide) (by decide))

theorem pinned2fdf (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2fdf wide).off (op2fdf wide).raw := by
  change Slice image 0x2fdf [0x83, 0xF8, 0x22]
  exact sectionAt (by decide +kernel)

noncomputable def op2fe2 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2fe2 [0x75, 0x18]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100002fe2)
      (jcc_rel8_effect_step 0x100002fe2 5 0x18) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100002fe2)
      (jcc_rel8_effect_exact 0x100002fe2 5 0x18) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned2fe2 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2fe2 wide).off (op2fe2 wide).raw := by
  change Slice image 0x2fe2 [0x75, 0x18]
  exact sectionAt (by decide +kernel)

noncomputable def op2fe4 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2fe4 [0x48, 0x89, 0xDF]
    (mov_r64_r64_effect_step 0x100002fe4 0x48 0xdf (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100002fe4 0x48 0xdf (by decide) (by decide))

theorem pinned2fe4 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2fe4 wide).off (op2fe4 wide).raw := by
  change Slice image 0x2fe4 [0x48, 0x89, 0xDF]
  exact sectionAt (by decide +kernel)

noncomputable def op2fe7 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2fe7 [0x48, 0x8D, 0x35, 0x22, 0x42, 0x02, 0x00]
    (lea_r64_effect_step 0x100002fe7 0x48 (by decide) 6 (.rip 0x24222) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100002fe7 0x48 (by decide) 6 (.rip 0x24222) (by decide) (by decide) (by decide))

theorem pinned2fe7 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2fe7 wide).off (op2fe7 wide).raw := by
  change Slice image 0x2fe7 [0x48, 0x8D, 0x35, 0x22, 0x42, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2fee (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2fee [0xBA, 0x01, 0x00, 0x00, 0x00]
    (mov_r32_imm32_effect_step 0x100002fee 0xba (by decide) 0x1)
    (mov_r32_imm32_effect_exact 0x100002fee 0xba (by decide) 0x1)

theorem pinned2fee (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2fee wide).off (op2fee wide).raw := by
  change Slice image 0x2fee [0xBA, 0x01, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op2ff3 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2ff3 [0xE8, 0x22, 0xFA, 0xFF, 0xFF]
    (call_rel32_effect_step_data 0x100002ff3 0xfffffa22 (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x100002ff3 0xfffffa22 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned2ff3 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2ff3 wide).off (op2ff3 wide).raw := by
  change Slice image 0x2ff3 [0xE8, 0x22, 0xFA, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op2ff8 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2ff8 [0x85, 0xC0]
    (test_r32_r32_effect_step 0x100002ff8 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x100002ff8 0xc0 (by decide))

theorem pinned2ff8 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2ff8 wide).off (op2ff8 wide).raw := by
  change Slice image 0x2ff8 [0x85, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op2ffa [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2ffa [0x74, 0x33]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100002ffa)
      (jcc_rel8_effect_step 0x100002ffa 4 0x33) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100002ffa)
      (jcc_rel8_effect_exact 0x100002ffa 4 0x33) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned2ffa [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2ffa wide).off (op2ffa wide).raw := by
  change Slice image 0x2ffa [0x74, 0x33]
  exact sectionAt (by decide +kernel)

noncomputable def op2ffc (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2ffc [0x48, 0x89, 0xDF]
    (mov_r64_r64_effect_step 0x100002ffc 0x48 0xdf (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100002ffc 0x48 0xdf (by decide) (by decide))

theorem pinned2ffc (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2ffc wide).off (op2ffc wide).raw := by
  change Slice image 0x2ffc [0x48, 0x89, 0xDF]
  exact sectionAt (by decide +kernel)

noncomputable def op2fff (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x2fff [0x48, 0x8D, 0x75, 0xD7]
    (lea_r64_effect_step 0x100002fff 0x48 (by decide) 6 (.base 5 (.d8 0xd7)) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100002fff 0x48 (by decide) 6 (.base 5 (.d8 0xd7)) (by decide) (by decide) (by decide))

theorem pinned2fff (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op2fff wide).off (op2fff wide).raw := by
  change Slice image 0x2fff [0x48, 0x8D, 0x75, 0xD7]
  exact sectionAt (by decide +kernel)

noncomputable def op3003 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x3003 [0xBA, 0x01, 0x00, 0x00, 0x00]
    (mov_r32_imm32_effect_step 0x100003003 0xba (by decide) 0x1)
    (mov_r32_imm32_effect_exact 0x100003003 0xba (by decide) 0x1)

theorem pinned3003 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op3003 wide).off (op3003 wide).raw := by
  change Slice image 0x3003 [0xBA, 0x01, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op3008 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x3008 [0xE8, 0x0D, 0xFA, 0xFF, 0xFF]
    (call_rel32_effect_step_data 0x100003008 0xfffffa0d (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x100003008 0xfffffa0d (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned3008 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op3008 wide).off (op3008 wide).raw := by
  change Slice image 0x3008 [0xE8, 0x0D, 0xFA, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op300d (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x300d [0x85, 0xC0]
    (test_r32_r32_effect_step 0x10000300d 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x10000300d 0xc0 (by decide))

theorem pinned300d (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op300d wide).off (op300d wide).raw := by
  change Slice image 0x300d [0x85, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op300f [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x300f [0x74, 0x1E]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000300f)
      (jcc_rel8_effect_step 0x10000300f 4 0x1e) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000300f)
      (jcc_rel8_effect_exact 0x10000300f 4 0x1e) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned300f [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op300f wide).off (op300f wide).raw := by
  change Slice image 0x300f [0x74, 0x1E]
  exact sectionAt (by decide +kernel)

noncomputable def op3011 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x3011 [0x49, 0xFF, 0xC7]
    (inc_r64_effect_step 0x100003011 0x49 0xc7 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x100003011 0x49 0xc7 (by decide) (by decide) (by decide))

theorem pinned3011 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op3011 wide).off (op3011 wide).raw := by
  change Slice image 0x3011 [0x49, 0xFF, 0xC7]
  exact sectionAt (by decide +kernel)

noncomputable def op3014 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x3014 [0x4D, 0x39, 0xFC]
    (cmp_r64_r64_effect_step 0x100003014 0x4d 0xfc (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x100003014 0x4d 0xfc (by decide) (by decide))

theorem pinned3014 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op3014 wide).off (op3014 wide).raw := by
  change Slice image 0x3014 [0x4D, 0x39, 0xFC]
  exact sectionAt (by decide +kernel)

noncomputable def op3017 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x3017 [0x75, 0x87]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100003017)
      (jcc_rel8_effect_step 0x100003017 5 0x87) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100003017)
      (jcc_rel8_effect_exact 0x100003017 5 0x87) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned3017 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op3017 wide).off (op3017 wide).raw := by
  change Slice image 0x3017 [0x75, 0x87]
  exact sectionAt (by decide +kernel)

noncomputable def op3019 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x3019 [0x48, 0x8D, 0x35, 0x9E, 0x45, 0x02, 0x00]
    (lea_r64_effect_step 0x100003019 0x48 (by decide) 6 (.rip 0x2459e) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100003019 0x48 (by decide) 6 (.rip 0x2459e) (by decide) (by decide) (by decide))

theorem pinned3019 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op3019 wide).off (op3019 wide).raw := by
  change Slice image 0x3019 [0x48, 0x8D, 0x35, 0x9E, 0x45, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op3020 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x3020 [0x48, 0x89, 0xDF]
    (mov_r64_r64_effect_step 0x100003020 0x48 0xdf (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100003020 0x48 0xdf (by decide) (by decide))

theorem pinned3020 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op3020 wide).off (op3020 wide).raw := by
  change Slice image 0x3020 [0x48, 0x89, 0xDF]
  exact sectionAt (by decide +kernel)

noncomputable def op3023 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x3023 [0xBA, 0x01, 0x00, 0x00, 0x00]
    (mov_r32_imm32_effect_step 0x100003023 0xba (by decide) 0x1)
    (mov_r32_imm32_effect_exact 0x100003023 0xba (by decide) 0x1)

theorem pinned3023 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op3023 wide).off (op3023 wide).raw := by
  change Slice image 0x3023 [0xBA, 0x01, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op3028 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x3028 [0xE8, 0xED, 0xF9, 0xFF, 0xFF]
    (call_rel32_effect_step_data 0x100003028 0xfffff9ed (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x100003028 0xfffff9ed (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned3028 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op3028 wide).off (op3028 wide).raw := by
  change Slice image 0x3028 [0xE8, 0xED, 0xF9, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op302d [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x302d [0xEB, 0x02]
    (jmp_rel8_effect_step_data 0x10000302d 0x2 (Nat.lt_of_lt_of_le (by decide) wide))
    (jmp_rel8_effect_exact_data 0x10000302d 0x2 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned302d [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op302d wide).off (op302d wide).raw := by
  change Slice image 0x302d [0xEB, 0x02]
  exact sectionAt (by decide +kernel)

noncomputable def op302f (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x302f [0x31, 0xC0]
    (xor_r32_r32_effect_step 0x10000302f 0xc0 (by decide))
    (xor_r32_r32_effect_exact 0x10000302f 0xc0 (by decide))

theorem pinned302f (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op302f wide).off (op302f wide).raw := by
  change Slice image 0x302f [0x31, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op3031 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x3031 [0x48, 0x83, 0xC4, 0x08]
    (add_r64_imm8_effect_step 0x100003031 0x48 0xc4 0x8 (by decide) (by decide) (by decide))
    (add_r64_imm8_effect_exact 0x100003031 0x48 0xc4 0x8 (by decide) (by decide) (by decide))

theorem pinned3031 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op3031 wide).off (op3031 wide).raw := by
  change Slice image 0x3031 [0x48, 0x83, 0xC4, 0x08]
  exact sectionAt (by decide +kernel)

noncomputable def op3035 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x3035 [0x5B]
    (pop_r64_effect_step_data 0x100003035 0x5b (by decide) (by decide))
    (pop_r64_effect_exact_data 0x100003035 0x5b (by decide))

theorem pinned3035 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op3035 wide).off (op3035 wide).raw := by
  change Slice image 0x3035 [0x5B]
  exact sectionAt (by decide +kernel)

noncomputable def op3036 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x3036 [0x41, 0x5C]
    (pop_r64_rex_effect_step_data 0x100003036 0x41 0x5c (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x100003036 0x41 0x5c (by decide) (by decide))

theorem pinned3036 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op3036 wide).off (op3036 wide).raw := by
  change Slice image 0x3036 [0x41, 0x5C]
  exact sectionAt (by decide +kernel)

noncomputable def op3038 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x3038 [0x41, 0x5D]
    (pop_r64_rex_effect_step_data 0x100003038 0x41 0x5d (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x100003038 0x41 0x5d (by decide) (by decide))

theorem pinned3038 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op3038 wide).off (op3038 wide).raw := by
  change Slice image 0x3038 [0x41, 0x5D]
  exact sectionAt (by decide +kernel)

noncomputable def op303a [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x303a [0x41, 0x5E]
    (pop_r64_rex_effect_step_data 0x10000303a 0x41 0x5e (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x10000303a 0x41 0x5e (by decide) (by decide))

theorem pinned303a [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op303a wide).off (op303a wide).raw := by
  change Slice image 0x303a [0x41, 0x5E]
  exact sectionAt (by decide +kernel)

noncomputable def op303c [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x303c [0x41, 0x5F]
    (pop_r64_rex_effect_step_data 0x10000303c 0x41 0x5f (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x10000303c 0x41 0x5f (by decide) (by decide))

theorem pinned303c [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op303c wide).off (op303c wide).raw := by
  change Slice image 0x303c [0x41, 0x5F]
  exact sectionAt (by decide +kernel)

noncomputable def op303e [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x303e [0x5D]
    (pop_r64_effect_step_data 0x10000303e 0x5d (by decide) (by decide))
    (pop_r64_effect_exact_data 0x10000303e 0x5d (by decide))

theorem pinned303e [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op303e wide).off (op303e wide).raw := by
  change Slice image 0x303e [0x5D]
  exact sectionAt (by decide +kernel)

noncomputable def op303f [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x303f [0xC3]
    (ret_effect_step_data 0x10000303f)
    (ret_effect_exact_data 0x10000303f)

theorem pinned303f [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op303f wide).off (op303f wide).raw := by
  change Slice image 0x303f [0xC3]
  exact sectionAt (by decide +kernel)

end JobChannel.HTTPS.Agent.ServiceElf.Ops
