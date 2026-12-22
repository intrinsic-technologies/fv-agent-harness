import Harness.Proofs.ServiceElfSteps
import X86Proofs.Instructions.Add.Generated.Imm8.Triple
import X86Proofs.Instructions.Add.Generated.MR.Triple
import X86Proofs.Instructions.Add.Generated.RM.Triple
import X86Proofs.Instructions.Add.Generated.RR.Triple
import X86Proofs.Instructions.And.Generated.Imm8.Triple
import X86Proofs.Instructions.And.Generated.R8Imm8.Triple
import X86Proofs.Instructions.Branch.Triple
import X86Proofs.Instructions.Bswap.Generated.R.Triple
import X86Proofs.Instructions.Call.Triple
import X86Proofs.Instructions.Cmov.Generated.RR.Triple
import X86Proofs.Instructions.Cmp.Generated.AccImm32.Triple
import X86Proofs.Instructions.Cmp.Generated.Imm32.Triple
import X86Proofs.Instructions.Cmp.Generated.Imm8.Triple
import X86Proofs.Instructions.Cmp.Generated.M8Imm8.Triple
import X86Proofs.Instructions.Cmp.Generated.MImm8.Triple
import X86Proofs.Instructions.Cmp.Generated.R8Imm8.Triple
import X86Proofs.Instructions.Cmp.Generated.RM.Triple
import X86Proofs.Instructions.Cmp.Generated.RR.Triple
import X86Proofs.Instructions.Inc.Generated.M.Triple
import X86Proofs.Instructions.Inc.Generated.R.Triple
import X86Proofs.Instructions.Lea.Generated.RM.Triple
import X86Proofs.Instructions.Lea.Triple
import X86Proofs.Instructions.Mov.Generated.M8R8.Triple
import X86Proofs.Instructions.Mov.Generated.MImm32C7.Triple
import X86Proofs.Instructions.Mov.Generated.MR.Triple
import X86Proofs.Instructions.Mov.Generated.R8Imm8.Triple
import X86Proofs.Instructions.Mov.Generated.R8M8.Triple
import X86Proofs.Instructions.Mov.Generated.RM.Triple
import X86Proofs.Instructions.Mov.Triple
import X86Proofs.Instructions.MovLoad.Triple
import X86Proofs.Instructions.MovStore.Triple
import X86Proofs.Instructions.Movzx.Generated.RM16.Triple
import X86Proofs.Instructions.Movzx.Generated.RM8.Triple
import X86Proofs.Instructions.Movzx.Generated.RR16.Triple
import X86Proofs.Instructions.Movzx.Generated.RR8.Triple
import X86Proofs.Instructions.Not.Generated.R.Triple
import X86Proofs.Instructions.Pop.Triple
import X86Proofs.Instructions.Push.Triple
import X86Proofs.Instructions.Rol.Generated.R.Triple
import X86Proofs.Instructions.Shl.Generated.R.Triple
import X86Proofs.Instructions.Shr.Generated.R.Triple
import X86Proofs.Instructions.Sub.Generated.Imm8.Triple
import X86Proofs.Instructions.Sub.Generated.RR.Triple
import X86Proofs.Instructions.Test.Generated.M8Imm8.Triple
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

noncomputable def op75d [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x75d [0x55]
    (push_r64_effect_step_data 0x10000075d 0x55 (by decide))
    (push_r64_effect_exact_data 0x10000075d 0x55 (by decide))

theorem pinned75d [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op75d wide).off (op75d wide).raw := by
  change Slice image 0x75d [0x55]
  exact sectionAt (by decide +kernel)

noncomputable def op75e (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x75e [0x48, 0x89, 0xE5]
    (mov_r64_r64_effect_step 0x10000075e 0x48 0xe5 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x10000075e 0x48 0xe5 (by decide) (by decide))

theorem pinned75e (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op75e wide).off (op75e wide).raw := by
  change Slice image 0x75e [0x48, 0x89, 0xE5]
  exact sectionAt (by decide +kernel)

noncomputable def op761 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x761 [0x41, 0x57]
    (push_r64_rex_effect_step_data 0x100000761 0x41 0x57 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x100000761 0x41 0x57 (by decide) (by decide))

theorem pinned761 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op761 wide).off (op761 wide).raw := by
  change Slice image 0x761 [0x41, 0x57]
  exact sectionAt (by decide +kernel)

noncomputable def op763 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x763 [0x41, 0x56]
    (push_r64_rex_effect_step_data 0x100000763 0x41 0x56 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x100000763 0x41 0x56 (by decide) (by decide))

theorem pinned763 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op763 wide).off (op763 wide).raw := by
  change Slice image 0x763 [0x41, 0x56]
  exact sectionAt (by decide +kernel)

noncomputable def op765 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x765 [0x41, 0x55]
    (push_r64_rex_effect_step_data 0x100000765 0x41 0x55 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x100000765 0x41 0x55 (by decide) (by decide))

theorem pinned765 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op765 wide).off (op765 wide).raw := by
  change Slice image 0x765 [0x41, 0x55]
  exact sectionAt (by decide +kernel)

noncomputable def op767 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x767 [0x41, 0x54]
    (push_r64_rex_effect_step_data 0x100000767 0x41 0x54 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x100000767 0x41 0x54 (by decide) (by decide))

theorem pinned767 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op767 wide).off (op767 wide).raw := by
  change Slice image 0x767 [0x41, 0x54]
  exact sectionAt (by decide +kernel)

noncomputable def op769 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x769 [0x53]
    (push_r64_effect_step_data 0x100000769 0x53 (by decide))
    (push_r64_effect_exact_data 0x100000769 0x53 (by decide))

theorem pinned769 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op769 wide).off (op769 wide).raw := by
  change Slice image 0x769 [0x53]
  exact sectionAt (by decide +kernel)

noncomputable def op76a (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x76a [0x48, 0x83, 0xEC, 0x18]
    (sub_r64_imm8_effect_step 0x10000076a 0x48 0xec 0x18 (by decide) (by decide) (by decide))
    (sub_r64_imm8_effect_exact 0x10000076a 0x48 0xec 0x18 (by decide) (by decide) (by decide))

theorem pinned76a (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op76a wide).off (op76a wide).raw := by
  change Slice image 0x76a [0x48, 0x83, 0xEC, 0x18]
  exact sectionAt (by decide +kernel)

noncomputable def op76e [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x76e [0xE8, 0x37, 0x0B, 0x00, 0x00]
    (call_rel32_effect_step_data 0x10000076e 0xb37 (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x10000076e 0xb37 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned76e [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op76e wide).off (op76e wide).raw := by
  change Slice image 0x76e [0xE8, 0x37, 0x0B, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op773 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x773 [0x85, 0xC0]
    (test_r32_r32_effect_step 0x100000773 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x100000773 0xc0 (by decide))

theorem pinned773 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op773 wide).off (op773 wide).raw := by
  change Slice image 0x773 [0x85, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op775 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x775 [0x0F, 0x84, 0x7F, 0x03, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000775)
      (jcc_rel32_effect_step 0x100000775 4 0x37f) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000775)
      (jcc_rel32_effect_exact 0x100000775 4 0x37f) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned775 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op775 wide).off (op775 wide).raw := by
  change Slice image 0x775 [0x0F, 0x84, 0x7F, 0x03, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op77b (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x77b [0x45, 0x31, 0xF6]
    (xor_r32_r32_rex_effect_step 0x10000077b 0x45 0xf6 (by decide) (by decide))
    (xor_r32_r32_rex_effect_exact 0x10000077b 0x45 0xf6 (by decide) (by decide))

theorem pinned77b (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op77b wide).off (op77b wide).raw := by
  change Slice image 0x77b [0x45, 0x31, 0xF6]
  exact sectionAt (by decide +kernel)

noncomputable def op77e (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x77e [0x48, 0x8D, 0x1D, 0x8B, 0xF1, 0x05, 0x00]
    (lea_r64_effect_step 0x10000077e 0x48 (by decide) 3 (.rip 0x5f18b) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x10000077e 0x48 (by decide) 3 (.rip 0x5f18b) (by decide) (by decide) (by decide))

theorem pinned77e (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op77e wide).off (op77e wide).raw := by
  change Slice image 0x77e [0x48, 0x8D, 0x1D, 0x8B, 0xF1, 0x05, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op785 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x785 [0xBF, 0x23, 0x00, 0x00, 0x00]
    (mov_r32_imm32_effect_step 0x100000785 0xbf (by decide) 0x23)
    (mov_r32_imm32_effect_exact 0x100000785 0xbf (by decide) 0x23)

theorem pinned785 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op785 wide).off (op785 wide).raw := by
  change Slice image 0x785 [0xBF, 0x23, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op78a (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x78a [0xBA, 0x00, 0x08, 0x00, 0x00]
    (mov_r32_imm32_effect_step 0x10000078a 0xba (by decide) 0x800)
    (mov_r32_imm32_effect_exact 0x10000078a 0xba (by decide) 0x800)

theorem pinned78a (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op78a wide).off (op78a wide).raw := by
  change Slice image 0x78a [0xBA, 0x00, 0x08, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op78f (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x78f [0x48, 0x89, 0xDE]
    (mov_r64_r64_effect_step 0x10000078f 0x48 0xde (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x10000078f 0x48 0xde (by decide) (by decide))

theorem pinned78f (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op78f wide).off (op78f wide).raw := by
  change Slice image 0x78f [0x48, 0x89, 0xDE]
  exact sectionAt (by decide +kernel)

noncomputable def op792 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x792 [0xE8, 0x4F, 0x07, 0x00, 0x00]
    (call_rel32_effect_step_data 0x100000792 0x74f (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x100000792 0x74f (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned792 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op792 wide).off (op792 wide).raw := by
  change Slice image 0x792 [0xE8, 0x4F, 0x07, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op797 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x797 [0x48, 0x83, 0xF8, 0xF5]
    (cmp_r64_imm8_effect_step 0x100000797 0x48 0xf8 0xf5 (by decide) (by decide) (by decide))
    (cmp_r64_imm8_effect_exact 0x100000797 0x48 0xf8 0xf5 (by decide) (by decide) (by decide))

theorem pinned797 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op797 wide).off (op797 wide).raw := by
  change Slice image 0x797 [0x48, 0x83, 0xF8, 0xF5]
  exact sectionAt (by decide +kernel)

noncomputable def op79b [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x79b [0x0F, 0x84, 0x18, 0x03, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000079b)
      (jcc_rel32_effect_step 0x10000079b 4 0x318) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000079b)
      (jcc_rel32_effect_exact 0x10000079b 4 0x318) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned79b [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op79b wide).off (op79b wide).raw := by
  change Slice image 0x79b [0x0F, 0x84, 0x18, 0x03, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op7a1 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x7a1 [0x48, 0x85, 0xC0]
    (test_r64_r64_effect_step 0x1000007a1 0x48 0xc0 (by decide) (by decide))
    (test_r64_r64_effect_exact 0x1000007a1 0x48 0xc0 (by decide) (by decide))

theorem pinned7a1 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op7a1 wide).off (op7a1 wide).raw := by
  change Slice image 0x7a1 [0x48, 0x85, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op7a4 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x7a4 [0x0F, 0x84, 0x0F, 0x03, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000007a4)
      (jcc_rel32_effect_step 0x1000007a4 4 0x30f) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000007a4)
      (jcc_rel32_effect_exact 0x1000007a4 4 0x30f) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned7a4 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op7a4 wide).off (op7a4 wide).raw := by
  change Slice image 0x7a4 [0x0F, 0x84, 0x0F, 0x03, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op7aa [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x7aa [0x0F, 0x88, 0x53, 0x03, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000007aa)
      (jcc_rel32_effect_step 0x1000007aa 8 0x353) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000007aa)
      (jcc_rel32_effect_exact 0x1000007aa 8 0x353) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned7aa [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op7aa wide).off (op7aa wide).raw := by
  change Slice image 0x7aa [0x0F, 0x88, 0x53, 0x03, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op7b0 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x7b0 [0x48, 0xFF, 0x05, 0x29, 0xEB, 0x02, 0x00]
    (inc_m64_effect_step_data 0x1000007b0 0x48 (by decide) (.rip 0x2eb29) (by decide) (by decide) (by decide))
    (inc_m64_effect_exact_data 0x1000007b0 0x48 (by decide) (.rip 0x2eb29) (by decide) (by decide) (by decide))

theorem pinned7b0 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op7b0 wide).off (op7b0 wide).raw := by
  change Slice image 0x7b0 [0x48, 0xFF, 0x05, 0x29, 0xEB, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op7b7 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x7b7 [0x48, 0x83, 0xF8, 0x36]
    (cmp_r64_imm8_effect_step 0x1000007b7 0x48 0xf8 0x36 (by decide) (by decide) (by decide))
    (cmp_r64_imm8_effect_exact 0x1000007b7 0x48 0xf8 0x36 (by decide) (by decide) (by decide))

theorem pinned7b7 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op7b7 wide).off (op7b7 wide).raw := by
  change Slice image 0x7b7 [0x48, 0x83, 0xF8, 0x36]
  exact sectionAt (by decide +kernel)

noncomputable def op7bb [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x7bb [0x0F, 0x82, 0xE9, 0x01, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000007bb)
      (jcc_rel32_effect_step 0x1000007bb 2 0x1e9) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000007bb)
      (jcc_rel32_effect_exact 0x1000007bb 2 0x1e9) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned7bb [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op7bb wide).off (op7bb wide).raw := by
  change Slice image 0x7bb [0x0F, 0x82, 0xE9, 0x01, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op7c1 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x7c1 [0x0F, 0xB7, 0x0D, 0x54, 0xF1, 0x05, 0x00]
    (movzx_r32_m16_effect_step_data 0x1000007c1 1 (.rip 0x5f154) (by decide) (by decide) (by decide))
    (movzx_r32_m16_effect_exact_data 0x1000007c1 1 (.rip 0x5f154) (by decide) (by decide) (by decide))

theorem pinned7c1 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op7c1 wide).off (op7c1 wide).raw := by
  change Slice image 0x7c1 [0x0F, 0xB7, 0x0D, 0x54, 0xF1, 0x05, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op7c8 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x7c8 [0x66, 0xC1, 0xC1, 0x08]
    (rol_r16_imm8_effect_step 0x1000007c8 0xc1 0x8 (by decide) (by decide))
    (rol_r16_imm8_effect_exact 0x1000007c8 0xc1 0x8 (by decide) (by decide))

theorem pinned7c8 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op7c8 wide).off (op7c8 wide).raw := by
  change Slice image 0x7c8 [0x66, 0xC1, 0xC1, 0x08]
  exact sectionAt (by decide +kernel)

noncomputable def op7cc (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x7cc [0x0F, 0xB7, 0xC9]
    (movzx_r32_r16_effect_step 0x1000007cc 0xc9 (by decide))
    (movzx_r32_r16_effect_exact 0x1000007cc 0xc9 (by decide))

theorem pinned7cc (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op7cc wide).off (op7cc wide).raw := by
  change Slice image 0x7cc [0x0F, 0xB7, 0xC9]
  exact sectionAt (by decide +kernel)

noncomputable def op7cf (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x7cf [0x81, 0xF9, 0x00, 0x08, 0x00, 0x00]
    (cmp_r32_imm32_effect_step 0x1000007cf 0xf9 0x800 (by decide) (by decide))
    (cmp_r32_imm32_effect_exact 0x1000007cf 0xf9 0x800 (by decide) (by decide))

theorem pinned7cf (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op7cf wide).off (op7cf wide).raw := by
  change Slice image 0x7cf [0x81, 0xF9, 0x00, 0x08, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op7d5 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x7d5 [0x0F, 0x85, 0xCF, 0x01, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000007d5)
      (jcc_rel32_effect_step 0x1000007d5 5 0x1cf) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000007d5)
      (jcc_rel32_effect_exact 0x1000007d5 5 0x1cf) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned7d5 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op7d5 wide).off (op7d5 wide).raw := by
  change Slice image 0x7d5 [0x0F, 0x85, 0xCF, 0x01, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op7db [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x7db [0x0F, 0xB6, 0x0D, 0x3C, 0xF1, 0x05, 0x00]
    (movzx_r32_m8_effect_step_data 0x1000007db 1 (.rip 0x5f13c) (by decide) (by decide) (by decide))
    (movzx_r32_m8_effect_exact_data 0x1000007db 1 (.rip 0x5f13c) (by decide) (by decide) (by decide))

theorem pinned7db [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op7db wide).off (op7db wide).raw := by
  change Slice image 0x7db [0x0F, 0xB6, 0x0D, 0x3C, 0xF1, 0x05, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op7e2 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x7e2 [0x89, 0xCA]
    (mov_r32_r32_effect_step 0x1000007e2 0xca (by decide))
    (mov_r32_r32_effect_exact 0x1000007e2 0xca (by decide))

theorem pinned7e2 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op7e2 wide).off (op7e2 wide).raw := by
  change Slice image 0x7e2 [0x89, 0xCA]
  exact sectionAt (by decide +kernel)

noncomputable def op7e4 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x7e4 [0x80, 0xE2, 0xF0]
    (and_r8_imm8_effect_step 0x1000007e4 0xe2 0xf0 (by decide) (by decide) (by decide))
    (and_r8_imm8_effect_exact 0x1000007e4 0xe2 0xf0 (by decide) (by decide) (by decide))

theorem pinned7e4 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op7e4 wide).off (op7e4 wide).raw := by
  change Slice image 0x7e4 [0x80, 0xE2, 0xF0]
  exact sectionAt (by decide +kernel)

noncomputable def op7e7 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x7e7 [0x80, 0xFA, 0x40]
    (cmp_r8_imm8_effect_step 0x1000007e7 0xfa 0x40 (by decide) (by decide) (by decide))
    (cmp_r8_imm8_effect_exact 0x1000007e7 0xfa 0x40 (by decide) (by decide) (by decide))

theorem pinned7e7 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op7e7 wide).off (op7e7 wide).raw := by
  change Slice image 0x7e7 [0x80, 0xFA, 0x40]
  exact sectionAt (by decide +kernel)

noncomputable def op7ea [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x7ea [0x0F, 0x85, 0xBA, 0x01, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000007ea)
      (jcc_rel32_effect_step 0x1000007ea 5 0x1ba) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000007ea)
      (jcc_rel32_effect_exact 0x1000007ea 5 0x1ba) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned7ea [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op7ea wide).off (op7ea wide).raw := by
  change Slice image 0x7ea [0x0F, 0x85, 0xBA, 0x01, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op7f0 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x7f0 [0x80, 0x3D, 0x30, 0xF1, 0x05, 0x00, 0x06]
    (cmp_m8_imm8_effect_step_data 0x1000007f0 (.rip 0x5f130) (by decide) (by decide) (by decide) 0x6)
    (cmp_m8_imm8_effect_exact_data 0x1000007f0 (.rip 0x5f130) (by decide) (by decide) (by decide) 0x6)

theorem pinned7f0 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op7f0 wide).off (op7f0 wide).raw := by
  change Slice image 0x7f0 [0x80, 0x3D, 0x30, 0xF1, 0x05, 0x00, 0x06]
  exact sectionAt (by decide +kernel)

noncomputable def op7f7 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x7f7 [0x0F, 0x85, 0xAD, 0x01, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000007f7)
      (jcc_rel32_effect_step 0x1000007f7 5 0x1ad) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000007f7)
      (jcc_rel32_effect_exact 0x1000007f7 5 0x1ad) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned7f7 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op7f7 wide).off (op7f7 wide).raw := by
  change Slice image 0x7f7 [0x0F, 0x85, 0xAD, 0x01, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op7fd [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x7fd [0x8B, 0x15, 0x27, 0xF1, 0x05, 0x00]
    (mov_r32_m32_low_effect_step_data 0x1000007fd 2 (.rip 0x5f127) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x1000007fd 2 (.rip 0x5f127) (by decide) (by decide) (by decide))

theorem pinned7fd [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op7fd wide).off (op7fd wide).raw := by
  change Slice image 0x7fd [0x8B, 0x15, 0x27, 0xF1, 0x05, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op803 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x803 [0x0F, 0xCA]
    (bswap_r32_effect_step 0x100000803 0xca (by decide))
    (bswap_r32_effect_exact 0x100000803 0xca (by decide))

theorem pinned803 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op803 wide).off (op803 wide).raw := by
  change Slice image 0x803 [0x0F, 0xCA]
  exact sectionAt (by decide +kernel)

noncomputable def op805 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x805 [0x3B, 0x15, 0x85, 0xEA, 0x02, 0x00]
    (cmp_r32_m32_effect_step_data 0x100000805 2 (.rip 0x2ea85) (by decide) (by decide) (by decide))
    (cmp_r32_m32_effect_exact_data 0x100000805 2 (.rip 0x2ea85) (by decide) (by decide) (by decide))

theorem pinned805 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op805 wide).off (op805 wide).raw := by
  change Slice image 0x805 [0x3B, 0x15, 0x85, 0xEA, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op80b [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x80b [0x0F, 0x85, 0x99, 0x01, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000080b)
      (jcc_rel32_effect_step 0x10000080b 5 0x199) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000080b)
      (jcc_rel32_effect_exact 0x10000080b 5 0x199) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned80b [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op80b wide).off (op80b wide).raw := by
  change Slice image 0x80b [0x0F, 0x85, 0x99, 0x01, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op811 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x811 [0x8B, 0x15, 0x17, 0xF1, 0x05, 0x00]
    (mov_r32_m32_low_effect_step_data 0x100000811 2 (.rip 0x5f117) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x100000811 2 (.rip 0x5f117) (by decide) (by decide) (by decide))

theorem pinned811 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op811 wide).off (op811 wide).raw := by
  change Slice image 0x811 [0x8B, 0x15, 0x17, 0xF1, 0x05, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op817 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x817 [0x0F, 0xCA]
    (bswap_r32_effect_step 0x100000817 0xca (by decide))
    (bswap_r32_effect_exact 0x100000817 0xca (by decide))

theorem pinned817 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op817 wide).off (op817 wide).raw := by
  change Slice image 0x817 [0x0F, 0xCA]
  exact sectionAt (by decide +kernel)

noncomputable def op819 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x819 [0x3B, 0x15, 0x6D, 0xEA, 0x02, 0x00]
    (cmp_r32_m32_effect_step_data 0x100000819 2 (.rip 0x2ea6d) (by decide) (by decide) (by decide))
    (cmp_r32_m32_effect_exact_data 0x100000819 2 (.rip 0x2ea6d) (by decide) (by decide) (by decide))

theorem pinned819 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op819 wide).off (op819 wide).raw := by
  change Slice image 0x819 [0x3B, 0x15, 0x6D, 0xEA, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op81f [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x81f [0x0F, 0x85, 0x85, 0x01, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000081f)
      (jcc_rel32_effect_step 0x10000081f 5 0x185) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000081f)
      (jcc_rel32_effect_exact 0x10000081f 5 0x185) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned81f [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op81f wide).off (op81f wide).raw := by
  change Slice image 0x81f [0x0F, 0x85, 0x85, 0x01, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op825 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x825 [0xC1, 0xE1, 0x02]
    (shl_r32_imm8_effect_step 0x100000825 0xe1 0x2 (by decide) (by decide))
    (shl_r32_imm8_effect_exact 0x100000825 0xe1 0x2 (by decide) (by decide))

theorem pinned825 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op825 wide).off (op825 wide).raw := by
  change Slice image 0x825 [0xC1, 0xE1, 0x02]
  exact sectionAt (by decide +kernel)

noncomputable def op828 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x828 [0x83, 0xE1, 0x3C]
    (and_r32_imm8_effect_step 0x100000828 0xe1 0x3c (by decide) (by decide))
    (and_r32_imm8_effect_exact 0x100000828 0xe1 0x3c (by decide) (by decide))

theorem pinned828 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op828 wide).off (op828 wide).raw := by
  change Slice image 0x828 [0x83, 0xE1, 0x3C]
  exact sectionAt (by decide +kernel)

noncomputable def op82b (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x82b [0x80, 0xF9, 0x14]
    (cmp_r8_imm8_effect_step 0x10000082b 0xf9 0x14 (by decide) (by decide) (by decide))
    (cmp_r8_imm8_effect_exact 0x10000082b 0xf9 0x14 (by decide) (by decide) (by decide))

theorem pinned82b (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op82b wide).off (op82b wide).raw := by
  change Slice image 0x82b [0x80, 0xF9, 0x14]
  exact sectionAt (by decide +kernel)

noncomputable def op82e [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x82e [0x0F, 0x82, 0x76, 0x01, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000082e)
      (jcc_rel32_effect_step 0x10000082e 2 0x176) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000082e)
      (jcc_rel32_effect_exact 0x10000082e 2 0x176) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned82e [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op82e wide).off (op82e wide).raw := by
  change Slice image 0x82e [0x0F, 0x82, 0x76, 0x01, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op834 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x834 [0x0F, 0xB7, 0x15, 0xE5, 0xF0, 0x05, 0x00]
    (movzx_r32_m16_effect_step_data 0x100000834 2 (.rip 0x5f0e5) (by decide) (by decide) (by decide))
    (movzx_r32_m16_effect_exact_data 0x100000834 2 (.rip 0x5f0e5) (by decide) (by decide) (by decide))

theorem pinned834 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op834 wide).off (op834 wide).raw := by
  change Slice image 0x834 [0x0F, 0xB7, 0x15, 0xE5, 0xF0, 0x05, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op83b (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x83b [0x66, 0xC1, 0xC2, 0x08]
    (rol_r16_imm8_effect_step 0x10000083b 0xc2 0x8 (by decide) (by decide))
    (rol_r16_imm8_effect_exact 0x10000083b 0xc2 0x8 (by decide) (by decide))

theorem pinned83b (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op83b wide).off (op83b wide).raw := by
  change Slice image 0x83b [0x66, 0xC1, 0xC2, 0x08]
  exact sectionAt (by decide +kernel)

noncomputable def op83f (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x83f [0x44, 0x0F, 0xB7, 0xE2]
    (movzx_r32_r16_rex_effect_step 0x10000083f 0x44 (by decide) 0xe2 (by decide))
    (movzx_r32_r16_rex_effect_exact 0x10000083f 0x44 (by decide) 0xe2 (by decide))

theorem pinned83f (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op83f wide).off (op83f wide).raw := by
  change Slice image 0x83f [0x44, 0x0F, 0xB7, 0xE2]
  exact sectionAt (by decide +kernel)

noncomputable def op843 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x843 [0x49, 0x8D, 0x54, 0x24, 0x0E]
    (lea_r64_effect_step 0x100000843 0x49 (by decide) 2 (.sib 12 none 0 (.d8 0xe)) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100000843 0x49 (by decide) 2 (.sib 12 none 0 (.d8 0xe)) (by decide) (by decide) (by decide))

theorem pinned843 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op843 wide).off (op843 wide).raw := by
  change Slice image 0x843 [0x49, 0x8D, 0x54, 0x24, 0x0E]
  exact sectionAt (by decide +kernel)

noncomputable def op848 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x848 [0x48, 0x39, 0xC2]
    (cmp_r64_r64_effect_step 0x100000848 0x48 0xc2 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x100000848 0x48 0xc2 (by decide) (by decide))

theorem pinned848 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op848 wide).off (op848 wide).raw := by
  change Slice image 0x848 [0x48, 0x39, 0xC2]
  exact sectionAt (by decide +kernel)

noncomputable def op84b [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x84b [0x0F, 0x87, 0x59, 0x01, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000084b)
      (jcc_rel32_effect_step 0x10000084b 7 0x159) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000084b)
      (jcc_rel32_effect_exact 0x10000084b 7 0x159) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned84b [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op84b wide).off (op84b wide).raw := by
  change Slice image 0x84b [0x0F, 0x87, 0x59, 0x01, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op851 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x851 [0x48, 0x8D, 0x41, 0x14]
    (lea_r64_effect_step 0x100000851 0x48 (by decide) 0 (.base 1 (.d8 0x14)) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100000851 0x48 (by decide) 0 (.base 1 (.d8 0x14)) (by decide) (by decide) (by decide))

theorem pinned851 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op851 wide).off (op851 wide).raw := by
  change Slice image 0x851 [0x48, 0x8D, 0x41, 0x14]
  exact sectionAt (by decide +kernel)

noncomputable def op855 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x855 [0x4C, 0x39, 0xE0]
    (cmp_r64_r64_effect_step 0x100000855 0x4c 0xe0 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x100000855 0x4c 0xe0 (by decide) (by decide))

theorem pinned855 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op855 wide).off (op855 wide).raw := by
  change Slice image 0x855 [0x4C, 0x39, 0xE0]
  exact sectionAt (by decide +kernel)

noncomputable def op858 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x858 [0x0F, 0x87, 0x4C, 0x01, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000858)
      (jcc_rel32_effect_step 0x100000858 7 0x14c) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000858)
      (jcc_rel32_effect_exact 0x100000858 7 0x14c) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned858 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op858 wide).off (op858 wide).raw := by
  change Slice image 0x858 [0x0F, 0x87, 0x4C, 0x01, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op85e [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x85e [0x0F, 0xB7, 0x44, 0x19, 0x0E]
    (movzx_r32_m16_effect_step_data 0x10000085e 0 (.sib 1 (some 3) 0 (.d8 0xe)) (by decide) (by decide) (by decide))
    (movzx_r32_m16_effect_exact_data 0x10000085e 0 (.sib 1 (some 3) 0 (.d8 0xe)) (by decide) (by decide) (by decide))

theorem pinned85e [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op85e wide).off (op85e wide).raw := by
  change Slice image 0x85e [0x0F, 0xB7, 0x44, 0x19, 0x0E]
  exact sectionAt (by decide +kernel)

noncomputable def op863 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x863 [0x66, 0xC1, 0xC0, 0x08]
    (rol_r16_imm8_effect_step 0x100000863 0xc0 0x8 (by decide) (by decide))
    (rol_r16_imm8_effect_exact 0x100000863 0xc0 0x8 (by decide) (by decide))

theorem pinned863 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op863 wide).off (op863 wide).raw := by
  change Slice image 0x863 [0x66, 0xC1, 0xC0, 0x08]
  exact sectionAt (by decide +kernel)

noncomputable def op867 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x867 [0x66, 0x3B, 0x05, 0x26, 0xEA, 0x02, 0x00]
    (cmp_r16_m16_effect_step_data 0x100000867 0 (.rip 0x2ea26) (by decide) (by decide) (by decide))
    (cmp_r16_m16_effect_exact_data 0x100000867 0 (.rip 0x2ea26) (by decide) (by decide) (by decide))

theorem pinned867 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op867 wide).off (op867 wide).raw := by
  change Slice image 0x867 [0x66, 0x3B, 0x05, 0x26, 0xEA, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op86e [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x86e [0x0F, 0x85, 0x36, 0x01, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000086e)
      (jcc_rel32_effect_step 0x10000086e 5 0x136) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000086e)
      (jcc_rel32_effect_exact 0x10000086e 5 0x136) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned86e [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op86e wide).off (op86e wide).raw := by
  change Slice image 0x86e [0x0F, 0x85, 0x36, 0x01, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op874 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x874 [0x48, 0x8D, 0x34, 0x19]
    (lea_r64_effect_step 0x100000874 0x48 (by decide) 6 (.sib 1 (some 3) 0 .none) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100000874 0x48 (by decide) 6 (.sib 1 (some 3) 0 .none) (by decide) (by decide) (by decide))

theorem pinned874 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op874 wide).off (op874 wide).raw := by
  change Slice image 0x874 [0x48, 0x8D, 0x34, 0x19]
  exact sectionAt (by decide +kernel)

noncomputable def op878 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x878 [0x48, 0x83, 0xC6, 0x0E]
    (add_r64_imm8_effect_step 0x100000878 0x48 0xc6 0xe (by decide) (by decide) (by decide))
    (add_r64_imm8_effect_exact 0x100000878 0x48 0xc6 0xe (by decide) (by decide) (by decide))

theorem pinned878 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op878 wide).off (op878 wide).raw := by
  change Slice image 0x878 [0x48, 0x83, 0xC6, 0x0E]
  exact sectionAt (by decide +kernel)

noncomputable def op87c [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x87c [0x0F, 0xB7, 0x46, 0x02]
    (movzx_r32_m16_effect_step_data 0x10000087c 0 (.base 6 (.d8 0x2)) (by decide) (by decide) (by decide))
    (movzx_r32_m16_effect_exact_data 0x10000087c 0 (.base 6 (.d8 0x2)) (by decide) (by decide) (by decide))

theorem pinned87c [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op87c wide).off (op87c wide).raw := by
  change Slice image 0x87c [0x0F, 0xB7, 0x46, 0x02]
  exact sectionAt (by decide +kernel)

noncomputable def op880 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x880 [0x66, 0xC1, 0xC0, 0x08]
    (rol_r16_imm8_effect_step 0x100000880 0xc0 0x8 (by decide) (by decide))
    (rol_r16_imm8_effect_exact 0x100000880 0xc0 0x8 (by decide) (by decide))

theorem pinned880 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op880 wide).off (op880 wide).raw := by
  change Slice image 0x880 [0x66, 0xC1, 0xC0, 0x08]
  exact sectionAt (by decide +kernel)

noncomputable def op884 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x884 [0x66, 0x3B, 0x05, 0x0D, 0xEA, 0x02, 0x00]
    (cmp_r16_m16_effect_step_data 0x100000884 0 (.rip 0x2ea0d) (by decide) (by decide) (by decide))
    (cmp_r16_m16_effect_exact_data 0x100000884 0 (.rip 0x2ea0d) (by decide) (by decide) (by decide))

theorem pinned884 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op884 wide).off (op884 wide).raw := by
  change Slice image 0x884 [0x66, 0x3B, 0x05, 0x0D, 0xEA, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op88b [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x88b [0x0F, 0x85, 0x19, 0x01, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000088b)
      (jcc_rel32_effect_step 0x10000088b 5 0x119) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000088b)
      (jcc_rel32_effect_exact 0x10000088b 5 0x119) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned88b [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op88b wide).off (op88b wide).raw := by
  change Slice image 0x88b [0x0F, 0x85, 0x19, 0x01, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op891 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x891 [0x44, 0x0F, 0xB6, 0x6C, 0x19, 0x1A]
    (movzx_r32_m8_rex_effect_step_data 0x100000891 0x44 (by decide) 5 (.sib 1 (some 3) 0 (.d8 0x1a)) (by decide) (by decide) (by decide))
    (movzx_r32_m8_rex_effect_exact_data 0x100000891 0x44 (by decide) 5 (.sib 1 (some 3) 0 (.d8 0x1a)) (by decide) (by decide) (by decide))

theorem pinned891 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op891 wide).off (op891 wide).raw := by
  change Slice image 0x891 [0x44, 0x0F, 0xB6, 0x6C, 0x19, 0x1A]
  exact sectionAt (by decide +kernel)

noncomputable def op897 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x897 [0x41, 0xC1, 0xED, 0x02]
    (shr_r32_imm8_rex_effect_step 0x100000897 0x41 0xed 0x2 (by decide) (by decide) (by decide))
    (shr_r32_imm8_rex_effect_exact 0x100000897 0x41 0xed 0x2 (by decide) (by decide) (by decide))

theorem pinned897 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op897 wide).off (op897 wide).raw := by
  change Slice image 0x897 [0x41, 0xC1, 0xED, 0x02]
  exact sectionAt (by decide +kernel)

noncomputable def op89b (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x89b [0x41, 0x83, 0xE5, 0xFC]
    (and_r32_imm8_rex_effect_step 0x10000089b 0x41 0xe5 0xfc (by decide) (by decide) (by decide))
    (and_r32_imm8_rex_effect_exact 0x10000089b 0x41 0xe5 0xfc (by decide) (by decide) (by decide))

theorem pinned89b (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op89b wide).off (op89b wide).raw := by
  change Slice image 0x89b [0x41, 0x83, 0xE5, 0xFC]
  exact sectionAt (by decide +kernel)

noncomputable def op89f (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x89f [0x41, 0x80, 0xFD, 0x14]
    (cmp_r8_imm8_rex_effect_step 0x10000089f 0x41 0xfd 0x14 (by decide) (by decide) (by decide))
    (cmp_r8_imm8_rex_effect_exact 0x10000089f 0x41 0xfd 0x14 (by decide) (by decide) (by decide))

theorem pinned89f (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op89f wide).off (op89f wide).raw := by
  change Slice image 0x89f [0x41, 0x80, 0xFD, 0x14]
  exact sectionAt (by decide +kernel)

noncomputable def op8a3 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x8a3 [0x0F, 0x82, 0x01, 0x01, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000008a3)
      (jcc_rel32_effect_step 0x1000008a3 2 0x101) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000008a3)
      (jcc_rel32_effect_exact 0x1000008a3 2 0x101) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned8a3 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op8a3 wide).off (op8a3 wide).raw := by
  change Slice image 0x8a3 [0x0F, 0x82, 0x01, 0x01, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op8a9 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x8a9 [0x49, 0x29, 0xCC]
    (sub_r64_r64_effect_step 0x1000008a9 0x49 0xcc (by decide) (by decide))
    (sub_r64_r64_effect_exact 0x1000008a9 0x49 0xcc (by decide) (by decide))

theorem pinned8a9 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op8a9 wide).off (op8a9 wide).raw := by
  change Slice image 0x8a9 [0x49, 0x29, 0xCC]
  exact sectionAt (by decide +kernel)

noncomputable def op8ac (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x8ac [0x4D, 0x89, 0xE7]
    (mov_r64_r64_effect_step 0x1000008ac 0x4d 0xe7 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000008ac 0x4d 0xe7 (by decide) (by decide))

theorem pinned8ac (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op8ac wide).off (op8ac wide).raw := by
  change Slice image 0x8ac [0x4D, 0x89, 0xE7]
  exact sectionAt (by decide +kernel)

noncomputable def op8af (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x8af [0x4D, 0x29, 0xEF]
    (sub_r64_r64_effect_step 0x1000008af 0x4d 0xef (by decide) (by decide))
    (sub_r64_r64_effect_exact 0x1000008af 0x4d 0xef (by decide) (by decide))

theorem pinned8af (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op8af wide).off (op8af wide).raw := by
  change Slice image 0x8af [0x4D, 0x29, 0xEF]
  exact sectionAt (by decide +kernel)

noncomputable def op8b2 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x8b2 [0x0F, 0x82, 0xF2, 0x00, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000008b2)
      (jcc_rel32_effect_step 0x1000008b2 2 0xf2) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000008b2)
      (jcc_rel32_effect_exact 0x1000008b2 2 0xf2) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned8b2 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op8b2 wide).off (op8b2 wide).raw := by
  change Slice image 0x8b2 [0x0F, 0x82, 0xF2, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op8b8 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x8b8 [0x0F, 0xB6, 0x4E, 0x0D]
    (movzx_r32_m8_effect_step_data 0x1000008b8 1 (.base 6 (.d8 0xd)) (by decide) (by decide) (by decide))
    (movzx_r32_m8_effect_exact_data 0x1000008b8 1 (.base 6 (.d8 0xd)) (by decide) (by decide) (by decide))

theorem pinned8b8 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op8b8 wide).off (op8b8 wide).raw := by
  change Slice image 0x8b8 [0x0F, 0xB6, 0x4E, 0x0D]
  exact sectionAt (by decide +kernel)

noncomputable def op8bc (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x8bc [0xF6, 0xC1, 0x04]
    (test_r8_imm8_low_effect_step 0x1000008bc 0xc1 0x4 (by decide) (by decide) (by decide))
    (test_r8_imm8_low_effect_exact 0x1000008bc 0xc1 0x4 (by decide) (by decide) (by decide))

theorem pinned8bc (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op8bc wide).off (op8bc wide).raw := by
  change Slice image 0x8bc [0xF6, 0xC1, 0x04]
  exact sectionAt (by decide +kernel)

noncomputable def op8bf [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x8bf [0x0F, 0x85, 0xC9, 0x02, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000008bf)
      (jcc_rel32_effect_step 0x1000008bf 5 0x2c9) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000008bf)
      (jcc_rel32_effect_exact 0x1000008bf 5 0x2c9) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned8bf [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op8bf wide).off (op8bf wide).raw := by
  change Slice image 0x8bf [0x0F, 0x85, 0xC9, 0x02, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op8c5 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x8c5 [0x44, 0x8B, 0x46, 0x04]
    (mov_r32_m32_effect_step_data 0x1000008c5 0x44 (by decide) 0 (.base 6 (.d8 0x4)) (by decide) (by decide) (by decide))
    (mov_r32_m32_effect_exact_data 0x1000008c5 0x44 (by decide) 0 (.base 6 (.d8 0x4)) (by decide) (by decide) (by decide))

theorem pinned8c5 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op8c5 wide).off (op8c5 wide).raw := by
  change Slice image 0x8c5 [0x44, 0x8B, 0x46, 0x04]
  exact sectionAt (by decide +kernel)

noncomputable def op8c9 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x8c9 [0x8B, 0x7E, 0x08]
    (mov_r32_m32_low_effect_step_data 0x1000008c9 7 (.base 6 (.d8 0x8)) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x1000008c9 7 (.base 6 (.d8 0x8)) (by decide) (by decide) (by decide))

theorem pinned8c9 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op8c9 wide).off (op8c9 wide).raw := by
  change Slice image 0x8c9 [0x8B, 0x7E, 0x08]
  exact sectionAt (by decide +kernel)

noncomputable def op8cc (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x8cc [0x41, 0x0F, 0xC8]
    (bswap_r32_rex_effect_step 0x1000008cc 0x41 (by decide) 0xc8 (by decide))
    (bswap_r32_rex_effect_exact 0x1000008cc 0x41 (by decide) 0xc8 (by decide))

theorem pinned8cc (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op8cc wide).off (op8cc wide).raw := by
  change Slice image 0x8cc [0x41, 0x0F, 0xC8]
  exact sectionAt (by decide +kernel)

noncomputable def op8cf (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x8cf [0x0F, 0xCF]
    (bswap_r32_effect_step 0x1000008cf 0xcf (by decide))
    (bswap_r32_effect_exact 0x1000008cf 0xcf (by decide))

theorem pinned8cf (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op8cf wide).off (op8cf wide).raw := by
  change Slice image 0x8cf [0x0F, 0xCF]
  exact sectionAt (by decide +kernel)

noncomputable def op8d1 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x8d1 [0x83, 0x3D, 0xEC, 0xE9, 0x02, 0x00, 0x01]
    (cmp_m32_imm8_effect_step_data 0x1000008d1 (.rip 0x2e9ec) (by decide) (by decide) (by decide) 0x1)
    (cmp_m32_imm8_effect_exact_data 0x1000008d1 (.rip 0x2e9ec) (by decide) (by decide) (by decide) 0x1)

theorem pinned8d1 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op8d1 wide).off (op8d1 wide).raw := by
  change Slice image 0x8d1 [0x83, 0x3D, 0xEC, 0xE9, 0x02, 0x00, 0x01]
  exact sectionAt (by decide +kernel)

noncomputable def op8d8 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x8d8 [0x0F, 0x85, 0xE5, 0x00, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000008d8)
      (jcc_rel32_effect_step 0x1000008d8 5 0xe5) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000008d8)
      (jcc_rel32_effect_exact 0x1000008d8 5 0xe5) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned8d8 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op8d8 wide).off (op8d8 wide).raw := by
  change Slice image 0x8d8 [0x0F, 0x85, 0xE5, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op8de (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x8de [0xF7, 0xD1]
    (not_r32_effect_step 0x1000008de 0xd1 (by decide) (by decide))
    (not_r32_effect_exact 0x1000008de 0xd1 (by decide) (by decide))

theorem pinned8de (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op8de wide).off (op8de wide).raw := by
  change Slice image 0x8de [0xF7, 0xD1]
  exact sectionAt (by decide +kernel)

noncomputable def op8e0 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x8e0 [0xF6, 0xC1, 0x12]
    (test_r8_imm8_low_effect_step 0x1000008e0 0xc1 0x12 (by decide) (by decide) (by decide))
    (test_r8_imm8_low_effect_exact 0x1000008e0 0xc1 0x12 (by decide) (by decide) (by decide))

theorem pinned8e0 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op8e0 wide).off (op8e0 wide).raw := by
  change Slice image 0x8e0 [0xF6, 0xC1, 0x12]
  exact sectionAt (by decide +kernel)

noncomputable def op8e3 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x8e3 [0x0F, 0x85, 0xC8, 0x00, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000008e3)
      (jcc_rel32_effect_step 0x1000008e3 5 0xc8) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000008e3)
      (jcc_rel32_effect_exact 0x1000008e3 5 0xc8) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned8e3 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op8e3 wide).off (op8e3 wide).raw := by
  change Slice image 0x8e3 [0x0F, 0x85, 0xC8, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op8e9 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x8e9 [0x8B, 0x05, 0xAD, 0xE9, 0x02, 0x00]
    (mov_r32_m32_low_effect_step_data 0x1000008e9 0 (.rip 0x2e9ad) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x1000008e9 0 (.rip 0x2e9ad) (by decide) (by decide) (by decide))

theorem pinned8e9 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op8e9 wide).off (op8e9 wide).raw := by
  change Slice image 0x8e9 [0x8B, 0x05, 0xAD, 0xE9, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op8ef (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x8ef [0xFF, 0xC0]
    (inc_r32_effect_step 0x1000008ef 0xc0 (by decide) (by decide))
    (inc_r32_effect_exact 0x1000008ef 0xc0 (by decide) (by decide))

theorem pinned8ef (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op8ef wide).off (op8ef wide).raw := by
  change Slice image 0x8ef [0xFF, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op8f1 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x8f1 [0x39, 0xC7]
    (cmp_r32_r32_effect_step 0x1000008f1 0xc7 (by decide))
    (cmp_r32_r32_effect_exact 0x1000008f1 0xc7 (by decide))

theorem pinned8f1 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op8f1 wide).off (op8f1 wide).raw := by
  change Slice image 0x8f1 [0x39, 0xC7]
  exact sectionAt (by decide +kernel)

noncomputable def op8f3 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x8f3 [0x0F, 0x85, 0xB8, 0x00, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000008f3)
      (jcc_rel32_effect_step 0x1000008f3 5 0xb8) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000008f3)
      (jcc_rel32_effect_exact 0x1000008f3 5 0xb8) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned8f3 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op8f3 wide).off (op8f3 wide).raw := by
  change Slice image 0x8f3 [0x0F, 0x85, 0xB8, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op8f9 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x8f9 [0x41, 0x80, 0xFD, 0x18]
    (cmp_r8_imm8_rex_effect_step 0x1000008f9 0x41 0xfd 0x18 (by decide) (by decide) (by decide))
    (cmp_r8_imm8_rex_effect_exact 0x1000008f9 0x41 0xfd 0x18 (by decide) (by decide) (by decide))

theorem pinned8f9 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op8f9 wide).off (op8f9 wide).raw := by
  change Slice image 0x8f9 [0x41, 0x80, 0xFD, 0x18]
  exact sectionAt (by decide +kernel)

noncomputable def op8fd [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x8fd [0x72, 0x52]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000008fd)
      (jcc_rel8_effect_step 0x1000008fd 2 0x52) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000008fd)
      (jcc_rel8_effect_exact 0x1000008fd 2 0x52) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned8fd [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op8fd wide).off (op8fd wide).raw := by
  change Slice image 0x8fd [0x72, 0x52]
  exact sectionAt (by decide +kernel)

noncomputable def op8ff (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x8ff [0xB8, 0x14, 0x00, 0x00, 0x00]
    (mov_r32_imm32_effect_step 0x1000008ff 0xb8 (by decide) 0x14)
    (mov_r32_imm32_effect_exact 0x1000008ff 0xb8 (by decide) 0x14)

theorem pinned8ff (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op8ff wide).off (op8ff wide).raw := by
  change Slice image 0x8ff [0xB8, 0x14, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op904 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x904 [0x0F, 0xB6, 0x0C, 0x06]
    (movzx_r32_m8_effect_step_data 0x100000904 1 (.sib 6 (some 0) 0 .none) (by decide) (by decide) (by decide))
    (movzx_r32_m8_effect_exact_data 0x100000904 1 (.sib 6 (some 0) 0 .none) (by decide) (by decide) (by decide))

theorem pinned904 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op904 wide).off (op904 wide).raw := by
  change Slice image 0x904 [0x0F, 0xB6, 0x0C, 0x06]
  exact sectionAt (by decide +kernel)

noncomputable def op908 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x908 [0x83, 0xF9, 0x01]
    (cmp_r32_imm8_effect_step 0x100000908 0xf9 0x1 (by decide) (by decide))
    (cmp_r32_imm8_effect_exact 0x100000908 0xf9 0x1 (by decide) (by decide))

theorem pinned908 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op908 wide).off (op908 wide).raw := by
  change Slice image 0x908 [0x83, 0xF9, 0x01]
  exact sectionAt (by decide +kernel)

noncomputable def op90b [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x90b [0x74, 0x34]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000090b)
      (jcc_rel8_effect_step 0x10000090b 4 0x34) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000090b)
      (jcc_rel8_effect_exact 0x10000090b 4 0x34) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned90b [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op90b wide).off (op90b wide).raw := by
  change Slice image 0x90b [0x74, 0x34]
  exact sectionAt (by decide +kernel)

noncomputable def op90d (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x90d [0x83, 0xF9, 0x02]
    (cmp_r32_imm8_effect_step 0x10000090d 0xf9 0x2 (by decide) (by decide))
    (cmp_r32_imm8_effect_exact 0x10000090d 0xf9 0x2 (by decide) (by decide))

theorem pinned90d (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op90d wide).off (op90d wide).raw := by
  change Slice image 0x90d [0x83, 0xF9, 0x02]
  exact sectionAt (by decide +kernel)

noncomputable def op910 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x910 [0x74, 0x0A]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000910)
      (jcc_rel8_effect_step 0x100000910 4 0xa) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000910)
      (jcc_rel8_effect_exact 0x100000910 4 0xa) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned910 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op910 wide).off (op910 wide).raw := by
  change Slice image 0x910 [0x74, 0x0A]
  exact sectionAt (by decide +kernel)

noncomputable def op912 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x912 [0x85, 0xC9]
    (test_r32_r32_effect_step 0x100000912 0xc9 (by decide))
    (test_r32_r32_effect_exact 0x100000912 0xc9 (by decide))

theorem pinned912 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op912 wide).off (op912 wide).raw := by
  change Slice image 0x912 [0x85, 0xC9]
  exact sectionAt (by decide +kernel)

noncomputable def op914 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x914 [0x74, 0x3B]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000914)
      (jcc_rel8_effect_step 0x100000914 4 0x3b) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000914)
      (jcc_rel8_effect_exact 0x100000914 4 0x3b) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned914 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op914 wide).off (op914 wide).raw := by
  change Slice image 0x914 [0x74, 0x3B]
  exact sectionAt (by decide +kernel)

noncomputable def op916 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x916 [0x8A, 0x4C, 0x06, 0x01]
    (mov_r8_m8_effect_step_data 0x100000916 1 (by decide) (.sib 6 (some 0) 0 (.d8 0x1)) (by decide) (by decide) (by decide))
    (mov_r8_m8_effect_exact_data 0x100000916 1 (by decide) (.sib 6 (some 0) 0 (.d8 0x1)) (by decide) (by decide) (by decide))

theorem pinned916 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op916 wide).off (op916 wide).raw := by
  change Slice image 0x916 [0x8A, 0x4C, 0x06, 0x01]
  exact sectionAt (by decide +kernel)

noncomputable def op91a [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x91a [0xEB, 0x1D]
    (jmp_rel8_effect_step_data 0x10000091a 0x1d (Nat.lt_of_lt_of_le (by decide) wide))
    (jmp_rel8_effect_exact_data 0x10000091a 0x1d (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned91a [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op91a wide).off (op91a wide).raw := by
  change Slice image 0x91a [0xEB, 0x1D]
  exact sectionAt (by decide +kernel)

noncomputable def op91c [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x91c [0x8A, 0x4C, 0x06, 0x01]
    (mov_r8_m8_effect_step_data 0x10000091c 1 (by decide) (.sib 6 (some 0) 0 (.d8 0x1)) (by decide) (by decide) (by decide))
    (mov_r8_m8_effect_exact_data 0x10000091c 1 (by decide) (.sib 6 (some 0) 0 (.d8 0x1)) (by decide) (by decide) (by decide))

theorem pinned91c [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op91c wide).off (op91c wide).raw := by
  change Slice image 0x91c [0x8A, 0x4C, 0x06, 0x01]
  exact sectionAt (by decide +kernel)

noncomputable def op920 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x920 [0x80, 0xF9, 0x04]
    (cmp_r8_imm8_effect_step 0x100000920 0xf9 0x4 (by decide) (by decide) (by decide))
    (cmp_r8_imm8_effect_exact 0x100000920 0xf9 0x4 (by decide) (by decide) (by decide))

theorem pinned920 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op920 wide).off (op920 wide).raw := by
  change Slice image 0x920 [0x80, 0xF9, 0x04]
  exact sectionAt (by decide +kernel)

noncomputable def op923 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x923 [0x75, 0x14]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000923)
      (jcc_rel8_effect_step 0x100000923 5 0x14) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000923)
      (jcc_rel8_effect_exact 0x100000923 5 0x14) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned923 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op923 wide).off (op923 wide).raw := by
  change Slice image 0x923 [0x75, 0x14]
  exact sectionAt (by decide +kernel)

noncomputable def op925 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x925 [0x0F, 0xB7, 0x4C, 0x06, 0x02]
    (movzx_r32_m16_effect_step_data 0x100000925 1 (.sib 6 (some 0) 0 (.d8 0x2)) (by decide) (by decide) (by decide))
    (movzx_r32_m16_effect_exact_data 0x100000925 1 (.sib 6 (some 0) 0 (.d8 0x2)) (by decide) (by decide) (by decide))

theorem pinned925 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op925 wide).off (op925 wide).raw := by
  change Slice image 0x925 [0x0F, 0xB7, 0x4C, 0x06, 0x02]
  exact sectionAt (by decide +kernel)

noncomputable def op92a (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x92a [0x66, 0xC1, 0xC1, 0x08]
    (rol_r16_imm8_effect_step 0x10000092a 0xc1 0x8 (by decide) (by decide))
    (rol_r16_imm8_effect_exact 0x10000092a 0xc1 0x8 (by decide) (by decide))

theorem pinned92a (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op92a wide).off (op92a wide).raw := by
  change Slice image 0x92a [0x66, 0xC1, 0xC1, 0x08]
  exact sectionAt (by decide +kernel)

noncomputable def op92e [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x92e [0x66, 0x89, 0x0D, 0xD3, 0xD6, 0x02, 0x00]
    (mov_m16_r16_effect_step_data 0x10000092e 1 (.rip 0x2d6d3) (by decide) (by decide) (by decide))
    (mov_m16_r16_effect_exact_data 0x10000092e 1 (.rip 0x2d6d3) (by decide) (by decide) (by decide))

theorem pinned92e [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op92e wide).off (op92e wide).raw := by
  change Slice image 0x92e [0x66, 0x89, 0x0D, 0xD3, 0xD6, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op935 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x935 [0xB1, 0x04]
    (mov_r8_imm8_effect_step 0x100000935 0xb1 (by decide) 0x4)
    (mov_r8_imm8_effect_exact 0x100000935 0xb1 (by decide) 0x4)

theorem pinned935 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op935 wide).off (op935 wide).raw := by
  change Slice image 0x935 [0xB1, 0x04]
  exact sectionAt (by decide +kernel)

noncomputable def op937 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x937 [0xEB, 0x05]
    (jmp_rel8_effect_step_data 0x100000937 0x5 (Nat.lt_of_lt_of_le (by decide) wide))
    (jmp_rel8_effect_exact_data 0x100000937 0x5 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned937 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op937 wide).off (op937 wide).raw := by
  change Slice image 0x937 [0xEB, 0x05]
  exact sectionAt (by decide +kernel)

noncomputable def op939 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x939 [0x80, 0xF9, 0x02]
    (cmp_r8_imm8_effect_step 0x100000939 0xf9 0x2 (by decide) (by decide) (by decide))
    (cmp_r8_imm8_effect_exact 0x100000939 0xf9 0x2 (by decide) (by decide) (by decide))

theorem pinned939 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op939 wide).off (op939 wide).raw := by
  change Slice image 0x939 [0x80, 0xF9, 0x02]
  exact sectionAt (by decide +kernel)

noncomputable def op93c [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x93c [0x72, 0x13]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000093c)
      (jcc_rel8_effect_step 0x10000093c 2 0x13) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000093c)
      (jcc_rel8_effect_exact 0x10000093c 2 0x13) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned93c [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op93c wide).off (op93c wide).raw := by
  change Slice image 0x93c [0x72, 0x13]
  exact sectionAt (by decide +kernel)

noncomputable def op93e (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x93e [0x0F, 0xB6, 0xC9]
    (movzx_r32_r8_effect_step 0x10000093e 0xc9 (by decide) (by decide))
    (movzx_r32_r8_effect_exact 0x10000093e 0xc9 (by decide) (by decide))

theorem pinned93e (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op93e wide).off (op93e wide).raw := by
  change Slice image 0x93e [0x0F, 0xB6, 0xC9]
  exact sectionAt (by decide +kernel)

noncomputable def op941 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x941 [0x48, 0x8D, 0x14, 0x08]
    (lea_r64_effect_step 0x100000941 0x48 (by decide) 2 (.sib 0 (some 1) 0 .none) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100000941 0x48 (by decide) 2 (.sib 0 (some 1) 0 .none) (by decide) (by decide) (by decide))

theorem pinned941 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op941 wide).off (op941 wide).raw := by
  change Slice image 0x941 [0x48, 0x8D, 0x14, 0x08]
  exact sectionAt (by decide +kernel)

noncomputable def op945 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x945 [0x48, 0x83, 0xC2, 0x04]
    (add_r64_imm8_effect_step 0x100000945 0x48 0xc2 0x4 (by decide) (by decide) (by decide))
    (add_r64_imm8_effect_exact 0x100000945 0x48 0xc2 0x4 (by decide) (by decide) (by decide))

theorem pinned945 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op945 wide).off (op945 wide).raw := by
  change Slice image 0x945 [0x48, 0x83, 0xC2, 0x04]
  exact sectionAt (by decide +kernel)

noncomputable def op949 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x949 [0x48, 0x01, 0xC8]
    (add_r64_r64_effect_step 0x100000949 0x48 0xc8 (by decide) (by decide))
    (add_r64_r64_effect_exact 0x100000949 0x48 0xc8 (by decide) (by decide))

theorem pinned949 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op949 wide).off (op949 wide).raw := by
  change Slice image 0x949 [0x48, 0x01, 0xC8]
  exact sectionAt (by decide +kernel)

noncomputable def op94c (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x94c [0x4C, 0x39, 0xEA]
    (cmp_r64_r64_effect_step 0x10000094c 0x4c 0xea (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x10000094c 0x4c 0xea (by decide) (by decide))

theorem pinned94c (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op94c wide).off (op94c wide).raw := by
  change Slice image 0x94c [0x4C, 0x39, 0xEA]
  exact sectionAt (by decide +kernel)

noncomputable def op94f [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x94f [0x76, 0xB3]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000094f)
      (jcc_rel8_effect_step 0x10000094f 6 0xb3) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000094f)
      (jcc_rel8_effect_exact 0x10000094f 6 0xb3) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned94f [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op94f wide).off (op94f wide).raw := by
  change Slice image 0x94f [0x76, 0xB3]
  exact sectionAt (by decide +kernel)

noncomputable def op951 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x951 [0x0F, 0xB7, 0x05, 0xB0, 0xD6, 0x02, 0x00]
    (movzx_r32_m16_effect_step_data 0x100000951 0 (.rip 0x2d6b0) (by decide) (by decide) (by decide))
    (movzx_r32_m16_effect_exact_data 0x100000951 0 (.rip 0x2d6b0) (by decide) (by decide) (by decide))

theorem pinned951 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op951 wide).off (op951 wide).raw := by
  change Slice image 0x951 [0x0F, 0xB7, 0x05, 0xB0, 0xD6, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op958 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x958 [0x66, 0x85, 0xC0]
    (test_r16_r16_effect_step 0x100000958 0xc0 (by decide))
    (test_r16_r16_effect_exact 0x100000958 0xc0 (by decide))

theorem pinned958 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op958 wide).off (op958 wide).raw := by
  change Slice image 0x958 [0x66, 0x85, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op95b [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x95b [0x0F, 0x84, 0x39, 0x02, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000095b)
      (jcc_rel32_effect_step 0x10000095b 4 0x239) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000095b)
      (jcc_rel32_effect_exact 0x10000095b 4 0x239) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned95b [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op95b wide).off (op95b wide).raw := by
  change Slice image 0x95b [0x0F, 0x84, 0x39, 0x02, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op961 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x961 [0x0F, 0xB7, 0xC0]
    (movzx_r32_r16_effect_step 0x100000961 0xc0 (by decide))
    (movzx_r32_r16_effect_exact 0x100000961 0xc0 (by decide))

theorem pinned961 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op961 wide).off (op961 wide).raw := by
  change Slice image 0x961 [0x0F, 0xB7, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op964 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x964 [0x3D, 0xB5, 0x05, 0x00, 0x00]
    (cmp_eax_imm32_effect_step 0x100000964 0x5b5)
    (cmp_eax_imm32_effect_exact 0x100000964 0x5b5)

theorem pinned964 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op964 wide).off (op964 wide).raw := by
  change Slice image 0x964 [0x3D, 0xB5, 0x05, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op969 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x969 [0x72, 0x09]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000969)
      (jcc_rel8_effect_step 0x100000969 2 0x9) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000969)
      (jcc_rel8_effect_exact 0x100000969 2 0x9) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned969 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op969 wide).off (op969 wide).raw := by
  change Slice image 0x969 [0x72, 0x09]
  exact sectionAt (by decide +kernel)

noncomputable def op96b [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x96b [0x66, 0xC7, 0x05, 0x94, 0xD6, 0x02, 0x00, 0xB4, 0x05]
    (mov_m16_imm16_effect_step_data 0x10000096b (.rip 0x2d694) (by decide) (by decide) (by decide) 0x5b4)
    (mov_m16_imm16_effect_exact_data 0x10000096b (.rip 0x2d694) (by decide) (by decide) (by decide) 0x5b4)

theorem pinned96b [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op96b wide).off (op96b wide).raw := by
  change Slice image 0x96b [0x66, 0xC7, 0x05, 0x94, 0xD6, 0x02, 0x00, 0xB4, 0x05]
  exact sectionAt (by decide +kernel)

noncomputable def op974 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x974 [0x41, 0xFF, 0xC0]
    (inc_r32_rex_effect_step 0x100000974 0x41 0xc0 (by decide) (by decide) (by decide))
    (inc_r32_rex_effect_exact 0x100000974 0x41 0xc0 (by decide) (by decide) (by decide))

theorem pinned974 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op974 wide).off (op974 wide).raw := by
  change Slice image 0x974 [0x41, 0xFF, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op977 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x977 [0x44, 0x89, 0x05, 0x8E, 0xEF, 0x05, 0x00]
    (mov_m32_r32_effect_step_data 0x100000977 0x44 (by decide) 0 (.rip 0x5ef8e) (by decide) (by decide) (by decide))
    (mov_m32_r32_effect_exact_data 0x100000977 0x44 (by decide) 0 (.rip 0x5ef8e) (by decide) (by decide) (by decide))

theorem pinned977 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op977 wide).off (op977 wide).raw := by
  change Slice image 0x977 [0x44, 0x89, 0x05, 0x8E, 0xEF, 0x05, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op97e [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x97e [0x89, 0x3D, 0x38, 0xE9, 0x02, 0x00]
    (mov_m32_r32_low_effect_step_data 0x10000097e 7 (.rip 0x2e938) (by decide) (by decide) (by decide))
    (mov_m32_r32_low_effect_exact_data 0x10000097e 7 (.rip 0x2e938) (by decide) (by decide) (by decide))

theorem pinned97e [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op97e wide).off (op97e wide).raw := by
  change Slice image 0x97e [0x89, 0x3D, 0x38, 0xE9, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op984 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x984 [0x0F, 0xB7, 0x46, 0x0E]
    (movzx_r32_m16_effect_step_data 0x100000984 0 (.base 6 (.d8 0xe)) (by decide) (by decide) (by decide))
    (movzx_r32_m16_effect_exact_data 0x100000984 0 (.base 6 (.d8 0xe)) (by decide) (by decide) (by decide))

theorem pinned984 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op984 wide).off (op984 wide).raw := by
  change Slice image 0x984 [0x0F, 0xB7, 0x46, 0x0E]
  exact sectionAt (by decide +kernel)

noncomputable def op988 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x988 [0x66, 0xC1, 0xC0, 0x08]
    (rol_r16_imm8_effect_step 0x100000988 0xc0 0x8 (by decide) (by decide))
    (rol_r16_imm8_effect_exact 0x100000988 0xc0 0x8 (by decide) (by decide))

theorem pinned988 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op988 wide).off (op988 wide).raw := by
  change Slice image 0x988 [0x66, 0xC1, 0xC0, 0x08]
  exact sectionAt (by decide +kernel)

noncomputable def op98c [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x98c [0x89, 0x3D, 0x2E, 0xE9, 0x02, 0x00]
    (mov_m32_r32_low_effect_step_data 0x10000098c 7 (.rip 0x2e92e) (by decide) (by decide) (by decide))
    (mov_m32_r32_low_effect_exact_data 0x10000098c 7 (.rip 0x2e92e) (by decide) (by decide) (by decide))

theorem pinned98c [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op98c wide).off (op98c wide).raw := by
  change Slice image 0x98c [0x89, 0x3D, 0x2E, 0xE9, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op992 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x992 [0x0F, 0xB7, 0xC0]
    (movzx_r32_r16_effect_step 0x100000992 0xc0 (by decide))
    (movzx_r32_r16_effect_exact 0x100000992 0xc0 (by decide))

theorem pinned992 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op992 wide).off (op992 wide).raw := by
  change Slice image 0x992 [0x0F, 0xB7, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op995 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x995 [0x89, 0x05, 0x1D, 0xE9, 0x02, 0x00]
    (mov_m32_r32_low_effect_step_data 0x100000995 0 (.rip 0x2e91d) (by decide) (by decide) (by decide))
    (mov_m32_r32_low_effect_exact_data 0x100000995 0 (.rip 0x2e91d) (by decide) (by decide) (by decide))

theorem pinned995 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op995 wide).off (op995 wide).raw := by
  change Slice image 0x995 [0x89, 0x05, 0x1D, 0xE9, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op99b [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x99b [0xC7, 0x05, 0x1F, 0xE9, 0x02, 0x00, 0x02, 0x00, 0x00, 0x00]
    (mov_m32_imm32_effect_step_data 0x10000099b (.rip 0x2e91f) (by decide) (by decide) (by decide) 0x2)
    (mov_m32_imm32_effect_exact_data 0x10000099b (.rip 0x2e91f) (by decide) (by decide) (by decide) 0x2)

theorem pinned99b [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op99b wide).off (op99b wide).raw := by
  change Slice image 0x99b [0xC7, 0x05, 0x1F, 0xE9, 0x02, 0x00, 0x02, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op9a5 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x9a5 [0xE9, 0xF7, 0x00, 0x00, 0x00]
    (jmp_rel32_effect_step_data 0x1000009a5 0xf7 (Nat.lt_of_lt_of_le (by decide) wide))
    (jmp_rel32_effect_exact_data 0x1000009a5 0xf7 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned9a5 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op9a5 wide).off (op9a5 wide).raw := by
  change Slice image 0x9a5 [0xE9, 0xF7, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op9aa [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x9aa [0x48, 0xFF, 0x05, 0x37, 0xE9, 0x02, 0x00]
    (inc_m64_effect_step_data 0x1000009aa 0x48 (by decide) (.rip 0x2e937) (by decide) (by decide) (by decide))
    (inc_m64_effect_exact_data 0x1000009aa 0x48 (by decide) (.rip 0x2e937) (by decide) (by decide) (by decide))

theorem pinned9aa [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op9aa wide).off (op9aa wide).raw := by
  change Slice image 0x9aa [0x48, 0xFF, 0x05, 0x37, 0xE9, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op9b1 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x9b1 [0x41, 0xFF, 0xC6]
    (inc_r32_rex_effect_step 0x1000009b1 0x41 0xc6 (by decide) (by decide) (by decide))
    (inc_r32_rex_effect_exact 0x1000009b1 0x41 0xc6 (by decide) (by decide) (by decide))

theorem pinned9b1 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op9b1 wide).off (op9b1 wide).raw := by
  change Slice image 0x9b1 [0x41, 0xFF, 0xC6]
  exact sectionAt (by decide +kernel)

noncomputable def op9b4 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x9b4 [0x41, 0x83, 0xFE, 0x40]
    (cmp_r32_imm8_rex_effect_step 0x1000009b4 0x41 0xfe 0x40 (by decide) (by decide) (by decide))
    (cmp_r32_imm8_rex_effect_exact 0x1000009b4 0x41 0xfe 0x40 (by decide) (by decide) (by decide))

theorem pinned9b4 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op9b4 wide).off (op9b4 wide).raw := by
  change Slice image 0x9b4 [0x41, 0x83, 0xFE, 0x40]
  exact sectionAt (by decide +kernel)

noncomputable def op9b8 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x9b8 [0x0F, 0x85, 0xC7, 0xFD, 0xFF, 0xFF]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000009b8)
      (jcc_rel32_effect_step 0x1000009b8 5 0xfffffdc7) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000009b8)
      (jcc_rel32_effect_exact 0x1000009b8 5 0xfffffdc7) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned9b8 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op9b8 wide).off (op9b8 wide).raw := by
  change Slice image 0x9b8 [0x0F, 0x85, 0xC7, 0xFD, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def op9be [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x9be [0xE9, 0xF6, 0x00, 0x00, 0x00]
    (jmp_rel32_effect_step_data 0x1000009be 0xf6 (Nat.lt_of_lt_of_le (by decide) wide))
    (jmp_rel32_effect_exact_data 0x1000009be 0xf6 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned9be [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op9be wide).off (op9be wide).raw := by
  change Slice image 0x9be [0xE9, 0xF6, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op9c3 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x9c3 [0xF6, 0xC1, 0x10]
    (test_r8_imm8_low_effect_step 0x1000009c3 0xc1 0x10 (by decide) (by decide) (by decide))
    (test_r8_imm8_low_effect_exact 0x1000009c3 0xc1 0x10 (by decide) (by decide) (by decide))

theorem pinned9c3 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op9c3 wide).off (op9c3 wide).raw := by
  change Slice image 0x9c3 [0xF6, 0xC1, 0x10]
  exact sectionAt (by decide +kernel)

noncomputable def op9c6 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x9c6 [0x74, 0xE9]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000009c6)
      (jcc_rel8_effect_step 0x1000009c6 4 0xe9) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000009c6)
      (jcc_rel8_effect_exact 0x1000009c6 4 0xe9) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned9c6 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op9c6 wide).off (op9c6 wide).raw := by
  change Slice image 0x9c6 [0x74, 0xE9]
  exact sectionAt (by decide +kernel)

noncomputable def op9c8 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x9c8 [0x0F, 0xB7, 0x46, 0x0E]
    (movzx_r32_m16_effect_step_data 0x1000009c8 0 (.base 6 (.d8 0xe)) (by decide) (by decide) (by decide))
    (movzx_r32_m16_effect_exact_data 0x1000009c8 0 (.base 6 (.d8 0xe)) (by decide) (by decide) (by decide))

theorem pinned9c8 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op9c8 wide).off (op9c8 wide).raw := by
  change Slice image 0x9c8 [0x0F, 0xB7, 0x46, 0x0E]
  exact sectionAt (by decide +kernel)

noncomputable def op9cc (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x9cc [0x66, 0xC1, 0xC0, 0x08]
    (rol_r16_imm8_effect_step 0x1000009cc 0xc0 0x8 (by decide) (by decide))
    (rol_r16_imm8_effect_exact 0x1000009cc 0xc0 0x8 (by decide) (by decide))

theorem pinned9cc (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op9cc wide).off (op9cc wide).raw := by
  change Slice image 0x9cc [0x66, 0xC1, 0xC0, 0x08]
  exact sectionAt (by decide +kernel)

noncomputable def op9d0 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x9d0 [0x0F, 0xB7, 0xC0]
    (movzx_r32_r16_effect_step 0x1000009d0 0xc0 (by decide))
    (movzx_r32_r16_effect_exact 0x1000009d0 0xc0 (by decide))

theorem pinned9d0 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op9d0 wide).off (op9d0 wide).raw := by
  change Slice image 0x9d0 [0x0F, 0xB7, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def op9d3 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x9d3 [0x89, 0x05, 0xDF, 0xE8, 0x02, 0x00]
    (mov_m32_r32_low_effect_step_data 0x1000009d3 0 (.rip 0x2e8df) (by decide) (by decide) (by decide))
    (mov_m32_r32_low_effect_exact_data 0x1000009d3 0 (.rip 0x2e8df) (by decide) (by decide) (by decide))

theorem pinned9d3 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op9d3 wide).off (op9d3 wide).raw := by
  change Slice image 0x9d3 [0x89, 0x05, 0xDF, 0xE8, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op9d9 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x9d9 [0x48, 0x89, 0x75, 0xC8]
    (mov_m64_r64_effect_step_data 0x1000009d9 0x48 (by decide) 6 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x1000009d9 0x48 (by decide) 6 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))

theorem pinned9d9 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op9d9 wide).off (op9d9 wide).raw := by
  change Slice image 0x9d9 [0x48, 0x89, 0x75, 0xC8]
  exact sectionAt (by decide +kernel)

noncomputable def op9dd [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x9dd [0x44, 0x89, 0x45, 0xD0]
    (mov_m32_r32_effect_step_data 0x1000009dd 0x44 (by decide) 0 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
    (mov_m32_r32_effect_exact_data 0x1000009dd 0x44 (by decide) 0 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))

theorem pinned9dd [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op9dd wide).off (op9dd wide).raw := by
  change Slice image 0x9dd [0x44, 0x89, 0x45, 0xD0]
  exact sectionAt (by decide +kernel)

noncomputable def op9e1 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x9e1 [0x89, 0x4D, 0xD4]
    (mov_m32_r32_low_effect_step_data 0x1000009e1 1 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide))
    (mov_m32_r32_low_effect_exact_data 0x1000009e1 1 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide))

theorem pinned9e1 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op9e1 wide).off (op9e1 wide).raw := by
  change Slice image 0x9e1 [0x89, 0x4D, 0xD4]
  exact sectionAt (by decide +kernel)

noncomputable def op9e4 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x9e4 [0xE8, 0x0E, 0x05, 0x00, 0x00]
    (call_rel32_effect_step_data 0x1000009e4 0x50e (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x1000009e4 0x50e (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinned9e4 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op9e4 wide).off (op9e4 wide).raw := by
  change Slice image 0x9e4 [0xE8, 0x0E, 0x05, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def op9e9 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x9e9 [0x8B, 0x45, 0xD4]
    (mov_r32_m32_low_effect_step_data 0x1000009e9 0 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x1000009e9 0 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide))

theorem pinned9e9 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op9e9 wide).off (op9e9 wide).raw := by
  change Slice image 0x9e9 [0x8B, 0x45, 0xD4]
  exact sectionAt (by decide +kernel)

noncomputable def op9ec [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x9ec [0x44, 0x8B, 0x5D, 0xD0]
    (mov_r32_m32_effect_step_data 0x1000009ec 0x44 (by decide) 3 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
    (mov_r32_m32_effect_exact_data 0x1000009ec 0x44 (by decide) 3 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))

theorem pinned9ec [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op9ec wide).off (op9ec wide).raw := by
  change Slice image 0x9ec [0x44, 0x8B, 0x5D, 0xD0]
  exact sectionAt (by decide +kernel)

noncomputable def op9f0 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x9f0 [0x4C, 0x8B, 0x55, 0xC8]
    (mov_r64_m64_effect_step_data 0x1000009f0 0x4c (by decide) 2 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x1000009f0 0x4c (by decide) 2 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))

theorem pinned9f0 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op9f0 wide).off (op9f0 wide).raw := by
  change Slice image 0x9f0 [0x4C, 0x8B, 0x55, 0xC8]
  exact sectionAt (by decide +kernel)

noncomputable def op9f4 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x9f4 [0x4D, 0x39, 0xEC]
    (cmp_r64_r64_effect_step 0x1000009f4 0x4d 0xec (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x1000009f4 0x4d 0xec (by decide) (by decide))

theorem pinned9f4 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op9f4 wide).off (op9f4 wide).raw := by
  change Slice image 0x9f4 [0x4D, 0x39, 0xEC]
  exact sectionAt (by decide +kernel)

noncomputable def op9f7 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x9f7 [0x75, 0x05]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000009f7)
      (jcc_rel8_effect_step 0x1000009f7 5 0x5) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000009f7)
      (jcc_rel8_effect_exact 0x1000009f7 5 0x5) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned9f7 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op9f7 wide).off (op9f7 wide).raw := by
  change Slice image 0x9f7 [0x75, 0x05]
  exact sectionAt (by decide +kernel)

noncomputable def op9f9 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x9f9 [0x83, 0xE0, 0x01]
    (and_r32_imm8_effect_step 0x1000009f9 0xe0 0x1 (by decide) (by decide))
    (and_r32_imm8_effect_exact 0x1000009f9 0xe0 0x1 (by decide) (by decide))

theorem pinned9f9 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op9f9 wide).off (op9f9 wide).raw := by
  change Slice image 0x9f9 [0x83, 0xE0, 0x01]
  exact sectionAt (by decide +kernel)

noncomputable def op9fc [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x9fc [0x74, 0xB3]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000009fc)
      (jcc_rel8_effect_step 0x1000009fc 4 0xb3) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000009fc)
      (jcc_rel8_effect_exact 0x1000009fc 4 0xb3) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinned9fc [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op9fc wide).off (op9fc wide).raw := by
  change Slice image 0x9fc [0x74, 0xB3]
  exact sectionAt (by decide +kernel)

noncomputable def op9fe [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0x9fe [0x44, 0x3B, 0x1D, 0x07, 0xEF, 0x05, 0x00]
    (cmp_r32_m32_rex_effect_step_data 0x1000009fe 0x44 (by decide) 3 (.rip 0x5ef07) (by decide) (by decide) (by decide))
    (cmp_r32_m32_rex_effect_exact_data 0x1000009fe 0x44 (by decide) 3 (.rip 0x5ef07) (by decide) (by decide) (by decide))

theorem pinned9fe [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (op9fe wide).off (op9fe wide).raw := by
  change Slice image 0x9fe [0x44, 0x3B, 0x1D, 0x07, 0xEF, 0x05, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def opa05 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xa05 [0x0F, 0x85, 0x89, 0x00, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000a05)
      (jcc_rel32_effect_step 0x100000a05 5 0x89) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000a05)
      (jcc_rel32_effect_exact 0x100000a05 5 0x89) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinneda05 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opa05 wide).off (opa05 wide).raw := by
  change Slice image 0xa05 [0x0F, 0x85, 0x89, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def opa0b [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xa0b [0x48, 0x8B, 0x0D, 0x96, 0xE8, 0x02, 0x00]
    (mov_r64_m64_effect_step_data 0x100000a0b 0x48 (by decide) 1 (.rip 0x2e896) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x100000a0b 0x48 (by decide) 1 (.rip 0x2e896) (by decide) (by decide) (by decide))

theorem pinneda0b [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opa0b wide).off (opa0b wide).raw := by
  change Slice image 0xa0b [0x48, 0x8B, 0x0D, 0x96, 0xE8, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def opa12 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xa12 [0xB8, 0x00, 0x00, 0x01, 0x00]
    (mov_r32_imm32_effect_step 0x100000a12 0xb8 (by decide) 0x10000)
    (mov_r32_imm32_effect_exact 0x100000a12 0xb8 (by decide) 0x10000)

theorem pinneda12 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opa12 wide).off (opa12 wide).raw := by
  change Slice image 0xa12 [0xB8, 0x00, 0x00, 0x01, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def opa17 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xa17 [0x48, 0x29, 0xC8]
    (sub_r64_r64_effect_step 0x100000a17 0x48 0xc8 (by decide) (by decide))
    (sub_r64_r64_effect_exact 0x100000a17 0x48 0xc8 (by decide) (by decide))

theorem pinneda17 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opa17 wide).off (opa17 wide).raw := by
  change Slice image 0xa17 [0x48, 0x29, 0xC8]
  exact sectionAt (by decide +kernel)

noncomputable def opa1a (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xa1a [0x49, 0x39, 0xC7]
    (cmp_r64_r64_effect_step 0x100000a1a 0x49 0xc7 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x100000a1a 0x49 0xc7 (by decide) (by decide))

theorem pinneda1a (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opa1a wide).off (opa1a wide).raw := by
  change Slice image 0xa1a [0x49, 0x39, 0xC7]
  exact sectionAt (by decide +kernel)

noncomputable def opa1d (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xa1d [0x49, 0x0F, 0x42, 0xC7]
    (StepEffect.atFlags fun c => (cmov_r64_r64_effect_step 0x100000a1d 2 0x49 (by decide) 0xc7 (by decide) c))
    (StepExact.atFlags fun c => (cmov_r64_r64_effect_exact 0x100000a1d 2 0x49 (by decide) 0xc7 (by decide) c))

theorem pinneda1d (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opa1d wide).off (opa1d wide).raw := by
  change Slice image 0xa1d [0x49, 0x0F, 0x42, 0xC7]
  exact sectionAt (by decide +kernel)

noncomputable def opa21 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xa21 [0x48, 0x85, 0xC0]
    (test_r64_r64_effect_step 0x100000a21 0x48 0xc0 (by decide) (by decide))
    (test_r64_r64_effect_exact 0x100000a21 0x48 0xc0 (by decide) (by decide))

theorem pinneda21 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opa21 wide).off (opa21 wide).raw := by
  change Slice image 0xa21 [0x48, 0x85, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def opa24 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xa24 [0x4C, 0x8D, 0x0D, 0xF5, 0xE8, 0x04, 0x00]
    (lea_r64_effect_step 0x100000a24 0x4c (by decide) 1 (.rip 0x4e8f5) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100000a24 0x4c (by decide) 1 (.rip 0x4e8f5) (by decide) (by decide) (by decide))

theorem pinneda24 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opa24 wide).off (opa24 wide).raw := by
  change Slice image 0xa24 [0x4C, 0x8D, 0x0D, 0xF5, 0xE8, 0x04, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def opa2b [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xa2b [0x74, 0x27]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000a2b)
      (jcc_rel8_effect_step 0x100000a2b 4 0x27) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000a2b)
      (jcc_rel8_effect_exact 0x100000a2b 4 0x27) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinneda2b [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opa2b wide).off (opa2b wide).raw := by
  change Slice image 0xa2b [0x74, 0x27]
  exact sectionAt (by decide +kernel)

noncomputable def opa2d (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xa2d [0x4D, 0x01, 0xEA]
    (add_r64_r64_effect_step 0x100000a2d 0x4d 0xea (by decide) (by decide))
    (add_r64_r64_effect_exact 0x100000a2d 0x4d 0xea (by decide) (by decide))

theorem pinneda2d (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opa2d wide).off (opa2d wide).raw := by
  change Slice image 0xa2d [0x4D, 0x01, 0xEA]
  exact sectionAt (by decide +kernel)

noncomputable def opa30 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xa30 [0x48, 0x8B, 0x15, 0x79, 0xE8, 0x02, 0x00]
    (mov_r64_m64_effect_step_data 0x100000a30 0x48 (by decide) 2 (.rip 0x2e879) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x100000a30 0x48 (by decide) 2 (.rip 0x2e879) (by decide) (by decide) (by decide))

theorem pinneda30 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opa30 wide).off (opa30 wide).raw := by
  change Slice image 0xa30 [0x48, 0x8B, 0x15, 0x79, 0xE8, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def opa37 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xa37 [0x48, 0x01, 0xCA]
    (add_r64_r64_effect_step 0x100000a37 0x48 0xca (by decide) (by decide))
    (add_r64_r64_effect_exact 0x100000a37 0x48 0xca (by decide) (by decide))

theorem pinneda37 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opa37 wide).off (opa37 wide).raw := by
  change Slice image 0xa37 [0x48, 0x01, 0xCA]
  exact sectionAt (by decide +kernel)

noncomputable def opa3a (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xa3a [0x31, 0xF6]
    (xor_r32_r32_effect_step 0x100000a3a 0xf6 (by decide))
    (xor_r32_r32_effect_exact 0x100000a3a 0xf6 (by decide))

theorem pinneda3a (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opa3a wide).off (opa3a wide).raw := by
  change Slice image 0xa3a [0x31, 0xF6]
  exact sectionAt (by decide +kernel)

noncomputable def opa3c [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xa3c [0x41, 0x8A, 0x3C, 0x32]
    (mov_r8_m8_rex_effect_step_data 0x100000a3c 0x41 (by decide) 7 (.sib 10 (some 6) 0 .none) (by decide) (by decide) (by decide))
    (mov_r8_m8_rex_effect_exact_data 0x100000a3c 0x41 (by decide) 7 (.sib 10 (some 6) 0 .none) (by decide) (by decide) (by decide))

theorem pinneda3c [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opa3c wide).off (opa3c wide).raw := by
  change Slice image 0xa3c [0x41, 0x8A, 0x3C, 0x32]
  exact sectionAt (by decide +kernel)

noncomputable def opa40 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xa40 [0x44, 0x8D, 0x04, 0x32]
    (lea_r32_rex_effect_step 0x100000a40 0x44 (by decide) 0 (.sib 2 (some 6) 0 .none) (by decide) (by decide) (by decide))
    (lea_r32_rex_effect_exact 0x100000a40 0x44 (by decide) 0 (.sib 2 (some 6) 0 .none) (by decide) (by decide) (by decide))

theorem pinneda40 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opa40 wide).off (opa40 wide).raw := by
  change Slice image 0xa40 [0x44, 0x8D, 0x04, 0x32]
  exact sectionAt (by decide +kernel)

noncomputable def opa44 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xa44 [0x45, 0x0F, 0xB7, 0xC0]
    (movzx_r32_r16_rex_effect_step 0x100000a44 0x45 (by decide) 0xc0 (by decide))
    (movzx_r32_r16_rex_effect_exact 0x100000a44 0x45 (by decide) 0xc0 (by decide))

theorem pinneda44 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opa44 wide).off (opa44 wide).raw := by
  change Slice image 0xa44 [0x45, 0x0F, 0xB7, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def opa48 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xa48 [0x43, 0x88, 0x3C, 0x08]
    (mov_m8_r8_rex_effect_step_data 0x100000a48 0x43 (by decide) 7 (.sib 8 (some 9) 0 .none) (by decide) (by decide) (by decide))
    (mov_m8_r8_rex_effect_exact_data 0x100000a48 0x43 (by decide) 7 (.sib 8 (some 9) 0 .none) (by decide) (by decide) (by decide))

theorem pinneda48 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opa48 wide).off (opa48 wide).raw := by
  change Slice image 0xa48 [0x43, 0x88, 0x3C, 0x08]
  exact sectionAt (by decide +kernel)

noncomputable def opa4c (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xa4c [0x48, 0xFF, 0xC6]
    (inc_r64_effect_step 0x100000a4c 0x48 0xc6 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x100000a4c 0x48 0xc6 (by decide) (by decide) (by decide))

theorem pinneda4c (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opa4c wide).off (opa4c wide).raw := by
  change Slice image 0xa4c [0x48, 0xFF, 0xC6]
  exact sectionAt (by decide +kernel)

noncomputable def opa4f (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xa4f [0x48, 0x39, 0xF0]
    (cmp_r64_r64_effect_step 0x100000a4f 0x48 0xf0 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x100000a4f 0x48 0xf0 (by decide) (by decide))

theorem pinneda4f (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opa4f wide).off (opa4f wide).raw := by
  change Slice image 0xa4f [0x48, 0x39, 0xF0]
  exact sectionAt (by decide +kernel)

noncomputable def opa52 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xa52 [0x75, 0xE8]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000a52)
      (jcc_rel8_effect_step 0x100000a52 5 0xe8) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000a52)
      (jcc_rel8_effect_exact 0x100000a52 5 0xe8) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinneda52 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opa52 wide).off (opa52 wide).raw := by
  change Slice image 0xa52 [0x75, 0xE8]
  exact sectionAt (by decide +kernel)

noncomputable def opa54 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xa54 [0x48, 0x01, 0xC1]
    (add_r64_r64_effect_step 0x100000a54 0x48 0xc1 (by decide) (by decide))
    (add_r64_r64_effect_exact 0x100000a54 0x48 0xc1 (by decide) (by decide))

theorem pinneda54 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opa54 wide).off (opa54 wide).raw := by
  change Slice image 0xa54 [0x48, 0x01, 0xC1]
  exact sectionAt (by decide +kernel)

noncomputable def opa57 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xa57 [0x48, 0x89, 0x0D, 0x4A, 0xE8, 0x02, 0x00]
    (mov_m64_r64_effect_step_data 0x100000a57 0x48 (by decide) 1 (.rip 0x2e84a) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x100000a57 0x48 (by decide) 1 (.rip 0x2e84a) (by decide) (by decide) (by decide))

theorem pinneda57 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opa57 wide).off (opa57 wide).raw := by
  change Slice image 0xa57 [0x48, 0x89, 0x0D, 0x4A, 0xE8, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def opa5e (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xa5e [0x41, 0x01, 0xC3]
    (add_r32_r32_rex_effect_step 0x100000a5e 0x41 0xc3 (by decide) (by decide))
    (add_r32_r32_rex_effect_exact 0x100000a5e 0x41 0xc3 (by decide) (by decide))

theorem pinneda5e (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opa5e wide).off (opa5e wide).raw := by
  change Slice image 0xa5e [0x41, 0x01, 0xC3]
  exact sectionAt (by decide +kernel)

noncomputable def opa61 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xa61 [0x44, 0x89, 0x1D, 0xA4, 0xEE, 0x05, 0x00]
    (mov_m32_r32_effect_step_data 0x100000a61 0x44 (by decide) 3 (.rip 0x5eea4) (by decide) (by decide) (by decide))
    (mov_m32_r32_effect_exact_data 0x100000a61 0x44 (by decide) 3 (.rip 0x5eea4) (by decide) (by decide) (by decide))

theorem pinneda61 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opa61 wide).off (opa61 wide).raw := by
  change Slice image 0xa61 [0x44, 0x89, 0x1D, 0xA4, 0xEE, 0x05, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def opa68 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xa68 [0x48, 0x01, 0x05, 0x99, 0xE8, 0x02, 0x00]
    (add_m64_r64_effect_step_data 0x100000a68 0x48 (by decide) 0 (.rip 0x2e899) (by decide) (by decide) (by decide))
    (add_m64_r64_effect_exact_data 0x100000a68 0x48 (by decide) 0 (.rip 0x2e899) (by decide) (by decide) (by decide))

theorem pinneda68 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opa68 wide).off (opa68 wide).raw := by
  change Slice image 0xa68 [0x48, 0x01, 0x05, 0x99, 0xE8, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def opa6f [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xa6f [0xF6, 0x45, 0xD4, 0x01]
    (test_m8_imm8_effect_step_data 0x100000a6f (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide) 0x1)
    (test_m8_imm8_effect_exact_data 0x100000a6f (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide) 0x1)

theorem pinneda6f [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opa6f wide).off (opa6f wide).raw := by
  change Slice image 0xa6f [0xF6, 0x45, 0xD4, 0x01]
  exact sectionAt (by decide +kernel)

noncomputable def opa73 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xa73 [0x74, 0x26]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000a73)
      (jcc_rel8_effect_step 0x100000a73 4 0x26) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000a73)
      (jcc_rel8_effect_exact 0x100000a73 4 0x26) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinneda73 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opa73 wide).off (opa73 wide).raw := by
  change Slice image 0xa73 [0x74, 0x26]
  exact sectionAt (by decide +kernel)

noncomputable def opa75 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xa75 [0x83, 0x3D, 0x48, 0xE8, 0x02, 0x00, 0x02]
    (cmp_m32_imm8_effect_step_data 0x100000a75 (.rip 0x2e848) (by decide) (by decide) (by decide) 0x2)
    (cmp_m32_imm8_effect_exact_data 0x100000a75 (.rip 0x2e848) (by decide) (by decide) (by decide) 0x2)

theorem pinneda75 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opa75 wide).off (opa75 wide).raw := by
  change Slice image 0xa75 [0x83, 0x3D, 0x48, 0xE8, 0x02, 0x00, 0x02]
  exact sectionAt (by decide +kernel)

noncomputable def opa7c [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xa7c [0x75, 0x1D]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000a7c)
      (jcc_rel8_effect_step 0x100000a7c 5 0x1d) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000a7c)
      (jcc_rel8_effect_exact 0x100000a7c 5 0x1d) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinneda7c [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opa7c wide).off (opa7c wide).raw := by
  change Slice image 0xa7c [0x75, 0x1D]
  exact sectionAt (by decide +kernel)

noncomputable def opa7e (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xa7e [0x41, 0xFF, 0xC3]
    (inc_r32_rex_effect_step 0x100000a7e 0x41 0xc3 (by decide) (by decide) (by decide))
    (inc_r32_rex_effect_exact 0x100000a7e 0x41 0xc3 (by decide) (by decide) (by decide))

theorem pinneda7e (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opa7e wide).off (opa7e wide).raw := by
  change Slice image 0xa7e [0x41, 0xFF, 0xC3]
  exact sectionAt (by decide +kernel)

noncomputable def opa81 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xa81 [0x44, 0x89, 0x1D, 0x84, 0xEE, 0x05, 0x00]
    (mov_m32_r32_effect_step_data 0x100000a81 0x44 (by decide) 3 (.rip 0x5ee84) (by decide) (by decide) (by decide))
    (mov_m32_r32_effect_exact_data 0x100000a81 0x44 (by decide) 3 (.rip 0x5ee84) (by decide) (by decide) (by decide))

theorem pinneda81 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opa81 wide).off (opa81 wide).raw := by
  change Slice image 0xa81 [0x44, 0x89, 0x1D, 0x84, 0xEE, 0x05, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def opa88 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xa88 [0xC7, 0x05, 0x32, 0xE8, 0x02, 0x00, 0x03, 0x00, 0x00, 0x00]
    (mov_m32_imm32_effect_step_data 0x100000a88 (.rip 0x2e832) (by decide) (by decide) (by decide) 0x3)
    (mov_m32_imm32_effect_exact_data 0x100000a88 (.rip 0x2e832) (by decide) (by decide) (by decide) 0x3)

theorem pinneda88 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opa88 wide).off (opa88 wide).raw := by
  change Slice image 0xa88 [0xC7, 0x05, 0x32, 0xE8, 0x02, 0x00, 0x03, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def opa92 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xa92 [0xEB, 0x07]
    (jmp_rel8_effect_step_data 0x100000a92 0x7 (Nat.lt_of_lt_of_le (by decide) wide))
    (jmp_rel8_effect_exact_data 0x100000a92 0x7 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinneda92 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opa92 wide).off (opa92 wide).raw := by
  change Slice image 0xa92 [0xEB, 0x07]
  exact sectionAt (by decide +kernel)

noncomputable def opa94 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xa94 [0x48, 0xFF, 0x05, 0x5D, 0xE8, 0x02, 0x00]
    (inc_m64_effect_step_data 0x100000a94 0x48 (by decide) (.rip 0x2e85d) (by decide) (by decide) (by decide))
    (inc_m64_effect_exact_data 0x100000a94 0x48 (by decide) (.rip 0x2e85d) (by decide) (by decide) (by decide))

theorem pinneda94 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opa94 wide).off (opa94 wide).raw := by
  change Slice image 0xa94 [0x48, 0xFF, 0x05, 0x5D, 0xE8, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def opa9b [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xa9b [0x8B, 0x3D, 0x1B, 0xE8, 0x02, 0x00]
    (mov_r32_m32_low_effect_step_data 0x100000a9b 7 (.rip 0x2e81b) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x100000a9b 7 (.rip 0x2e81b) (by decide) (by decide) (by decide))

theorem pinneda9b [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opa9b wide).off (opa9b wide).raw := by
  change Slice image 0xa9b [0x8B, 0x3D, 0x1B, 0xE8, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def opaa1 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xaa1 [0xBE, 0x10, 0x00, 0x00, 0x00]
    (mov_r32_imm32_effect_step 0x100000aa1 0xbe (by decide) 0x10)
    (mov_r32_imm32_effect_exact 0x100000aa1 0xbe (by decide) 0x10)

theorem pinnedaa1 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opaa1 wide).off (opaa1 wide).raw := by
  change Slice image 0xaa1 [0xBE, 0x10, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def opaa6 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xaa6 [0x31, 0xD2]
    (xor_r32_r32_effect_step 0x100000aa6 0xd2 (by decide))
    (xor_r32_r32_effect_exact 0x100000aa6 0xd2 (by decide))

theorem pinnedaa6 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opaa6 wide).off (opaa6 wide).raw := by
  change Slice image 0xaa6 [0x31, 0xD2]
  exact sectionAt (by decide +kernel)

noncomputable def opaa8 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xaa8 [0x31, 0xC9]
    (xor_r32_r32_effect_step 0x100000aa8 0xc9 (by decide))
    (xor_r32_r32_effect_exact 0x100000aa8 0xc9 (by decide))

theorem pinnedaa8 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opaa8 wide).off (opaa8 wide).raw := by
  change Slice image 0xaa8 [0x31, 0xC9]
  exact sectionAt (by decide +kernel)

noncomputable def opaaa [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xaaa [0xE8, 0x45, 0xF9, 0xFF, 0xFF]
    (call_rel32_effect_step_data 0x100000aaa 0xfffff945 (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x100000aaa 0xfffff945 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinnedaaa [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opaaa wide).off (opaaa wide).raw := by
  change Slice image 0xaaa [0xE8, 0x45, 0xF9, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def opaaf (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xaaf [0x85, 0xC0]
    (test_r32_r32_effect_step 0x100000aaf 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x100000aaf 0xc0 (by decide))

theorem pinnedaaf (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opaaf wide).off (opaaf wide).raw := by
  change Slice image 0xaaf [0x85, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def opab1 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xab1 [0x0F, 0x89, 0xFA, 0xFE, 0xFF, 0xFF]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000ab1)
      (jcc_rel32_effect_step 0x100000ab1 9 0xfffffefa) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000ab1)
      (jcc_rel32_effect_exact 0x100000ab1 9 0xfffffefa) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinnedab1 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opab1 wide).off (opab1 wide).raw := by
  change Slice image 0xab1 [0x0F, 0x89, 0xFA, 0xFE, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def opab7 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xab7 [0xEB, 0x62]
    (jmp_rel8_effect_step_data 0x100000ab7 0x62 (Nat.lt_of_lt_of_le (by decide) wide))
    (jmp_rel8_effect_exact_data 0x100000ab7 0x62 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinnedab7 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opab7 wide).off (opab7 wide).raw := by
  change Slice image 0xab7 [0xEB, 0x62]
  exact sectionAt (by decide +kernel)

noncomputable def opab9 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xab9 [0x8B, 0x05, 0x01, 0xE8, 0x02, 0x00]
    (mov_r32_m32_low_effect_step_data 0x100000ab9 0 (.rip 0x2e801) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x100000ab9 0 (.rip 0x2e801) (by decide) (by decide) (by decide))

theorem pinnedab9 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opab9 wide).off (opab9 wide).raw := by
  change Slice image 0xab9 [0x8B, 0x05, 0x01, 0xE8, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def opabf [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xabf [0x3B, 0x05, 0xF7, 0xE7, 0x02, 0x00]
    (cmp_r32_m32_effect_step_data 0x100000abf 0 (.rip 0x2e7f7) (by decide) (by decide) (by decide))
    (cmp_r32_m32_effect_exact_data 0x100000abf 0 (.rip 0x2e7f7) (by decide) (by decide) (by decide))

theorem pinnedabf [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opabf wide).off (opabf wide).raw := by
  change Slice image 0xabf [0x3B, 0x05, 0xF7, 0xE7, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def opac5 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xac5 [0x0F, 0x84, 0xB0, 0x00, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000ac5)
      (jcc_rel32_effect_step 0x100000ac5 4 0xb0) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000ac5)
      (jcc_rel32_effect_exact 0x100000ac5 4 0xb0) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinnedac5 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opac5 wide).off (opac5 wide).raw := by
  change Slice image 0xac5 [0x0F, 0x84, 0xB0, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def opacb [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xacb [0xE8, 0x94, 0xF6, 0xFF, 0xFF]
    (call_rel32_effect_step_data 0x100000acb 0xfffff694 (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x100000acb 0xfffff694 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinnedacb [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opacb wide).off (opacb wide).raw := by
  change Slice image 0xacb [0xE8, 0x94, 0xF6, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def opad0 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xad0 [0x48, 0x3B, 0x05, 0x39, 0xF6, 0x05, 0x00]
    (cmp_r64_m64_effect_step_data 0x100000ad0 0x48 (by decide) 0 (.rip 0x5f639) (by decide) (by decide) (by decide))
    (cmp_r64_m64_effect_exact_data 0x100000ad0 0x48 (by decide) 0 (.rip 0x5f639) (by decide) (by decide) (by decide))

theorem pinnedad0 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opad0 wide).off (opad0 wide).raw := by
  change Slice image 0xad0 [0x48, 0x3B, 0x05, 0x39, 0xF6, 0x05, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def opad7 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xad7 [0x0F, 0x82, 0x9E, 0x00, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000ad7)
      (jcc_rel32_effect_step 0x100000ad7 2 0x9e) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000ad7)
      (jcc_rel32_effect_exact 0x100000ad7 2 0x9e) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinnedad7 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opad7 wide).off (opad7 wide).raw := by
  change Slice image 0xad7 [0x0F, 0x82, 0x9E, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def opadd [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xadd [0x8B, 0x05, 0xE5, 0xE7, 0x02, 0x00]
    (mov_r32_m32_low_effect_step_data 0x100000add 0 (.rip 0x2e7e5) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x100000add 0 (.rip 0x2e7e5) (by decide) (by decide) (by decide))

theorem pinnedadd [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opadd wide).off (opadd wide).raw := by
  change Slice image 0xadd [0x8B, 0x05, 0xE5, 0xE7, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def opae3 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xae3 [0x8D, 0x48, 0x01]
    (lea_r32_effect_step 0x100000ae3 1 (.base 0 (.d8 0x1)) (by decide) (by decide) (by decide))
    (lea_r32_effect_exact 0x100000ae3 1 (.base 0 (.d8 0x1)) (by decide) (by decide) (by decide))

theorem pinnedae3 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opae3 wide).off (opae3 wide).raw := by
  change Slice image 0xae3 [0x8D, 0x48, 0x01]
  exact sectionAt (by decide +kernel)

noncomputable def opae6 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xae6 [0x89, 0x0D, 0xDC, 0xE7, 0x02, 0x00]
    (mov_m32_r32_low_effect_step_data 0x100000ae6 1 (.rip 0x2e7dc) (by decide) (by decide) (by decide))
    (mov_m32_r32_low_effect_exact_data 0x100000ae6 1 (.rip 0x2e7dc) (by decide) (by decide) (by decide))

theorem pinnedae6 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opae6 wide).off (opae6 wide).raw := by
  change Slice image 0xae6 [0x89, 0x0D, 0xDC, 0xE7, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def opaec (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xaec [0x83, 0xF8, 0x0C]
    (cmp_r32_imm8_effect_step 0x100000aec 0xf8 0xc (by decide) (by decide))
    (cmp_r32_imm8_effect_exact 0x100000aec 0xf8 0xc (by decide) (by decide))

theorem pinnedaec (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opaec wide).off (opaec wide).raw := by
  change Slice image 0xaec [0x83, 0xF8, 0x0C]
  exact sectionAt (by decide +kernel)

noncomputable def opaef [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xaef [0x7C, 0x3E]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000aef)
      (jcc_rel8_effect_step 0x100000aef 12 0x3e) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000aef)
      (jcc_rel8_effect_exact 0x100000aef 12 0x3e) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinnedaef [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opaef wide).off (opaef wide).raw := by
  change Slice image 0xaef [0x7C, 0x3E]
  exact sectionAt (by decide +kernel)

noncomputable def opaf1 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xaf1 [0x48, 0x8D, 0x05, 0x3E, 0x6B, 0x02, 0x00]
    (lea_r64_effect_step 0x100000af1 0x48 (by decide) 0 (.rip 0x26b3e) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100000af1 0x48 (by decide) 0 (.rip 0x26b3e) (by decide) (by decide) (by decide))

theorem pinnedaf1 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opaf1 wide).off (opaf1 wide).raw := by
  change Slice image 0xaf1 [0x48, 0x8D, 0x05, 0x3E, 0x6B, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def opaf8 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xaf8 [0xEB, 0x10]
    (jmp_rel8_effect_step_data 0x100000af8 0x10 (Nat.lt_of_lt_of_le (by decide) wide))
    (jmp_rel8_effect_exact_data 0x100000af8 0x10 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinnedaf8 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opaf8 wide).off (opaf8 wide).raw := by
  change Slice image 0xaf8 [0xEB, 0x10]
  exact sectionAt (by decide +kernel)

noncomputable def opafa (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xafa [0x48, 0x8D, 0x05, 0xB3, 0x69, 0x02, 0x00]
    (lea_r64_effect_step 0x100000afa 0x48 (by decide) 0 (.rip 0x269b3) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100000afa 0x48 (by decide) 0 (.rip 0x269b3) (by decide) (by decide) (by decide))

theorem pinnedafa (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opafa wide).off (opafa wide).raw := by
  change Slice image 0xafa [0x48, 0x8D, 0x05, 0xB3, 0x69, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def opb01 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xb01 [0xEB, 0x07]
    (jmp_rel8_effect_step_data 0x100000b01 0x7 (Nat.lt_of_lt_of_le (by decide) wide))
    (jmp_rel8_effect_exact_data 0x100000b01 0x7 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinnedb01 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opb01 wide).off (opb01 wide).raw := by
  change Slice image 0xb01 [0xEB, 0x07]
  exact sectionAt (by decide +kernel)

noncomputable def opb03 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xb03 [0x48, 0x8D, 0x05, 0xC5, 0x6C, 0x02, 0x00]
    (lea_r64_effect_step 0x100000b03 0x48 (by decide) 0 (.rip 0x26cc5) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100000b03 0x48 (by decide) 0 (.rip 0x26cc5) (by decide) (by decide) (by decide))

theorem pinnedb03 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opb03 wide).off (opb03 wide).raw := by
  change Slice image 0xb03 [0x48, 0x8D, 0x05, 0xC5, 0x6C, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def opb0a [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xb0a [0x48, 0x89, 0x05, 0xEF, 0xD4, 0x02, 0x00]
    (mov_m64_r64_effect_step_data 0x100000b0a 0x48 (by decide) 0 (.rip 0x2d4ef) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x100000b0a 0x48 (by decide) 0 (.rip 0x2d4ef) (by decide) (by decide) (by decide))

theorem pinnedb0a [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opb0a wide).off (opb0a wide).raw := by
  change Slice image 0xb0a [0x48, 0x89, 0x05, 0xEF, 0xD4, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def opb11 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xb11 [0xC7, 0x05, 0xA9, 0xE7, 0x02, 0x00, 0x04, 0x00, 0x00, 0x00]
    (mov_m32_imm32_effect_step_data 0x100000b11 (.rip 0x2e7a9) (by decide) (by decide) (by decide) 0x4)
    (mov_m32_imm32_effect_exact_data 0x100000b11 (.rip 0x2e7a9) (by decide) (by decide) (by decide) 0x4)

theorem pinnedb11 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opb11 wide).off (opb11 wide).raw := by
  change Slice image 0xb11 [0xC7, 0x05, 0xA9, 0xE7, 0x02, 0x00, 0x04, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def opb1b (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xb1b [0xB8, 0xFF, 0xFF, 0xFF, 0xFF]
    (mov_r32_imm32_effect_step 0x100000b1b 0xb8 (by decide) 0xffffffff)
    (mov_r32_imm32_effect_exact 0x100000b1b 0xb8 (by decide) 0xffffffff)

theorem pinnedb1b (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opb1b wide).off (opb1b wide).raw := by
  change Slice image 0xb1b [0xB8, 0xFF, 0xFF, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def opb20 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xb20 [0x48, 0x83, 0xC4, 0x18]
    (add_r64_imm8_effect_step 0x100000b20 0x48 0xc4 0x18 (by decide) (by decide) (by decide))
    (add_r64_imm8_effect_exact 0x100000b20 0x48 0xc4 0x18 (by decide) (by decide) (by decide))

theorem pinnedb20 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opb20 wide).off (opb20 wide).raw := by
  change Slice image 0xb20 [0x48, 0x83, 0xC4, 0x18]
  exact sectionAt (by decide +kernel)

noncomputable def opb24 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xb24 [0x5B]
    (pop_r64_effect_step_data 0x100000b24 0x5b (by decide) (by decide))
    (pop_r64_effect_exact_data 0x100000b24 0x5b (by decide))

theorem pinnedb24 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opb24 wide).off (opb24 wide).raw := by
  change Slice image 0xb24 [0x5B]
  exact sectionAt (by decide +kernel)

noncomputable def opb25 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xb25 [0x41, 0x5C]
    (pop_r64_rex_effect_step_data 0x100000b25 0x41 0x5c (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x100000b25 0x41 0x5c (by decide) (by decide))

theorem pinnedb25 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opb25 wide).off (opb25 wide).raw := by
  change Slice image 0xb25 [0x41, 0x5C]
  exact sectionAt (by decide +kernel)

noncomputable def opb27 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xb27 [0x41, 0x5D]
    (pop_r64_rex_effect_step_data 0x100000b27 0x41 0x5d (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x100000b27 0x41 0x5d (by decide) (by decide))

theorem pinnedb27 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opb27 wide).off (opb27 wide).raw := by
  change Slice image 0xb27 [0x41, 0x5D]
  exact sectionAt (by decide +kernel)

noncomputable def opb29 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xb29 [0x41, 0x5E]
    (pop_r64_rex_effect_step_data 0x100000b29 0x41 0x5e (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x100000b29 0x41 0x5e (by decide) (by decide))

theorem pinnedb29 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opb29 wide).off (opb29 wide).raw := by
  change Slice image 0xb29 [0x41, 0x5E]
  exact sectionAt (by decide +kernel)

noncomputable def opb2b [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xb2b [0x41, 0x5F]
    (pop_r64_rex_effect_step_data 0x100000b2b 0x41 0x5f (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x100000b2b 0x41 0x5f (by decide) (by decide))

theorem pinnedb2b [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opb2b wide).off (opb2b wide).raw := by
  change Slice image 0xb2b [0x41, 0x5F]
  exact sectionAt (by decide +kernel)

noncomputable def opb2d [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xb2d [0x5D]
    (pop_r64_effect_step_data 0x100000b2d 0x5d (by decide) (by decide))
    (pop_r64_effect_exact_data 0x100000b2d 0x5d (by decide))

theorem pinnedb2d [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opb2d wide).off (opb2d wide).raw := by
  change Slice image 0xb2d [0x5D]
  exact sectionAt (by decide +kernel)

noncomputable def opb2e [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xb2e [0xC3]
    (ret_effect_step_data 0x100000b2e)
    (ret_effect_exact_data 0x100000b2e)

theorem pinnedb2e [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opb2e wide).off (opb2e wide).raw := by
  change Slice image 0xb2e [0xC3]
  exact sectionAt (by decide +kernel)

noncomputable def opb2f [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xb2f [0x48, 0xFF, 0x05, 0xBA, 0xE7, 0x02, 0x00]
    (inc_m64_effect_step_data 0x100000b2f 0x48 (by decide) (.rip 0x2e7ba) (by decide) (by decide) (by decide))
    (inc_m64_effect_exact_data 0x100000b2f 0x48 (by decide) (.rip 0x2e7ba) (by decide) (by decide) (by decide))

theorem pinnedb2f [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opb2f wide).off (opb2f wide).raw := by
  change Slice image 0xb2f [0x48, 0xFF, 0x05, 0xBA, 0xE7, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def opb36 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xb36 [0x8B, 0x05, 0x84, 0xE7, 0x02, 0x00]
    (mov_r32_m32_low_effect_step_data 0x100000b36 0 (.rip 0x2e784) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x100000b36 0 (.rip 0x2e784) (by decide) (by decide) (by decide))

theorem pinnedb36 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opb36 wide).off (opb36 wide).raw := by
  change Slice image 0xb36 [0x8B, 0x05, 0x84, 0xE7, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def opb3c [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xb3c [0x89, 0x05, 0x7A, 0xE7, 0x02, 0x00]
    (mov_m32_r32_low_effect_step_data 0x100000b3c 0 (.rip 0x2e77a) (by decide) (by decide) (by decide))
    (mov_m32_r32_low_effect_exact_data 0x100000b3c 0 (.rip 0x2e77a) (by decide) (by decide) (by decide))

theorem pinnedb3c [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opb3c wide).off (opb3c wide).raw := by
  change Slice image 0xb3c [0x89, 0x05, 0x7A, 0xE7, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def opb42 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xb42 [0x48, 0x8B, 0x05, 0x87, 0xE7, 0x02, 0x00]
    (mov_r64_m64_effect_step_data 0x100000b42 0x48 (by decide) 0 (.rip 0x2e787) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x100000b42 0x48 (by decide) 0 (.rip 0x2e787) (by decide) (by decide) (by decide))

theorem pinnedb42 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opb42 wide).off (opb42 wide).raw := by
  change Slice image 0xb42 [0x48, 0x8B, 0x05, 0x87, 0xE7, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def opb49 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xb49 [0x48, 0x01, 0xC0]
    (add_r64_r64_effect_step 0x100000b49 0x48 0xc0 (by decide) (by decide))
    (add_r64_r64_effect_exact 0x100000b49 0x48 0xc0 (by decide) (by decide))

theorem pinnedb49 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opb49 wide).off (opb49 wide).raw := by
  change Slice image 0xb49 [0x48, 0x01, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def opb4c (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xb4c [0xB9, 0x00, 0x28, 0x6B, 0xEE]
    (mov_r32_imm32_effect_step 0x100000b4c 0xb9 (by decide) 0xee6b2800)
    (mov_r32_imm32_effect_exact 0x100000b4c 0xb9 (by decide) 0xee6b2800)

theorem pinnedb4c (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opb4c wide).off (opb4c wide).raw := by
  change Slice image 0xb4c [0xB9, 0x00, 0x28, 0x6B, 0xEE]
  exact sectionAt (by decide +kernel)

noncomputable def opb51 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xb51 [0x48, 0x39, 0xC8]
    (cmp_r64_r64_effect_step 0x100000b51 0x48 0xc8 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x100000b51 0x48 0xc8 (by decide) (by decide))

theorem pinnedb51 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opb51 wide).off (opb51 wide).raw := by
  change Slice image 0xb51 [0x48, 0x39, 0xC8]
  exact sectionAt (by decide +kernel)

noncomputable def opb54 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xb54 [0x48, 0x0F, 0x43, 0xC1]
    (StepEffect.atFlags fun c => (cmov_r64_r64_effect_step 0x100000b54 3 0x48 (by decide) 0xc1 (by decide) c))
    (StepExact.atFlags fun c => (cmov_r64_r64_effect_exact 0x100000b54 3 0x48 (by decide) 0xc1 (by decide) c))

theorem pinnedb54 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opb54 wide).off (opb54 wide).raw := by
  change Slice image 0xb54 [0x48, 0x0F, 0x43, 0xC1]
  exact sectionAt (by decide +kernel)

noncomputable def opb58 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xb58 [0x48, 0x89, 0x05, 0x71, 0xE7, 0x02, 0x00]
    (mov_m64_r64_effect_step_data 0x100000b58 0x48 (by decide) 0 (.rip 0x2e771) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x100000b58 0x48 (by decide) 0 (.rip 0x2e771) (by decide) (by decide) (by decide))

theorem pinnedb58 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opb58 wide).off (opb58 wide).raw := by
  change Slice image 0xb58 [0x48, 0x89, 0x05, 0x71, 0xE7, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def opb5f [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xb5f [0xE8, 0x00, 0xF6, 0xFF, 0xFF]
    (call_rel32_effect_step_data 0x100000b5f 0xfffff600 (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x100000b5f 0xfffff600 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinnedb5f [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opb5f wide).off (opb5f wide).raw := by
  change Slice image 0xb5f [0xE8, 0x00, 0xF6, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def opb64 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xb64 [0x48, 0x03, 0x05, 0x65, 0xE7, 0x02, 0x00]
    (add_r64_m64_effect_step_data 0x100000b64 0x48 (by decide) 0 (.rip 0x2e765) (by decide) (by decide) (by decide))
    (add_r64_m64_effect_exact_data 0x100000b64 0x48 (by decide) 0 (.rip 0x2e765) (by decide) (by decide) (by decide))

theorem pinnedb64 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opb64 wide).off (opb64 wide).raw := by
  change Slice image 0xb64 [0x48, 0x03, 0x05, 0x65, 0xE7, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def opb6b [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xb6b [0x48, 0x89, 0x05, 0x9E, 0xF5, 0x05, 0x00]
    (mov_m64_r64_effect_step_data 0x100000b6b 0x48 (by decide) 0 (.rip 0x5f59e) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x100000b6b 0x48 (by decide) 0 (.rip 0x5f59e) (by decide) (by decide) (by decide))

theorem pinnedb6b [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opb6b wide).off (opb6b wide).raw := by
  change Slice image 0xb6b [0x48, 0x89, 0x05, 0x9E, 0xF5, 0x05, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def opb72 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xb72 [0xE8, 0x74, 0x01, 0x00, 0x00]
    (call_rel32_effect_step_data 0x100000b72 0x174 (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x100000b72 0x174 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinnedb72 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opb72 wide).off (opb72 wide).raw := by
  change Slice image 0xb72 [0xE8, 0x74, 0x01, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def opb77 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xb77 [0x85, 0xC0]
    (test_r32_r32_effect_step 0x100000b77 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x100000b77 0xc0 (by decide))

theorem pinnedb77 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opb77 wide).off (opb77 wide).raw := by
  change Slice image 0xb77 [0x85, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def opb79 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xb79 [0x78, 0xA0]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000b79)
      (jcc_rel8_effect_step 0x100000b79 8 0xa0) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000b79)
      (jcc_rel8_effect_exact 0x100000b79 8 0xa0) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinnedb79 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opb79 wide).off (opb79 wide).raw := by
  change Slice image 0xb79 [0x78, 0xA0]
  exact sectionAt (by decide +kernel)

noncomputable def opb7b (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xb7b [0x48, 0x83, 0xC4, 0x18]
    (add_r64_imm8_effect_step 0x100000b7b 0x48 0xc4 0x18 (by decide) (by decide) (by decide))
    (add_r64_imm8_effect_exact 0x100000b7b 0x48 0xc4 0x18 (by decide) (by decide) (by decide))

theorem pinnedb7b (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opb7b wide).off (opb7b wide).raw := by
  change Slice image 0xb7b [0x48, 0x83, 0xC4, 0x18]
  exact sectionAt (by decide +kernel)

noncomputable def opb7f [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xb7f [0x5B]
    (pop_r64_effect_step_data 0x100000b7f 0x5b (by decide) (by decide))
    (pop_r64_effect_exact_data 0x100000b7f 0x5b (by decide))

theorem pinnedb7f [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opb7f wide).off (opb7f wide).raw := by
  change Slice image 0xb7f [0x5B]
  exact sectionAt (by decide +kernel)

noncomputable def opb80 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xb80 [0x41, 0x5C]
    (pop_r64_rex_effect_step_data 0x100000b80 0x41 0x5c (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x100000b80 0x41 0x5c (by decide) (by decide))

theorem pinnedb80 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opb80 wide).off (opb80 wide).raw := by
  change Slice image 0xb80 [0x41, 0x5C]
  exact sectionAt (by decide +kernel)

noncomputable def opb82 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xb82 [0x41, 0x5D]
    (pop_r64_rex_effect_step_data 0x100000b82 0x41 0x5d (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x100000b82 0x41 0x5d (by decide) (by decide))

theorem pinnedb82 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opb82 wide).off (opb82 wide).raw := by
  change Slice image 0xb82 [0x41, 0x5D]
  exact sectionAt (by decide +kernel)

noncomputable def opb84 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xb84 [0x41, 0x5E]
    (pop_r64_rex_effect_step_data 0x100000b84 0x41 0x5e (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x100000b84 0x41 0x5e (by decide) (by decide))

theorem pinnedb84 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opb84 wide).off (opb84 wide).raw := by
  change Slice image 0xb84 [0x41, 0x5E]
  exact sectionAt (by decide +kernel)

noncomputable def opb86 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xb86 [0x41, 0x5F]
    (pop_r64_rex_effect_step_data 0x100000b86 0x41 0x5f (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x100000b86 0x41 0x5f (by decide) (by decide))

theorem pinnedb86 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opb86 wide).off (opb86 wide).raw := by
  change Slice image 0xb86 [0x41, 0x5F]
  exact sectionAt (by decide +kernel)

noncomputable def opb88 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xb88 [0x5D]
    (pop_r64_effect_step_data 0x100000b88 0x5d (by decide) (by decide))
    (pop_r64_effect_exact_data 0x100000b88 0x5d (by decide))

theorem pinnedb88 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opb88 wide).off (opb88 wide).raw := by
  change Slice image 0xb88 [0x5D]
  exact sectionAt (by decide +kernel)

noncomputable def opb89 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xb89 [0xE9, 0x5D, 0x01, 0x00, 0x00]
    (jmp_rel32_effect_step_data 0x100000b89 0x15d (Nat.lt_of_lt_of_le (by decide) wide))
    (jmp_rel32_effect_exact_data 0x100000b89 0x15d (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinnedb89 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opb89 wide).off (opb89 wide).raw := by
  change Slice image 0xb89 [0xE9, 0x5D, 0x01, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def opb8e (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xb8e [0x48, 0x8D, 0x05, 0xAC, 0x64, 0x02, 0x00]
    (lea_r64_effect_step 0x100000b8e 0x48 (by decide) 0 (.rip 0x264ac) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100000b8e 0x48 (by decide) 0 (.rip 0x264ac) (by decide) (by decide) (by decide))

theorem pinnedb8e (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opb8e wide).off (opb8e wide).raw := by
  change Slice image 0xb8e [0x48, 0x8D, 0x05, 0xAC, 0x64, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def opb95 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xb95 [0xE9, 0x70, 0xFF, 0xFF, 0xFF]
    (jmp_rel32_effect_step_data 0x100000b95 0xffffff70 (Nat.lt_of_lt_of_le (by decide) wide))
    (jmp_rel32_effect_exact_data 0x100000b95 0xffffff70 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinnedb95 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opb95 wide).off (opb95 wide).raw := by
  change Slice image 0xb95 [0xE9, 0x70, 0xFF, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def opb9a (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xb9a [0x48, 0x8D, 0x05, 0xCD, 0x69, 0x02, 0x00]
    (lea_r64_effect_step 0x100000b9a 0x48 (by decide) 0 (.rip 0x269cd) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100000b9a 0x48 (by decide) 0 (.rip 0x269cd) (by decide) (by decide) (by decide))

theorem pinnedb9a (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opb9a wide).off (opb9a wide).raw := by
  change Slice image 0xb9a [0x48, 0x8D, 0x05, 0xCD, 0x69, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def opba1 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xba1 [0xE9, 0x64, 0xFF, 0xFF, 0xFF]
    (jmp_rel32_effect_step_data 0x100000ba1 0xffffff64 (Nat.lt_of_lt_of_le (by decide) wide))
    (jmp_rel32_effect_exact_data 0x100000ba1 0xffffff64 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinnedba1 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opba1 wide).off (opba1 wide).raw := by
  change Slice image 0xba1 [0xE9, 0x64, 0xFF, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

end JobChannel.HTTPS.Agent.ServiceElf.Ops
