import Harness.Proofs.ServiceElfSteps
import X86Proofs.Instructions.Add.Generated.Imm8.Triple
import X86Proofs.Instructions.Add.Generated.RM.Triple
import X86Proofs.Instructions.Add.Generated.RR.Triple
import X86Proofs.Instructions.Branch.Triple
import X86Proofs.Instructions.Call.Triple
import X86Proofs.Instructions.Cmov.Generated.RR.Triple
import X86Proofs.Instructions.Cmp.Generated.Imm8.Triple
import X86Proofs.Instructions.Cmp.Generated.RR.Triple
import X86Proofs.Instructions.Lea.Triple
import X86Proofs.Instructions.Mov.Generated.RM.Triple
import X86Proofs.Instructions.Mov.Triple
import X86Proofs.Instructions.MovLoad.Triple
import X86Proofs.Instructions.MovStore.Triple
import X86Proofs.Instructions.Movzx.Generated.RM16.Triple
import X86Proofs.Instructions.Pop.Triple
import X86Proofs.Instructions.Push.Triple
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

noncomputable def opceb [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xceb [0x55]
    (push_r64_effect_step_data 0x100000ceb 0x55 (by decide))
    (push_r64_effect_exact_data 0x100000ceb 0x55 (by decide))

theorem pinnedceb [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opceb wide).off (opceb wide).raw := by
  change Slice image 0xceb [0x55]
  exact sectionAt (by decide +kernel)

noncomputable def opcec (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xcec [0x48, 0x89, 0xE5]
    (mov_r64_r64_effect_step 0x100000cec 0x48 0xe5 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100000cec 0x48 0xe5 (by decide) (by decide))

theorem pinnedcec (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opcec wide).off (opcec wide).raw := by
  change Slice image 0xcec [0x48, 0x89, 0xE5]
  exact sectionAt (by decide +kernel)

noncomputable def opcef [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xcef [0x41, 0x57]
    (push_r64_rex_effect_step_data 0x100000cef 0x41 0x57 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x100000cef 0x41 0x57 (by decide) (by decide))

theorem pinnedcef [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opcef wide).off (opcef wide).raw := by
  change Slice image 0xcef [0x41, 0x57]
  exact sectionAt (by decide +kernel)

noncomputable def opcf1 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xcf1 [0x41, 0x56]
    (push_r64_rex_effect_step_data 0x100000cf1 0x41 0x56 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x100000cf1 0x41 0x56 (by decide) (by decide))

theorem pinnedcf1 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opcf1 wide).off (opcf1 wide).raw := by
  change Slice image 0xcf1 [0x41, 0x56]
  exact sectionAt (by decide +kernel)

noncomputable def opcf3 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xcf3 [0x41, 0x54]
    (push_r64_rex_effect_step_data 0x100000cf3 0x41 0x54 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x100000cf3 0x41 0x54 (by decide) (by decide))

theorem pinnedcf3 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opcf3 wide).off (opcf3 wide).raw := by
  change Slice image 0xcf3 [0x41, 0x54]
  exact sectionAt (by decide +kernel)

noncomputable def opcf5 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xcf5 [0x53]
    (push_r64_effect_step_data 0x100000cf5 0x53 (by decide))
    (push_r64_effect_exact_data 0x100000cf5 0x53 (by decide))

theorem pinnedcf5 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opcf5 wide).off (opcf5 wide).raw := by
  change Slice image 0xcf5 [0x53]
  exact sectionAt (by decide +kernel)

noncomputable def opcf6 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xcf6 [0x8B, 0x05, 0xC8, 0xE5, 0x02, 0x00]
    (mov_r32_m32_low_effect_step_data 0x100000cf6 0 (.rip 0x2e5c8) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x100000cf6 0 (.rip 0x2e5c8) (by decide) (by decide) (by decide))

theorem pinnedcf6 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opcf6 wide).off (opcf6 wide).raw := by
  change Slice image 0xcf6 [0x8B, 0x05, 0xC8, 0xE5, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def opcfc (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xcfc [0x83, 0xC0, 0xFC]
    (add_r32_imm8_effect_step 0x100000cfc 0xc0 0xfc (by decide) (by decide))
    (add_r32_imm8_effect_exact 0x100000cfc 0xc0 0xfc (by decide) (by decide))

theorem pinnedcfc (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opcfc wide).off (opcfc wide).raw := by
  change Slice image 0xcfc [0x83, 0xC0, 0xFC]
  exact sectionAt (by decide +kernel)

noncomputable def opcff (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xcff [0x31, 0xDB]
    (xor_r32_r32_effect_step 0x100000cff 0xdb (by decide))
    (xor_r32_r32_effect_exact 0x100000cff 0xdb (by decide))

theorem pinnedcff (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opcff wide).off (opcff wide).raw := by
  change Slice image 0xcff [0x31, 0xDB]
  exact sectionAt (by decide +kernel)

noncomputable def opd01 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xd01 [0x83, 0xF8, 0xFE]
    (cmp_r32_imm8_effect_step 0x100000d01 0xf8 0xfe (by decide) (by decide))
    (cmp_r32_imm8_effect_exact 0x100000d01 0xf8 0xfe (by decide) (by decide))

theorem pinnedd01 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opd01 wide).off (opd01 wide).raw := by
  change Slice image 0xd01 [0x83, 0xF8, 0xFE]
  exact sectionAt (by decide +kernel)

noncomputable def opd04 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xd04 [0x0F, 0x82, 0xC7, 0x00, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000d04)
      (jcc_rel32_effect_step 0x100000d04 2 0xc7) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000d04)
      (jcc_rel32_effect_exact 0x100000d04 2 0xc7) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinnedd04 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opd04 wide).off (opd04 wide).raw := by
  change Slice image 0xd04 [0x0F, 0x82, 0xC7, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def opd0a [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xd0a [0x8B, 0x3D, 0xAC, 0xE5, 0x02, 0x00]
    (mov_r32_m32_low_effect_step_data 0x100000d0a 7 (.rip 0x2e5ac) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x100000d0a 7 (.rip 0x2e5ac) (by decide) (by decide) (by decide))

theorem pinnedd0a [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opd0a wide).off (opd0a wide).raw := by
  change Slice image 0xd0a [0x8B, 0x3D, 0xAC, 0xE5, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def opd10 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xd10 [0x89, 0xFA]
    (mov_r32_r32_effect_step 0x100000d10 0xfa (by decide))
    (mov_r32_r32_effect_exact 0x100000d10 0xfa (by decide))

theorem pinnedd10 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opd10 wide).off (opd10 wide).raw := by
  change Slice image 0xd10 [0x89, 0xFA]
  exact sectionAt (by decide +kernel)

noncomputable def opd12 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xd12 [0x2B, 0x15, 0xA8, 0xE5, 0x02, 0x00]
    (sub_r32_m32_effect_step_data 0x100000d12 2 (.rip 0x2e5a8) (by decide) (by decide) (by decide))
    (sub_r32_m32_effect_exact_data 0x100000d12 2 (.rip 0x2e5a8) (by decide) (by decide) (by decide))

theorem pinnedd12 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opd12 wide).off (opd12 wide).raw := by
  change Slice image 0xd12 [0x2B, 0x15, 0xA8, 0xE5, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def opd18 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xd18 [0x48, 0x8B, 0x05, 0x81, 0xE5, 0x02, 0x00]
    (mov_r64_m64_effect_step_data 0x100000d18 0x48 (by decide) 0 (.rip 0x2e581) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x100000d18 0x48 (by decide) 0 (.rip 0x2e581) (by decide) (by decide) (by decide))

theorem pinnedd18 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opd18 wide).off (opd18 wide).raw := by
  change Slice image 0xd18 [0x48, 0x8B, 0x05, 0x81, 0xE5, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def opd1f (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xd1f [0x48, 0x39, 0xD0]
    (cmp_r64_r64_effect_step 0x100000d1f 0x48 0xd0 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x100000d1f 0x48 0xd0 (by decide) (by decide))

theorem pinnedd1f (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opd1f wide).off (opd1f wide).raw := by
  change Slice image 0xd1f [0x48, 0x39, 0xD0]
  exact sectionAt (by decide +kernel)

noncomputable def opd22 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xd22 [0x0F, 0x86, 0xA9, 0x00, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000d22)
      (jcc_rel32_effect_step 0x100000d22 6 0xa9) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000d22)
      (jcc_rel32_effect_exact 0x100000d22 6 0xa9) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinnedd22 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opd22 wide).off (opd22 wide).raw := by
  change Slice image 0xd22 [0x0F, 0x86, 0xA9, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def opd28 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xd28 [0x41, 0xBF, 0x00, 0x80, 0x00, 0x00]
    (mov_r32_imm32_rex_effect_step 0x100000d28 0x41 0xbf (by decide) (by decide) 0x8000)
    (mov_r32_imm32_rex_effect_exact 0x100000d28 0x41 0xbf (by decide) (by decide) 0x8000)

theorem pinnedd28 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opd28 wide).off (opd28 wide).raw := by
  change Slice image 0xd28 [0x41, 0xBF, 0x00, 0x80, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def opd2e (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xd2e [0x4C, 0x8D, 0x25, 0xEB, 0xE5, 0x02, 0x00]
    (lea_r64_effect_step 0x100000d2e 0x4c (by decide) 4 (.rip 0x2e5eb) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100000d2e 0x4c (by decide) 4 (.rip 0x2e5eb) (by decide) (by decide) (by decide))

theorem pinnedd2e (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opd2e wide).off (opd2e wide).raw := by
  change Slice image 0xd2e [0x4C, 0x8D, 0x25, 0xEB, 0xE5, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def opd35 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xd35 [0x8B, 0x0D, 0x7D, 0xE5, 0x02, 0x00]
    (mov_r32_m32_low_effect_step_data 0x100000d35 1 (.rip 0x2e57d) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x100000d35 1 (.rip 0x2e57d) (by decide) (by decide) (by decide))

theorem pinnedd35 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opd35 wide).off (opd35 wide).raw := by
  change Slice image 0xd35 [0x8B, 0x0D, 0x7D, 0xE5, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def opd3b (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xd3b [0x44, 0x39, 0xF9]
    (cmp_r32_r32_rex_effect_step 0x100000d3b 0x44 0xf9 (by decide) (by decide))
    (cmp_r32_r32_rex_effect_exact 0x100000d3b 0x44 0xf9 (by decide) (by decide))

theorem pinnedd3b (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opd3b wide).off (opd3b wide).raw := by
  change Slice image 0xd3b [0x44, 0x39, 0xF9]
  exact sectionAt (by decide +kernel)

noncomputable def opd3e (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xd3e [0x41, 0x0F, 0x43, 0xCF]
    (StepEffect.atFlags fun c => (cmov_r32_r32_rex_effect_step 0x100000d3e 3 0x41 (by decide) 0xcf (by decide) c))
    (StepExact.atFlags fun c => (cmov_r32_r32_rex_effect_exact 0x100000d3e 3 0x41 (by decide) 0xcf (by decide) c))

theorem pinnedd3e (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opd3e wide).off (opd3e wide).raw := by
  change Slice image 0xd3e [0x41, 0x0F, 0x43, 0xCF]
  exact sectionAt (by decide +kernel)

noncomputable def opd42 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xd42 [0x29, 0xD1]
    (sub_r32_r32_effect_step 0x100000d42 0xd1 (by decide))
    (sub_r32_r32_effect_exact 0x100000d42 0xd1 (by decide))

theorem pinnedd42 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opd42 wide).off (opd42 wide).raw := by
  change Slice image 0xd42 [0x29, 0xD1]
  exact sectionAt (by decide +kernel)

noncomputable def opd44 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xd44 [0x0F, 0x86, 0x87, 0x00, 0x00, 0x00]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000d44)
      (jcc_rel32_effect_step 0x100000d44 6 0x87) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000d44)
      (jcc_rel32_effect_exact 0x100000d44 6 0x87) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinnedd44 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opd44 wide).off (opd44 wide).raw := by
  change Slice image 0xd44 [0x0F, 0x86, 0x87, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def opd4a (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xd4a [0x48, 0x29, 0xD0]
    (sub_r64_r64_effect_step 0x100000d4a 0x48 0xd0 (by decide) (by decide))
    (sub_r64_r64_effect_exact 0x100000d4a 0x48 0xd0 (by decide) (by decide))

theorem pinnedd4a (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opd4a wide).off (opd4a wide).raw := by
  change Slice image 0xd4a [0x48, 0x29, 0xD0]
  exact sectionAt (by decide +kernel)

noncomputable def opd4d [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xd4d [0x0F, 0xB7, 0x35, 0xB4, 0xD2, 0x02, 0x00]
    (movzx_r32_m16_effect_step_data 0x100000d4d 6 (.rip 0x2d2b4) (by decide) (by decide) (by decide))
    (movzx_r32_m16_effect_exact_data 0x100000d4d 6 (.rip 0x2d2b4) (by decide) (by decide) (by decide))

theorem pinnedd4d [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opd4d wide).off (opd4d wide).raw := by
  change Slice image 0xd4d [0x0F, 0xB7, 0x35, 0xB4, 0xD2, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def opd54 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xd54 [0x48, 0x39, 0xF0]
    (cmp_r64_r64_effect_step 0x100000d54 0x48 0xf0 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x100000d54 0x48 0xf0 (by decide) (by decide))

theorem pinnedd54 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opd54 wide).off (opd54 wide).raw := by
  change Slice image 0xd54 [0x48, 0x39, 0xF0]
  exact sectionAt (by decide +kernel)

noncomputable def opd57 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xd57 [0x48, 0x0F, 0x43, 0xC6]
    (StepEffect.atFlags fun c => (cmov_r64_r64_effect_step 0x100000d57 3 0x48 (by decide) 0xc6 (by decide) c))
    (StepExact.atFlags fun c => (cmov_r64_r64_effect_exact 0x100000d57 3 0x48 (by decide) 0xc6 (by decide) c))

theorem pinnedd57 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opd57 wide).off (opd57 wide).raw := by
  change Slice image 0xd57 [0x48, 0x0F, 0x43, 0xC6]
  exact sectionAt (by decide +kernel)

noncomputable def opd5b (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xd5b [0x48, 0x39, 0xC8]
    (cmp_r64_r64_effect_step 0x100000d5b 0x48 0xc8 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x100000d5b 0x48 0xc8 (by decide) (by decide))

theorem pinnedd5b (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opd5b wide).off (opd5b wide).raw := by
  change Slice image 0xd5b [0x48, 0x39, 0xC8]
  exact sectionAt (by decide +kernel)

noncomputable def opd5e (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xd5e [0x49, 0x89, 0xC6]
    (mov_r64_r64_effect_step 0x100000d5e 0x49 0xc6 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100000d5e 0x49 0xc6 (by decide) (by decide))

theorem pinnedd5e (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opd5e wide).off (opd5e wide).raw := by
  change Slice image 0xd5e [0x49, 0x89, 0xC6]
  exact sectionAt (by decide +kernel)

noncomputable def opd61 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xd61 [0x4C, 0x0F, 0x43, 0xF1]
    (StepEffect.atFlags fun c => (cmov_r64_r64_effect_step 0x100000d61 3 0x4c (by decide) 0xf1 (by decide) c))
    (StepExact.atFlags fun c => (cmov_r64_r64_effect_exact 0x100000d61 3 0x4c (by decide) 0xf1 (by decide) c))

theorem pinnedd61 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opd61 wide).off (opd61 wide).raw := by
  change Slice image 0xd61 [0x4C, 0x0F, 0x43, 0xF1]
  exact sectionAt (by decide +kernel)

noncomputable def opd65 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xd65 [0x4C, 0x01, 0xE2]
    (add_r64_r64_effect_step 0x100000d65 0x4c 0xe2 (by decide) (by decide))
    (add_r64_r64_effect_exact 0x100000d65 0x4c 0xe2 (by decide) (by decide))

theorem pinnedd65 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opd65 wide).off (opd65 wide).raw := by
  change Slice image 0xd65 [0x4C, 0x01, 0xE2]
  exact sectionAt (by decide +kernel)

noncomputable def opd68 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xd68 [0xBE, 0x18, 0x00, 0x00, 0x00]
    (mov_r32_imm32_effect_step 0x100000d68 0xbe (by decide) 0x18)
    (mov_r32_imm32_effect_exact 0x100000d68 0xbe (by decide) 0x18)

theorem pinnedd68 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opd68 wide).off (opd68 wide).raw := by
  change Slice image 0xd68 [0xBE, 0x18, 0x00, 0x00, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def opd6d (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xd6d [0x4C, 0x89, 0xF1]
    (mov_r64_r64_effect_step 0x100000d6d 0x4c 0xf1 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100000d6d 0x4c 0xf1 (by decide) (by decide))

theorem pinnedd6d (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opd6d wide).off (opd6d wide).raw := by
  change Slice image 0xd6d [0x4C, 0x89, 0xF1]
  exact sectionAt (by decide +kernel)

noncomputable def opd70 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xd70 [0xE8, 0x7F, 0xF6, 0xFF, 0xFF]
    (call_rel32_effect_step_data 0x100000d70 0xfffff67f (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x100000d70 0xfffff67f (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinnedd70 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opd70 wide).off (opd70 wide).raw := by
  change Slice image 0xd70 [0xE8, 0x7F, 0xF6, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def opd75 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xd75 [0x85, 0xC0]
    (test_r32_r32_effect_step 0x100000d75 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x100000d75 0xc0 (by decide))

theorem pinnedd75 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opd75 wide).off (opd75 wide).raw := by
  change Slice image 0xd75 [0x85, 0xC0]
  exact sectionAt (by decide +kernel)

noncomputable def opd77 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xd77 [0x78, 0x53]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000d77)
      (jcc_rel8_effect_step 0x100000d77 8 0x53) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000d77)
      (jcc_rel8_effect_exact 0x100000d77 8 0x53) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinnedd77 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opd77 wide).off (opd77 wide).raw := by
  change Slice image 0xd77 [0x78, 0x53]
  exact sectionAt (by decide +kernel)

noncomputable def opd79 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xd79 [0x8B, 0x0D, 0x3D, 0xE5, 0x02, 0x00]
    (mov_r32_m32_low_effect_step_data 0x100000d79 1 (.rip 0x2e53d) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x100000d79 1 (.rip 0x2e53d) (by decide) (by decide) (by decide))

theorem pinnedd79 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opd79 wide).off (opd79 wide).raw := by
  change Slice image 0xd79 [0x8B, 0x0D, 0x3D, 0xE5, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def opd7f [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xd7f [0x8B, 0x05, 0x3B, 0xE5, 0x02, 0x00]
    (mov_r32_m32_low_effect_step_data 0x100000d7f 0 (.rip 0x2e53b) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x100000d7f 0 (.rip 0x2e53b) (by decide) (by decide) (by decide))

theorem pinnedd7f [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opd7f wide).off (opd7f wide).raw := by
  change Slice image 0xd7f [0x8B, 0x05, 0x3B, 0xE5, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def opd85 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xd85 [0x39, 0xC1]
    (cmp_r32_r32_effect_step 0x100000d85 0xc1 (by decide))
    (cmp_r32_r32_effect_exact 0x100000d85 0xc1 (by decide))

theorem pinnedd85 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opd85 wide).off (opd85 wide).raw := by
  change Slice image 0xd85 [0x39, 0xC1]
  exact sectionAt (by decide +kernel)

noncomputable def opd87 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xd87 [0x75, 0x1F]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000d87)
      (jcc_rel8_effect_step 0x100000d87 5 0x1f) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000d87)
      (jcc_rel8_effect_exact 0x100000d87 5 0x1f) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinnedd87 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opd87 wide).off (opd87 wide).raw := by
  change Slice image 0xd87 [0x75, 0x1F]
  exact sectionAt (by decide +kernel)

noncomputable def opd89 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xd89 [0xE8, 0xD6, 0xF3, 0xFF, 0xFF]
    (call_rel32_effect_step_data 0x100000d89 0xfffff3d6 (Nat.lt_of_lt_of_le (by decide) wide))
    (call_rel32_effect_exact_data 0x100000d89 0xfffff3d6 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinnedd89 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opd89 wide).off (opd89 wide).raw := by
  change Slice image 0xd89 [0xE8, 0xD6, 0xF3, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def opd8e [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xd8e [0x48, 0x03, 0x05, 0x3B, 0xE5, 0x02, 0x00]
    (add_r64_m64_effect_step_data 0x100000d8e 0x48 (by decide) 0 (.rip 0x2e53b) (by decide) (by decide) (by decide))
    (add_r64_m64_effect_exact_data 0x100000d8e 0x48 (by decide) 0 (.rip 0x2e53b) (by decide) (by decide) (by decide))

theorem pinnedd8e [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opd8e wide).off (opd8e wide).raw := by
  change Slice image 0xd8e [0x48, 0x03, 0x05, 0x3B, 0xE5, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def opd95 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xd95 [0x48, 0x89, 0x05, 0x74, 0xF3, 0x05, 0x00]
    (mov_m64_r64_effect_step_data 0x100000d95 0x48 (by decide) 0 (.rip 0x5f374) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x100000d95 0x48 (by decide) 0 (.rip 0x5f374) (by decide) (by decide) (by decide))

theorem pinnedd95 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opd95 wide).off (opd95 wide).raw := by
  change Slice image 0xd95 [0x48, 0x89, 0x05, 0x74, 0xF3, 0x05, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def opd9c [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xd9c [0x8B, 0x0D, 0x1A, 0xE5, 0x02, 0x00]
    (mov_r32_m32_low_effect_step_data 0x100000d9c 1 (.rip 0x2e51a) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x100000d9c 1 (.rip 0x2e51a) (by decide) (by decide) (by decide))

theorem pinnedd9c [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opd9c wide).off (opd9c wide).raw := by
  change Slice image 0xd9c [0x8B, 0x0D, 0x1A, 0xE5, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def opda2 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xda2 [0x8B, 0x05, 0x18, 0xE5, 0x02, 0x00]
    (mov_r32_m32_low_effect_step_data 0x100000da2 0 (.rip 0x2e518) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x100000da2 0 (.rip 0x2e518) (by decide) (by decide) (by decide))

theorem pinnedda2 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opda2 wide).off (opda2 wide).raw := by
  change Slice image 0xda2 [0x8B, 0x05, 0x18, 0xE5, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def opda8 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xda8 [0x41, 0x01, 0xCE]
    (add_r32_r32_rex_effect_step 0x100000da8 0x41 0xce (by decide) (by decide))
    (add_r32_r32_rex_effect_exact 0x100000da8 0x41 0xce (by decide) (by decide))

theorem pinnedda8 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opda8 wide).off (opda8 wide).raw := by
  change Slice image 0xda8 [0x41, 0x01, 0xCE]
  exact sectionAt (by decide +kernel)

noncomputable def opdab [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xdab [0x44, 0x89, 0x35, 0x0A, 0xE5, 0x02, 0x00]
    (mov_m32_r32_effect_step_data 0x100000dab 0x44 (by decide) 6 (.rip 0x2e50a) (by decide) (by decide) (by decide))
    (mov_m32_r32_effect_exact_data 0x100000dab 0x44 (by decide) 6 (.rip 0x2e50a) (by decide) (by decide) (by decide))

theorem pinneddab [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opdab wide).off (opdab wide).raw := by
  change Slice image 0xdab [0x44, 0x89, 0x35, 0x0A, 0xE5, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def opdb2 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xdb2 [0x44, 0x89, 0xF2]
    (mov_r32_r32_rex_effect_step 0x100000db2 0x44 0xf2 (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x100000db2 0x44 0xf2 (by decide) (by decide))

theorem pinneddb2 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opdb2 wide).off (opdb2 wide).raw := by
  change Slice image 0xdb2 [0x44, 0x89, 0xF2]
  exact sectionAt (by decide +kernel)

noncomputable def opdb5 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xdb5 [0x29, 0xC2]
    (sub_r32_r32_effect_step 0x100000db5 0xc2 (by decide))
    (sub_r32_r32_effect_exact 0x100000db5 0xc2 (by decide))

theorem pinneddb5 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opdb5 wide).off (opdb5 wide).raw := by
  change Slice image 0xdb5 [0x29, 0xC2]
  exact sectionAt (by decide +kernel)

noncomputable def opdb7 [DataModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xdb7 [0x48, 0x8B, 0x05, 0xE2, 0xE4, 0x02, 0x00]
    (mov_r64_m64_effect_step_data 0x100000db7 0x48 (by decide) 0 (.rip 0x2e4e2) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x100000db7 0x48 (by decide) 0 (.rip 0x2e4e2) (by decide) (by decide) (by decide))

theorem pinneddb7 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opdb7 wide).off (opdb7 wide).raw := by
  change Slice image 0xdb7 [0x48, 0x8B, 0x05, 0xE2, 0xE4, 0x02, 0x00]
  exact sectionAt (by decide +kernel)

noncomputable def opdbe (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xdbe [0x44, 0x89, 0xF7]
    (mov_r32_r32_rex_effect_step 0x100000dbe 0x44 0xf7 (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x100000dbe 0x44 0xf7 (by decide) (by decide))

theorem pinneddbe (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opdbe wide).off (opdbe wide).raw := by
  change Slice image 0xdbe [0x44, 0x89, 0xF7]
  exact sectionAt (by decide +kernel)

noncomputable def opdc1 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xdc1 [0x48, 0x39, 0xD0]
    (cmp_r64_r64_effect_step 0x100000dc1 0x48 0xd0 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x100000dc1 0x48 0xd0 (by decide) (by decide))

theorem pinneddc1 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opdc1 wide).off (opdc1 wide).raw := by
  change Slice image 0xdc1 [0x48, 0x39, 0xD0]
  exact sectionAt (by decide +kernel)

noncomputable def opdc4 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xdc4 [0x0F, 0x87, 0x6B, 0xFF, 0xFF, 0xFF]
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000dc4)
      (jcc_rel32_effect_step 0x100000dc4 7 0xffffff6b) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000dc4)
      (jcc_rel32_effect_exact 0x100000dc4 7 0xffffff6b) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))

theorem pinneddc4 [DataModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opdc4 wide).off (opdc4 wide).raw := by
  change Slice image 0xdc4 [0x0F, 0x87, 0x6B, 0xFF, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def opdca [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xdca [0xEB, 0x05]
    (jmp_rel8_effect_step_data 0x100000dca 0x5 (Nat.lt_of_lt_of_le (by decide) wide))
    (jmp_rel8_effect_exact_data 0x100000dca 0x5 (Nat.lt_of_lt_of_le (by decide) wide))

theorem pinneddca [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opdca wide).off (opdca wide).raw := by
  change Slice image 0xdca [0xEB, 0x05]
  exact sectionAt (by decide +kernel)

noncomputable def opdcc (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xdcc [0xBB, 0xFF, 0xFF, 0xFF, 0xFF]
    (mov_r32_imm32_effect_step 0x100000dcc 0xbb (by decide) 0xffffffff)
    (mov_r32_imm32_effect_exact 0x100000dcc 0xbb (by decide) 0xffffffff)

theorem pinneddcc (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opdcc wide).off (opdcc wide).raw := by
  change Slice image 0xdcc [0xBB, 0xFF, 0xFF, 0xFF, 0xFF]
  exact sectionAt (by decide +kernel)

noncomputable def opdd1 (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xdd1 [0x89, 0xD8]
    (mov_r32_r32_effect_step 0x100000dd1 0xd8 (by decide))
    (mov_r32_r32_effect_exact 0x100000dd1 0xd8 (by decide))

theorem pinneddd1 (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opdd1 wide).off (opdd1 wide).raw := by
  change Slice image 0xdd1 [0x89, 0xD8]
  exact sectionAt (by decide +kernel)

noncomputable def opdd3 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xdd3 [0x5B]
    (pop_r64_effect_step_data 0x100000dd3 0x5b (by decide) (by decide))
    (pop_r64_effect_exact_data 0x100000dd3 0x5b (by decide))

theorem pinneddd3 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opdd3 wide).off (opdd3 wide).raw := by
  change Slice image 0xdd3 [0x5B]
  exact sectionAt (by decide +kernel)

noncomputable def opdd4 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xdd4 [0x41, 0x5C]
    (pop_r64_rex_effect_step_data 0x100000dd4 0x41 0x5c (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x100000dd4 0x41 0x5c (by decide) (by decide))

theorem pinneddd4 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opdd4 wide).off (opdd4 wide).raw := by
  change Slice image 0xdd4 [0x41, 0x5C]
  exact sectionAt (by decide +kernel)

noncomputable def opdd6 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xdd6 [0x41, 0x5E]
    (pop_r64_rex_effect_step_data 0x100000dd6 0x41 0x5e (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x100000dd6 0x41 0x5e (by decide) (by decide))

theorem pinneddd6 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opdd6 wide).off (opdd6 wide).raw := by
  change Slice image 0xdd6 [0x41, 0x5E]
  exact sectionAt (by decide +kernel)

noncomputable def opdd8 [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xdd8 [0x41, 0x5F]
    (pop_r64_rex_effect_step_data 0x100000dd8 0x41 0x5f (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x100000dd8 0x41 0x5f (by decide) (by decide))

theorem pinneddd8 [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opdd8 wide).off (opdd8 wide).raw := by
  change Slice image 0xdd8 [0x41, 0x5F]
  exact sectionAt (by decide +kernel)

noncomputable def opdda [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xdda [0x5D]
    (pop_r64_effect_step_data 0x100000dda 0x5d (by decide) (by decide))
    (pop_r64_effect_exact_data 0x100000dda 0x5d (by decide))

theorem pinneddda [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opdda wide).off (opdda wide).raw := by
  change Slice image 0xdda [0x5D]
  exact sectionAt (by decide +kernel)

noncomputable def opddb [DataModel σ] [StackModel σ] (_wide : 0x100100000 ≤ memoryLimit σ) : Instruction σ :=
  certifyAt 0xddb [0xC3]
    (ret_effect_step_data 0x100000ddb)
    (ret_effect_exact_data 0x100000ddb)

theorem pinnedddb [DataModel σ] [StackModel σ] (wide : 0x100100000 ≤ memoryLimit σ) :
    Slice image (opddb wide).off (opddb wide).raw := by
  change Slice image 0xddb [0xC3]
  exact sectionAt (by decide +kernel)

end JobChannel.HTTPS.Agent.ServiceElf.Ops
