import Kernel.Proofs.ImmediateFamilyCore
import X86Proofs.Instructions.Xor.Generated.Imm32.Step
import X86Proofs.Instructions.Xor.Generated.Imm8.Step
import Kernel.Proofs.NicExecForms
import X86Proofs.Instructions.And.Generated.Imm32.Step
import X86Proofs.Instructions.And.Generated.Imm8.Step

namespace Kernel.Proofs.Direct.Form
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

irq_rule X86Proofs.add_r32_imm32_step
irq_rule X86Proofs.add_r32_imm32_rex_step
irq_rule X86Proofs.or_r32_imm32_rex_step
irq_rule X86Proofs.and_r32_imm32_rex_step
irq_rule X86Proofs.and_r64_imm32_step
irq_rule X86Proofs.sub_r32_imm32_step
irq_rule X86Proofs.sub_r32_imm32_rex_step
irq_rule X86Proofs.xor_r32_imm32_step
irq_rule X86Proofs.xor_r32_imm32_rex_step
irq_rule X86Proofs.xor_r64_imm32_step

irq_rule X86Proofs.or_r32_imm8_step
irq_rule X86Proofs.or_r32_imm8_rex_step
irq_rule X86Proofs.and_r32_imm8_rex_step
irq_rule X86Proofs.and_r64_imm8_step
irq_rule X86Proofs.sub_r32_imm8_step
irq_rule X86Proofs.sub_r32_imm8_rex_step
irq_rule X86Proofs.xor_r32_imm8_step
irq_rule X86Proofs.xor_r32_imm8_rex_step
irq_rule X86Proofs.xor_r64_imm8_step

end Kernel.Proofs.Direct.Form
