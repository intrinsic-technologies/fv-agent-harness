import Kernel.Proofs.DirectBytes
import X86Proofs.Instructions.Cmp.Generated.M8Imm8.Step
import X86Proofs.Instructions.Cmp.Generated.R8Imm8.Step
import X86Proofs.Instructions.Cmp.Generated.R8.Step
import X86Proofs.Instructions.Test.Generated.R8.Step
import X86Proofs.Instructions.Test.Generated.R8Imm8.Step
import X86Proofs.Instructions.Add.Generated.R8Imm8.Step
import X86Proofs.Instructions.Mov.Generated.R8Imm8.Step
import X86Proofs.Instructions.Movzx.Generated.RR8.Step
import X86Proofs.Instructions.Setcc.Generated.R8.Step

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

irq_rule X86Proofs.cmp_m8_imm8_step
irq_rule X86Proofs.cmp_r8_imm8_step
irq_rule X86Proofs.cmp_r8_imm8_rex_step
irq_rule X86Proofs.cmp_r8_r8_rex_step
irq_rule X86Proofs.test_r8_r8_step
irq_rule X86Proofs.test_r8_r8_rex_step
irq_rule X86Proofs.test_r8_imm8_step
irq_rule X86Proofs.add_r8_imm8_step
irq_rule X86Proofs.mov_r8_imm8_step
irq_rule X86Proofs.movzx_r_r8_step
irq_rule X86Proofs.setcc_r8_step
