import Kernel.Proofs.Reuse
import X86Proofs.Instructions.Push.Step
import X86Proofs.Instructions.Pop.Step
import X86Proofs.Instructions.Mov.Step
import X86Proofs.Instructions.Call.Step
import X86Proofs.Instructions.Xor.Generated.RR.Step
import X86Proofs.Instructions.NopMem.Step
import X86Proofs.Instructions.Mov.Generated.RM.Step
import X86Proofs.Instructions.Mov.Generated.MR.Step
import X86Proofs.Instructions.Add.Generated.Imm8.Step
import X86Proofs.Instructions.Cmp.Generated.Imm8.Step
import X86Proofs.Instructions.Branch.Step
import X86Proofs.Instructions.MovStore.Step

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
irq_rule X86Proofs.push_r64_step
irq_rule X86Proofs.mov_r64_r64_step
irq_rule X86Proofs.mov_r32_imm32_step
irq_rule X86Proofs.call_rel32_step
irq_rule X86Proofs.xor_r32_r32_step
irq_rule X86Proofs.nop_m_step
irq_rule X86Proofs.mov_r_m_step_data
irq_rule X86Proofs.mov_m_r_step
irq_rule X86Proofs.add_r64_imm8_step
irq_rule X86Proofs.cmp_r64_imm8_step
irq_rule X86Proofs.jcc_rel8_step
irq_rule X86Proofs.mov_m64_imm32_step
irq_rule X86Proofs.pop_r64_step
irq_rule X86Proofs.ret_step
