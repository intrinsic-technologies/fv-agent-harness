import Kernel.Proofs.UserStepBusRegArithmetic
import X86Proofs.Instructions.Sub.Generated.RR.Triple

namespace Kernel.Proofs.Direct.UserStepBus
set_option maxHeartbeats 4000000

armed_rule X86Proofs.sub_r32_r32_effect_step
armed_rule X86Proofs.sub_r64_r64_effect_step
armed_rule X86Proofs.cmp_r32_r32_effect_step

end Kernel.Proofs.Direct.UserStepBus
