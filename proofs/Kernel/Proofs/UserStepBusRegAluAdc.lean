import Kernel.Proofs.UserStepBusRegAlu
import X86Proofs.Instructions.Adc.Generated.Imm32.Triple

namespace Kernel.Proofs.Direct.UserStepBus
set_option maxHeartbeats 4000000

armed_rule X86Proofs.adc_r32_imm32_rex_effect_step

end Kernel.Proofs.Direct.UserStepBus
