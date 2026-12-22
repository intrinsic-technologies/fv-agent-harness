import Kernel.Proofs.UserStepBusForms
import X86Proofs.Instructions.Cld.Generated.Flags.Triple

namespace Kernel.Proofs.Direct.UserStepBus
set_option maxHeartbeats 4000000

armed_rule X86Proofs.cld_effect_step
armed_rule X86Proofs.nop_effect_step
armed_rule X86Proofs.nop_66_effect_step
armed_rule X86Proofs.nop_r_effect_step

end Kernel.Proofs.Direct.UserStepBus
