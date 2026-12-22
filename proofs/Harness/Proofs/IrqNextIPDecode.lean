import Harness.Proofs.IrqNextIPMap1

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
open X86 X86.Machine X86.Helpers
open scoped X86.Machine.Hardware

namespace JobChannel.HTTPS.Agent.Low.NextIP

irq_next_actions Fetch_And_Execute

end JobChannel.HTTPS.Agent.Low.NextIP
