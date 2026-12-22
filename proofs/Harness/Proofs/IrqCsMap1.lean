import Harness.Proofs.IrqCsMap0
import Harness.Proofs.IrqCsSysret

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 250000
set_option maxRecDepth 8192
open X86 X86.Machine X86.Helpers
open scoped X86.Machine.Hardware

namespace JobChannel.HTTPS.Agent.Low.Irq.CsRefresh

irq_cs_refresh_callees Decode_Legacy_1

end JobChannel.HTTPS.Agent.Low.Irq.CsRefresh
