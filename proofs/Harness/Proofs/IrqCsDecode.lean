import Harness.Proofs.IrqCsDispatch

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
open X86 X86.Machine X86.Helpers
open scoped X86.Machine.Hardware

namespace JobChannel.HTTPS.Agent.Low.Irq.CsRefresh

irq_cs_refresh_actions Fetch_And_Execute

end JobChannel.HTTPS.Agent.Low.Irq.CsRefresh
