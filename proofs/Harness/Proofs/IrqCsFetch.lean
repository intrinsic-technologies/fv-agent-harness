import Harness.Proofs.IrqCsCr

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 250000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.Low.Irq.CsRefresh

open X86 X86.Machine X86.Helpers Kernel.Spec.Platform Kernel.Spec.Layout
open scoped X86.Machine.Hardware

irq_cs_refresh_actions Mem_Fetch, Initial_Instruction_Context

end JobChannel.HTTPS.Agent.Low.Irq.CsRefresh
