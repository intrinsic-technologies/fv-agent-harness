import Harness.Proofs.IrqOracleMap1

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
open X86 X86.Machine X86.Helpers
open scoped X86.Machine.Hardware

namespace JobChannel.HTTPS.Agent.Low.IrqOracle

irq_oracle_actions Fetch_And_Execute, Handle_Asynchronous_Event, X86.Helpers.Step

end JobChannel.HTTPS.Agent.Low.IrqOracle
