import Harness.Proofs.IrqCoreSliceMap1

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
open X86 X86.Machine X86.Helpers
open scoped X86.Machine.Hardware

namespace JobChannel.HTTPS.Agent.Low.IrqSlice

irq_slice_actions Decode_Legacy_1, Decode_Legacy_2, Decode_Legacy_3,
  Decode_VEX_1, Decode_VEX_2, Decode_VEX_3, Decode_VEX_4, Decode_VEX_5, Decode_VEX_6, Decode_VEX_7,
  Decode_EVEX_1, Decode_EVEX_2, Decode_EVEX_3, Decode_EVEX_4, Decode_EVEX_5, Decode_EVEX_6, Decode_EVEX_7

end JobChannel.HTTPS.Agent.Low.IrqSlice
