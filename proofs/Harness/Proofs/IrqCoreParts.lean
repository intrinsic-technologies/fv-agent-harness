import Harness.Proofs.IrqCoreSliceDecode
import Harness.Proofs.IrqCoreAnchorHardware
import Harness.Proofs.IrqCoreMasked

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
open X86 X86.Machine X86.Helpers
open scoped X86.Machine.Hardware

namespace JobChannel.HTTPS.Agent.Low

irq_anchor_actions In_PVI_Mode, In_VME_Mode, Clear_Debug_Traps, __Trace_Next_Cycle,
  IrqTransport.deferAction, Unimplemented_Feature
irq_slice_actions In_PVI_Mode, In_VME_Mode, Clear_Debug_Traps, __Trace_Next_Cycle,
  IrqTransport.deferAction, Unimplemented_Feature

end JobChannel.HTTPS.Agent.Low
