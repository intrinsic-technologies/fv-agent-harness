import Harness.Proofs.IrqCsChoices
import Harness.Proofs.IrqCsDerive

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 250000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.Low.Irq.CsRefresh

open X86 X86.Machine X86.Helpers Kernel.Spec.Platform Kernel.Spec.Layout
open scoped X86.Machine.Hardware

irq_cs_refresh_rejections
irq_cs_refresh_actions Bindings.PhysicalAccess.readPageTableEntry, Bindings.PhysicalAccess.writeBytes,
  Bindings.PhysicalAccess.checkTranslation, Bindings.Vmx.unsupported, Physical_Mem_Write_PTW
irq_cs_refresh_actions Translate_Linear_To_Physical, Translate_Linear_To_Physical.interpreted, Logical_Mem_Write
irq_cs_refresh_actions Check_Debug_Traps, CPUID_LAM, In_64Bit_Mode, Set_Canonical_Wrt_Paging_Mode,
  Handle_Multiple_Exceptions, Push_Stack, Check_New_RIP, Load_Segment_Descriptor

end JobChannel.HTTPS.Agent.Low.Irq.CsRefresh
