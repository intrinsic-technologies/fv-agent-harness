import Harness.Proofs.IrqCoreTransportChoices
import Harness.Proofs.IrqCoreTransportDerive

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 500000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.Low.IrqTransport

open X86 X86.Machine X86.Helpers Kernel.Spec.Platform Kernel.Spec.Layout
open scoped X86.Machine.Hardware

irq_transport_rejections
irq_transport_actions Bindings.PhysicalAccess.readPageTableEntry, Bindings.PhysicalAccess.writeBytes,
  Bindings.PhysicalAccess.checkTranslation, Bindings.Vmx.unsupported, Physical_Mem_Write_PTW
irq_transport_actions Translate_Linear_To_Physical, Translate_Linear_To_Physical.interpreted, Logical_Mem_Write
irq_transport_actions Handle_Vectored_Event, Handle_Vectored_Event.interpreted, CPUID_LAM,
  In_64Bit_Mode, Set_Canonical_Wrt_Paging_Mode, Handle_Multiple_Exceptions

theorem exceptionStable (L : LayoutConfig) (sb : StaticPlatformBindings)
    (tsc : BitVec 64) (valid : IrqBindings L sb) (v : Int) (la : BitVec 64) (ec : BitVec 32) :
    letI := mkStepBindings sb tsc
    PartialStable (Handle_Exception v la ec) := by
  letI := mkStepBindings sb tsc
  exact handleException
    (Checked.X86.CPUID_LAM L sb tsc valid)
    (Checked.X86.Helpers.In_64Bit_Mode L sb tsc valid)
    (Checked.X86.Helpers.Set_Canonical_Wrt_Paging_Mode L sb tsc valid)
    (Checked.X86.Helpers.Handle_Multiple_Exceptions L sb tsc valid)
    (Checked.X86.Helpers.Handle_Vectored_Event.interpreted L sb tsc valid .Hardware_Exception)
    v la ec

irq_transport_actions Check_Debug_Traps, Decode_Prefixes, Decode_Legacy_1_Opcode_AE

end JobChannel.HTTPS.Agent.Low.IrqTransport
