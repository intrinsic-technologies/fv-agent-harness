import Harness.Proofs.IrqCsFetch

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 250000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.Low.Irq.CsRefresh

open X86 X86.Machine X86.Helpers Kernel.Spec.Platform Kernel.Spec.Layout
open scoped X86.Machine.Hardware

irq_cs_refresh_actions Handle_Vectored_Event, Handle_Vectored_Event.interpreted, CPUID_LAM,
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

end JobChannel.HTTPS.Agent.Low.Irq.CsRefresh
