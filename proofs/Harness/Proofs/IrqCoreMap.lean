import Harness.Proofs.IrqCoreGuard

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 850000
set_option maxRecDepth 16384
namespace JobChannel.HTTPS.Agent.Low.IrqGuard
open X86 X86.Machine X86.Helpers X86.Runtime Kernel.Spec.Platform Kernel.Spec.Layout
open scoped X86.Machine.Hardware

irq_anchor_callees Decode_Legacy_0
irq_anchor_actions Decode_Legacy_0

theorem Checked.X86.Helpers.Decode_Legacy_0 (L : LayoutConfig) (sb : StaticPlatformBindings)
    (tsc : BitVec 64) (valid : IrqAnchor.IrqBindings L sb) (ip : BitVec 64) (ctx : Instruction_Context) :
    letI := mkStepBindings sb tsc
    Tracks (Decode_Legacy_0 ip ctx) :=
  Tracks.anchor (IrqAnchor.Checked.X86.Helpers.Decode_Legacy_0 L sb tsc valid ip ctx)

end JobChannel.HTTPS.Agent.Low.IrqGuard
