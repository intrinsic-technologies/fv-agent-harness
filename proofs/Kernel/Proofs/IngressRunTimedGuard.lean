import Kernel.Proofs.IngressRunTimed
import Kernel.Proofs.IngressRunSlot

namespace Kernel.Proofs.Direct.IngressFilter.Timed
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open RunIngress
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

theorem ip207560 : Site 0x207560 (Form.lea 0x48 0 (.base 2 (.d8 0xca))) :=
  Site.make SlotModel.IngressFilter.ip207560 4 (.pure) (fun _ => false)
    rfl rfl (fun _ _ => rfl)

theorem ip207564 : Site 0x207564 (cmpRax 0x48 1460) :=
  Site.make SlotModel.IngressFilter.ip207564 6 (.bits 0) (fun _ => false)
    rfl rfl (fun _ _ => clearStatusFlags_store _ _)

theorem ip20756a : Site 0x20756a (Form.jcc32 7 0x263) :=
  Site.make SlotModel.IngressFilter.ip20756a 6 (.pure) (fun f => condHolds 7 (StatusFlags.ofRFLAGS f))
    rfl rfl (fun _ _ => rfl)

theorem ip2077d3 : Site 0x2077d3 (Form.xor32 0xc0) :=
  Site.make SlotModel.IngressFilter.ip2077d3 2 (.bits 1) (fun _ => false)
    rfl rfl (fun _ _ => clearStatusFlags_store _ _)

theorem ip2077d5 : Site 0x2077d5 Form.ret :=
  Site.make SlotModel.IngressFilter.ip2077d5 1 (.load) (fun _ => true)
    rfl rfl (fun _ _ => rfl)

end Kernel.Proofs.Direct.IngressFilter.Timed
