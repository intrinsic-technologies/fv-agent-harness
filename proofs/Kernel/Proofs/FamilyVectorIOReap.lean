import Kernel.Proofs.RunGuardPhysicalReclaimEndpoint
import Kernel.Proofs.SysTransitionReadParkReturn

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
set_option autoImplicit false

theorem reapOfFrames {m r : Ram} (low : Frame ReadKeptLow m r)
    (filter : Frame (Window 0x62a9c0 22) m r) : Frame RunGuardCold.ReapStable m r := by
  intro p hp
  rcases hp with f | ⟨v,s⟩ | ⟨v,d⟩
  · exact filter p f
  · have := v.isLt
    unfold Window at s
    exact low p ⟨by omega,by omega⟩
  · have := v.isLt
    unfold ProcessRun.fdBytes Window at d
    exact low p ⟨by omega,by omega⟩

end Kernel.Proofs.Direct.SlotModel.SysTransition
