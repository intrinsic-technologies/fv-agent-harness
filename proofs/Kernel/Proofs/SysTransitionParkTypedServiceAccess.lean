import Kernel.Proofs.SysTransitionReadTrapSlot
import Kernel.Proofs.FamilyVectorIOParkServiceAccessTick
import Kernel.Proofs.RunGuardPhysicalReclaimEndpoint

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Guarantees.Transport
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {j : Nat} {a b : PlatformState} {mm nn : Ram}

theorem readReapOfFrames (low : Frame ReadKeptLow mm nn) (high : Frame ReadKeptHigh mm nn) :
    Frame RunGuardCold.ReapStable mm nn := by
  intro p hp
  have inp := RunGuardCold.ReapStable.input hp
  rcases hp with f | ⟨v,r⟩ | ⟨v,d⟩
  · unfold Window at f
    exact high p ⟨inp,by omega,by omega,by omega⟩
  · have := v.isLt
    unfold Window at r
    exact low p ⟨by omega,by omega⟩
  · have := v.isLt
    unfold ProcessRun.fdBytes Window at d
    exact low p ⟨by omega,by omega⟩

end Kernel.Proofs.Direct.SlotModel.SysTransition
