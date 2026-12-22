import Kernel.Proofs.ProcessSwitchImageVmFinish
import Kernel.Proofs.ProcessSwitchImageVmJoin

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch.VmImage
open SlotModel.ProcessRun.Family
set_option autoImplicit false
set_option maxRecDepth 8192

theorem sweep : Sweep := by
  intro i U w e sig k a c o h p used
  exact h.usedRows p used

theorem cleanup : Cleanup := by
  intro w e sig f i k c d o hw edge h
  have priv := (h.checks (b := f) hw edge).2.priv
  rcases h with release | clear
  · exact ⟨priv,release.usedRows⟩
  exact Tick.files priv ((clear.frame hw).mono fun _ hp => .inl (.inr hp))

theorem images : VmImages := imagesOfTail (tail sweep cleanup)
theorem other : PipeRetry.VmOther := otherOfTail (tail sweep cleanup)

end Kernel.Proofs.Direct.ProcessSwitch.VmImage
