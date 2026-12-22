import Kernel.Proofs.ProcessSwitchPeerCut
import Kernel.Proofs.ProcessSwitchImages
import Kernel.Proofs.ProcessPipeVectorFreshImage
import Kernel.Proofs.ProcessSwitchImagePath
import Kernel.Proofs.ProcessSwitchImageFd
import Kernel.Proofs.ProcessSwitchImageVmSpec
import Kernel.Proofs.ProcessSwitchImageWait
import Kernel.Proofs.ProcessSwitchImageNet
import Kernel.Proofs.ProcessLaunchCoreBoot

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch
set_option autoImplicit false

theorem firstContinuity
    (scalar : ImageCalls (fun n => n < 2)) (vector : ProcessPipeVector.VectorImages)
    (paths : PathImages) (files : FdImages) (vm : VmImages) (waits : WaitImages)
    (net : NetCalls) :
    ProcessLaunch.FreshVisits ∧ ProcessLaunch.CoreLaunch ∧ ChoiceVisits := by
  have cuts : ImageCuts := imageCuts scalar vector paths files vm waits net
  have visits : ProcessLaunch.FreshVisits := freshVisitsOfImages cuts
  exact ⟨visits, ProcessLaunch.coreLaunchOfVisits visits, cuts.choice⟩

end Kernel.Proofs.Direct.ProcessSwitch
