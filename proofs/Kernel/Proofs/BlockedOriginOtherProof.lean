import Kernel.Proofs.BlockedOriginGroups
import Kernel.Proofs.BlockedOriginOrdinary
import Kernel.Proofs.ProcessSwitchImageFdFinish
import Kernel.Proofs.ProcessSwitchImageNetJoin
import Kernel.Proofs.ProcessSwitchImagePathRows
import Kernel.Proofs.ProcessSwitchImageVmProof
import Kernel.Proofs.ProcessSwitchImageWaitTransfer
import Kernel.Proofs.ProcessSwitchOtherBound

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PipeRetry
set_option autoImplicit false

theorem otherBound : OtherBound :=
  otherBoundOfGroups pathBound ProcessSwitch.fdBound ProcessSwitch.VmImage.other
    (ProcessSwitch.waitBoundOf beforeBound ordinaryKeeps) ProcessSwitch.netOther
    ProcessSwitch.otherCalls ProcessSwitch.faultBound

end Kernel.Proofs.Direct.PipeRetry
