import Kernel.Proofs.ColdGuardPagingNicFailure
import Kernel.Proofs.ServiceBootAdmin
import Kernel.Proofs.ServiceBootResponse

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.BootPair
open Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Execution RunIngress

set_option autoImplicit false
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {model a b c : PlatformState} {l i j : Nat}

theorem ResetBranch.bootSpan (post : ResetBranch w e sig model l a i b j c)
    (out : RunGuardCold.Response w e sig model l a i b) :
    Span e sig (BootCheck e sig) i b j c := by
  rcases post.exit with ⟨_,_,_,res,_,dma,_,_,admin⟩ | ⟨_,res,_⟩
  · exact res.boot.trans (admin.bootSpan res.ready dma (res.base out.boot.read.setup.base))
  · exact res.boot

theorem ResetOrReport.bootSpan (post : ResetOrReport w e sig model l a i b j c)
    (out : RunGuardCold.Response w e sig model l a i b) :
    Span e sig (BootCheck e sig) i b j c := by
  rcases post.exit with ⟨branch,_⟩ | ⟨_,_,_,_,_,report⟩
  · exact branch.bootSpan out
  · exact post.offlineBoot report.pc

end Kernel.Proofs.Direct.BootPair
