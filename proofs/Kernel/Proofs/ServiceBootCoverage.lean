import Kernel.Proofs.ColdPhaseCoverage
import Kernel.Proofs.PortCodecResetHistory
import Kernel.Proofs.ServiceBootBranch

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PortCodec
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions

set_option autoImplicit false
set_option maxHeartbeats 350000

theorem AtResetPC.bootCoverage {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b x : PlatformState} {i : Nat} (h : AtResetPC w e sig b i x) (hb : Booted pin w e b) :
    RunIngress.BootCoverage e sig b i := by
  obtain ⟨_,_,_,_,_,ret,out,post,_⟩ := h.1
  have start := ret.afterAt.base
  exact (start.bootCoverage hb).extend start.reached.actual start.reached.covered
    ((out.bootSpan (ret.start hb)).trans (post.bootSpan out))

end Kernel.Proofs.Direct.PortCodec
