import Kernel.Proofs.NicExecCounters
import Kernel.Proofs.NicExecPrePostSpan
import Kernel.Proofs.NicExecGuard

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicExec
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions
open scoped Kernel.Proofs.Direct.Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a x y : PlatformState} {i k j : Nat} {o : StepObs} {P : Check}
  {cfg : Ena.Config} {m : Ram} {d : Ena.Device} {t : BusCpu}

theorem CommandKeep.quiet (q : Quiet w e sig k x y o)
    (dma : x.nic.cfg.dma = c6iMetalLayout.nicDma) : CommandKeep e sig k x y o :=
  .writable dma q.tracked.quiet.2.2 q.retired

theorem BeforePost.guarded (h : BeforePost e sig b k x)
    (path : Span e sig (Guarded w e sig) k x j y) :
    BeforePost e sig b j y ∧ Frame RunService.CqPage x.cpu.external y.cpu.external :=
  h.preserved path fun dma q => .quiet q.1 dma

end Kernel.Proofs.Direct.NicExec
