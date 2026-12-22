import Kernel.Proofs.LoaderBoundaryColdOnline
import Kernel.Proofs.ConsoleSafetyStep

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.LoaderBoundary.AtHandoff
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 240000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {model b c : PlatformState} {i j : Nat}
    (h : AtHandoff w e sig model i b j c)
include h

theorem preUser (atI : traceWith e sig model i = b)
    (pre : Console.PreUser (traceWith e sig model) i) :
    Console.PreUser (traceWith e sig model) j := by
  have cov : CoveredPrefix e sig model i := fun k lt gap => pre k lt (gap_at_user gap)
  apply pre.through
  intro k lo hi
  have step := (h.steps.traced atI cov).2.2 k lo hi
  have dma : DmaTracked RoleWrites w e sig k (traceWith e sig model k)
      (traceWith e sig model (k+1)) (obsWith e sig model k) := step.1.1.1
  rw [dma.priv]
  decide

theorem segments (seg : UserInstr.Segments b.cpu) : UserInstr.Segments c.cpu :=
  h.fields.2.segments seg

end Kernel.Proofs.Direct.LoaderBoundary.AtHandoff
