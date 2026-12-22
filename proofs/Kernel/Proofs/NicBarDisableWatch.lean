import Kernel.Proofs.NicBarDisablePoll
import Kernel.Proofs.NicAdminSubmitReturned

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicBar.LinkDisable
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena Kernel.Spec.Guarantees
open Kernel.Spec.Platform Kernel.Spec.Execution Kernel.Spec.World Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Registry
open NicAdmin.Submit (CallReturned PollEdge)
open FlowCert (disableBytes)
open scoped Kernel.Proofs.Direct.Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {start k j h : Nat} {up : Bool} {o : StepObs}

theorem Watch.step (pre : Watch e sig b start h up k x)
    (edge : Edge e sig k x y o) (chk : PollEdge w e sig k x y o) :
    Watch e sig b start h up (k+1) y := by
  obtain ⟨_,ret,cpu⟩ := chk.cpu
  exact pre.advance edge chk.pre.live.quiet.2.2 ret cpu

theorem Watch.through (pre : Watch e sig b start h up k x)
    (path : Span e sig (PC.protect (PollEdge w e sig)) k x j y) :
    Watch e sig b start h up j y :=
  path.fold (Watch e sig b start h up) pre (fun _ _ _ _ inv edge chk => inv.step edge chk.1)

end Kernel.Proofs.Direct.NicBar.LinkDisable
