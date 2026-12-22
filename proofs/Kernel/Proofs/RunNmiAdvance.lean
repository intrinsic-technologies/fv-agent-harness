import Kernel.Proofs.RunNmiAtUser
import Kernel.Proofs.AssemblyRun

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunNmi
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.Assembly (Here User Advance)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 280000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {b x y z : PlatformState} {k : Nat} {i : Fin 16} {o r : StepObs}

namespace UserRoundTrip
variable (p : UserRoundTrip i w e sig k x y z o r)
include p

theorem iretTick (b : PlatformState) : Assembly.Tick w e sig b (k+1) y z r :=
  ⟨p.landing.1,p.handlerControl,p.runLeave,p.modelLeave,.inl p.trip.restore.uart⟩

theorem resumedHere (cur : Here w e sig b (k+1) y) (post : User w e sig b (k+2) z i) :
    Here w e sig b (k+2) z := by
  obtain ⟨cov,atZ,_⟩ := p.trip.leave.actual cur.atIndex cur.covered
  exact ⟨cur.boot,cov,atZ,⟨cur.inv.1.snoc p.trip.leave p.runLeave,.stop (.user post)⟩,
    ⟨cur.intact.frame.trans p.runLeave.frame,p.resumeControl.text,p.resumeControl.masked⟩,
    p.trip.leave.timing.2.2.1.trans cur.cfg⟩

theorem advanceTo (post : User w e sig b (k+2) z i) : Advance w e sig b (k+1) y :=
  ⟨p.modelLeave,.inr ⟨z,r,p.trip.leave,p.runLeave,p.resumeControl,.stop (.user post)⟩⟩

end UserRoundTrip

end Kernel.Proofs.Direct.RunNmi
