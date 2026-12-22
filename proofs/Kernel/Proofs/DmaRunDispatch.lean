import Kernel.Proofs.RunServiceRegistration
import Kernel.Proofs.DmaRunDualRequest
import Kernel.Proofs.RunServiceGetpid

namespace Kernel.Proofs.Direct.DmaRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open SlotModel.SysTransition (RequestStep IssuedCall DispatchStep)
open RunService (QuietCpu AcqSafe ReceiveInterval Unused Managed)
open SlotModel.SysTransition.History (Scheduled)
open SlotModel.TrapLanding.Debug (Physical)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z : PlatformState} {j k l n cost : Nat} {up : Bool} {i : Fin 16}
  {ip r : Addr} {o : StepObs}

theorem Dual.registration (old : Dual up e sig b k x) :
    RunService.Registration e sig b k x := by
  cases up
  · exact .inl old
  · exact Managed.registration old

variable [Kernel.Proofs.NetworkConfig]

theorem dispatchDual (hb : Booted pin w e b) (old : Dual up e sig b k x)
    (out : Scheduled w e sig b j i ip k x cost r l y) : Dual up e sig b l y :=
  old.requested hb out.entry out.dispatch.path out.queued

end Kernel.Proofs.Direct.DmaRun
