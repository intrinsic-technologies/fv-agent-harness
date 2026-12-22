import Kernel.Proofs.RunServiceAcq
import Kernel.Proofs.SysTransitionDelivery
import Kernel.Proofs.TrapLandingPriority

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct.ProcessRun
open Kernel.Proofs.Direct.SlotModel.TrapLanding.Debug (Physical)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

variable {I : Invariant} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k j n t : Nat} {b c d : PlatformState} {i : Fin 16} {ip : Addr}

structure Arrival (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j n t : Nat) (i : Fin 16) (ip : Addr)
    (k : Nat) (d : PlatformState) : Prop extends AtDispatchEntry w e sig b j i ip k d where
  issued : IssuedCall w e sig b j i n ip
  tables : UserRun.TableFrame b d
  marked : RunService.Marked e sig b t k d
  registered : EgressRun.Registered d
  physical : Span e sig (Physical w e sig) (j+1) (traceWith e sig b (j+1)) k d

end Kernel.Proofs.Direct.SlotModel.SysTransition
