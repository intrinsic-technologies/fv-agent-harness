import Kernel.Proofs.SysTransitionJournal
import Kernel.Proofs.SysTransitionPidCut
import Kernel.Proofs.RegistryPCChannels
import Kernel.Proofs.FsRunReturnUser

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {j h l u : Nat} {b c a : PlatformState} {i : Fin 16} {ret ip f : Addr}

theorem ExitRecord.channels {owners : FsRun.Owners}
    (path : Span e sig (ExitRecord w e sig i f) l c u a)
    (atL : traceWith e sig b l = c) (cov : CoveredPrefix e sig b l)
    (src : Registry.ChannelState (traceWith e sig b) l owners) :
    Registry.ChannelState (traceWith e sig b) u owners :=
  src.framed (P := Direct.Schedule.Recorded e sig (ExitStep w e sig i f))
    atL cov path fun s => ⟨s.2.roles,s.2.files⟩

end Kernel.Proofs.Direct.SlotModel.SysTransition
