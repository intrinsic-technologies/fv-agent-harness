import Kernel.Proofs.RegistryPCFirstHorizon
import Kernel.Proofs.ScheduleRunLogFirst

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Registry
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Direct
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {up : Bool}
  {model a : PlatformState} {i : Nat}

theorem Scheduled.startUserLogged (h : Scheduled w e sig model up i a)
    (hb : Booted pin w e model)
    (before : PC.Before (traceWith e sig model) i) (tables : UserRun.TableFrame model a)
    (pc : a.cpu.RIP = 0x20815d) (rsp : a.cpu.GPR[4] = 0x123ffd0)
    (init : RoleLoader.Initial w a.cpu.external)
    (sys : UserState.System a.cpu) (dbg : a.cpu.IA32_DEBUGCTL.extractLsb' 2 1 = 0)
    (dev : if up then DmaRun.ReadyBoot e sig model i a else RunService.Unused e sig model i a) :
    Resume.PlanCost e sig (FirstStep w e sig) 243 i a
      (BootPair.FirstVisit (FirstLaunch w e sig model up i a)) :=
  h.startRecorded hb before tables init sys dbg dev
    (h.startupLogged hb.2.1 pc rsp init.counters init.run (init.context .service))

end Kernel.Proofs.Registry
