import Kernel.Proofs.RunServiceSwitch
import Kernel.Proofs.RegistryPCManaged

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Registry.Startup
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Direct Direct.RunService
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {model b c : PlatformState} {i j : Nat} {o : StepObs}

theorem online (hb : Booted pin w e model)
    (path : Span e sig (PC.protect (Schedule.StartCheck w e sig)) i b j c)
    (pre : DmaRun.ReadyBoot e sig model i b)
    (fr : Frame CounterBytes b.cpu.external c.cpu.external) :
    DmaRun.ReadyBoot e sig model j c :=
  boot_start pre hb (path.map fun _ _ _ _ _ h => h.1) fr

theorem offline (hb : Booted pin w e model)
    (path : Span e sig (PC.protect (Schedule.StartCheck w e sig)) i b j c)
    (pre : Unused e sig model i b) : Unused e sig model j c :=
  pre.through hb path (fun p => p.1.launch.live.quiet.2.2)

theorem tables (path : Span e sig (PC.protect (Schedule.StartCheck w e sig)) i b j c) :
    UserRun.TableFrame b c :=
  launch_tables (path.map (Q := PC.protect (LaunchStep w e sig)) fun _ _ _ _ _ p => ⟨p.1.launch,p.2⟩)

end Kernel.Proofs.Registry.Startup
