import Kernel.Proofs.BootContinuationRamfs
import Kernel.Proofs.ColdGuardRngSession
import Kernel.Proofs.NicAdminProbeSchedule
import Kernel.Proofs.RunMacAdmin

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Proofs.Checked.Ena
open scoped Kernel.Proofs.Direct.Service
openEnaInternals
set_option autoImplicit false
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {model a b c : PlatformState} {i j k l : Nat} {s : Addr} {r : NicAdmin.ResetPhase}
  {q : NicAdmin.Probe} {rs : List Nat} {R : Resume.Post}

namespace BootPair
open NicAdmin (ReadCheck Silent)

structure AfterRead (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (model : PlatformState) (k i : Nat) (b : PlatformState) (j : Nat) (c : PlatformState) : Prop where
  path : Span e sig (ReadCheck w e sig) i b j c
  frame : Frame (Registry.nicFixed w) b.cpu.external c.cpu.external
  kept : BeforeRoles w model c.cpu.external
  mac : RunMac.Cursor w e sig model j c
  session : ColdGuard.Session e sig model k c.cpu.external

end BootPair

end Kernel.Proofs.Direct
