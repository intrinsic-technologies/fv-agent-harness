import Kernel.Proofs.RegistryPCScheduled
import Kernel.Proofs.EntryRestoreStringRamfs

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Registry.PC
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Direct Direct.EntryRestore.Handoff
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {b : PlatformState}

theorem scheduledRamfs (hb : Booted pin w e b) (sig : SignalSchedule) :
    Resume.PlanCost e sig (RunGuardCold.Tracked w e sig) (Ramfs.total w) 0 b
      (fun i a => (∃ k, Ramfs.Returned w e sig b k i a) ∧
        Before (traceWith e sig b) i ∧ StringReady a) :=
  scheduledWithDirection hb sig (fun h => (LoaderBoundary.Direction.Checked.Ramfs.run h).direction)

end Kernel.Proofs.Registry.PC
