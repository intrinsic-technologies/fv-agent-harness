import Kernel.Proofs.RunGuardPhysicalReclaim
import Kernel.Proofs.RunGuardPhysicalDecision
import Kernel.Proofs.ScheduleRunParkInstallTrace
import Kernel.Proofs.ScheduleRunParkScanTrace
import Kernel.Proofs.ScheduleRunParkDenialRank

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open NetRun.DenialVisit (PassiveBytes Waiting Answer)
open Assembly.Slice (UserResources)
open SlotModel.Schedule (roundSlot)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

inductive RankedTick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (k : Nat) (x y : PlatformState) (o : StepObs) : Prop where
  | saved {i : Fin 16} {f : Addr} : ReturnLog.Saved PassiveBytes w e sig i f k x y o →
      RankedTick w e sig k x y o
  | fresh : ReturnLog.Fresh PassiveBytes w e sig k x y o → RankedTick w e sig k x y o
  | reclaim {i : Fin 16} : ReclaimEvent w e sig i k x y o → RankedTick w e sig k x y o
  | scan : ScanLog.KernelTick ScanLog.kept w e sig k x y o → RankedTick w e sig k x y o
  | retry : ParkScanTick w e sig (some 0) k x y o → RankedTick w e sig k x y o
  | install {owner : Fin 16} :
      ParkInstallTick e sig (Schedule.ChangeDetail w e sig owner) k x y o → RankedTick w e sig k x y o

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x c z : PlatformState} {k l cost t total : Nat} {i v : Fin 16} {ret : Addr}

end Kernel.Proofs.Direct.RunGuardCold
