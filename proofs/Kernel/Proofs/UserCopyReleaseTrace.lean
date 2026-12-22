import Kernel.Proofs.ProcessRingsReleaseCopy
import Kernel.Proofs.UserCopyScanPlan
import Kernel.Proofs.RunGuardPhysicalReleasePlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.CopyGuard
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun (entryAddr)
open Kernel.Proofs.Direct.SlotModel.FaultDispatch (ExitStack Resources)
open Kernel.Proofs.Direct.NetRun.DenialVisit (Widen)
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close (ReleaseP UsedAt Retains)
open Kernel.Proofs.Direct.SlotModel.ProcessRun (releaseCost releasedRam)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option pp.structureInstances false

copy_no_replay Kernel.Proofs.CopyExit [
  Kernel.Proofs.Direct.RunGuardCold.ScanLog.followRelease => Kernel.Proofs.Direct.CopyGuard.followReleaseTrap
] in Kernel.Proofs.Direct.SlotModel.ProcessRun.releaseTrace

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {b : PlatformState} {s i : Fin 16} {ad ret : Addr}

theorem releaseTrace (he : EnvValid c6iMetalLayout e) (sel : SlotModel.Trap.Selected w e s b)
    (pc : b.cpu.RIP = 0x200f70) (sp : b.cpu.GPR[4] = ad+40#64)
    (arg : b.cpu.GPR[7] = entryAddr i) (ha : ExitStack ad)
    (fetch : memLoad b.cpu.external (ad+40) 64 = ret) (r : Resources i b.cpu.external)
    (cur : ramReadU32 b.cpu.external lm.currentSlotAddr = s.val.toUInt32) :
    Resume.PlanCost e sig (WithNoEntry (RunGuardCold.ScanLog.LiveTrapTick
      (Widen (ReleaseP (UsedAt (releasedRam (view b) i ad)))) w e sig))
      (releaseCost (view b) i ad) k b
      (fun j c => SlotModel.ReleaseVisit w e sig s i ad ret k b j c ∧
        Retains b.cpu.external c.cpu.external ∧
        Span e sig (SlotModel.FaultDispatch.AvoidTrap.Step
          (ReleaseP (UsedAt (releasedRam (view b) i ad))) w e sig) k b j c ∧
        ∀ q, UsedAt c.cpu.external q → UsedAt (releasedRam (view b) i ad) q) :=
  Kernel.Proofs.CopyExit.Kernel.Proofs.Direct.SlotModel.ProcessRun.releaseTrace he sel pc sp arg ha fetch r cur

end Kernel.Proofs.Direct.CopyGuard
