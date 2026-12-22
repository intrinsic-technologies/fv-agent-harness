import Kernel.Proofs.ProcessOutExec
import Kernel.Proofs.RunGuardPhysicalReleasePlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open NetRun.DenialVisit (Widen)
open Direct.ProcessRun (entryAddr lm)
open SlotModel (ReleaseVisit)
open SlotModel.FaultDispatch (ExitStack Resources)
open SlotModel.FsRecovery.Close (ReleaseP UsedAt Retains)
open SlotModel.ProcessRun (releaseCost releasedRam)
set_option autoImplicit false
set_option maxRecDepth 8192

def WithUpdate (P : Check) : Check :=
  fun k x y o => P k x y o ∧ ProcessFiles.Update x.cpu.external y.cpu.external

def ProcRelease : Prop :=
  ∀ {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
    {b : PlatformState} {s i : Fin 16} {ad ret : Addr},
    EnvValid c6iMetalLayout e → SlotModel.Trap.Selected w e s b →
    b.cpu.RIP = 0x200f70 → b.cpu.GPR[4] = ad+40#64 → b.cpu.GPR[7] = entryAddr i →
    ExitStack ad → memLoad b.cpu.external (ad+40) 64 = ret → Resources i b.cpu.external →
    ramReadU32 b.cpu.external lm.currentSlotAddr = s.val.toUInt32 →
    FsRun.RuntimeTables w b.cpu.external →
    Resume.PlanCost e sig (WithUpdate (RunGuardCold.ScanLog.LiveTrapTick
      (Widen (ReleaseP (UsedAt (releasedRam (view b) i ad)))) w e sig))
      (releaseCost (view b) i ad) k b
      (fun j c => ReleaseVisit w e sig s i ad ret k b j c ∧
        Retains b.cpu.external c.cpu.external ∧
        Span e sig (SlotModel.FaultDispatch.AvoidTrap.Step
          (ReleaseP (UsedAt (releasedRam (view b) i ad))) w e sig) k b j c ∧
        ∀ q, UsedAt c.cpu.external q → UsedAt (releasedRam (view b) i ad) q)

end Kernel.Proofs.Direct.ProcessOutside
