import Kernel.Proofs.ProcessOutExecRelease
import Kernel.Proofs.ProcessOutReleaseLive
import Kernel.Proofs.AssemblyExecImage

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside.Exec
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

open SlotModel.ProcessRun.Family

def ImageAlong : Prop :=
  ∀ {w e sig b k i ip j a n}, CommitInput w e sig b k i ip j a →
    i ≠ 0 → SlotModel.ProcessRun.ExecPre.InodeSource a.cpu.external n → n ≠ 2 →
    Resume.PlanCost e sig (ExecImageTickS i w e sig) (execImageCost i (view a)) j a
      (fun l c => ExecImageVisit w e sig b k i j a n l c ∧ AtImageCall w e sig b i a l c ∧
        Release.Along (traceWith e sig b) j l)

def ReleaseAlong : Prop :=
  ∀ {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
    {b : PlatformState} {s i : Fin 16} {ad ret : Addr},
    EnvValid c6iMetalLayout e → SlotModel.Trap.Selected w e s b →
    b.cpu.RIP = 0x200f70 → b.cpu.GPR[4] = ad+40#64 → b.cpu.GPR[7] = entryAddr i →
    ExitStack ad → memLoad b.cpu.external (ad+40) 64 = ret → Resources i b.cpu.external →
    ramReadU32 b.cpu.external lm.currentSlotAddr = s.val.toUInt32 →
    Resume.PlanCost e sig (RunGuardCold.ScanLog.TrapTick
      (Widen (ReleaseP (UsedAt (releasedRam (view b) i ad)))) w e sig)
      (releaseCost (view b) i ad) k b
      (fun j c => ReleaseVisit w e sig s i ad ret k b j c ∧
        (∀ {start}, traceWith e sig start k = b → CoveredPrefix e sig start k →
          Release.Along (traceWith e sig start) k j) ∧
        Retains b.cpu.external c.cpu.external ∧
        Span e sig (SlotModel.FaultDispatch.AvoidTrap.Step
          (ReleaseP (UsedAt (releasedRam (view b) i ad))) w e sig) k b j c ∧
        ∀ q, UsedAt c.cpu.external q → UsedAt (releasedRam (view b) i ad) q)

end Kernel.Proofs.Direct.ProcessOutside.Exec
