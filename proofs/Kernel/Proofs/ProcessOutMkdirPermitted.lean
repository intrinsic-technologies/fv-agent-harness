import Kernel.Proofs.ProcessOutsideHandler
import Kernel.Proofs.VisitMkdirBody

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside.Mkdir
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.KernelObjects.Ramfs
open SlotModel.SysTransition (IssuedCall)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
set_option autoImplicit false
set_option maxRecDepth 8192

def InodeStep (p : Nat) : Check := fun _ a c _ =>
  Frame (Window (inodeAddr p).toNat 8296) a.cpu.external c.cpu.external

def Surviving (e : PlatformEnv) (sig : SignalSchedule) (l : Nat) (h : PlatformState) :
    Resume.Post := fun t c =>
  ∀ p, p < 256 → inoSize c.cpu.external p ≠ 0 → Span e sig (InodeStep p) l h t c

def Permitted : Prop :=
  ∀ {w e sig b j i n ip l h}, PhysicalEntry LiveQueueVisits w e sig b j i →
    IssuedCall w e sig b j i n ip → ProcessFiles.Arrived w e sig b j i ip 12 l h →
    ProcessRun.field (traceWith e sig b j) i ProcessRun.lm.procFsCapOff ≠ 0 →
    ∃ m, Resume.PlanCost e sig (SlotModel.FsRun.Resolve.CallTickS w e sig) (17+m) l h (fun t c =>
      RunGuardCold.Fresh.RepliedW w e sig b j i ip t c ∧
      (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock ∧ Surviving e sig l h t c)

end Kernel.Proofs.Direct.ProcessOutside.Mkdir
