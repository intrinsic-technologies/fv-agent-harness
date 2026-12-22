import Kernel.Proofs.ProcessOutsideHandler
import Kernel.Proofs.ProcessOutRenameResolve

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside.Chmod
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.KernelObjects.Ramfs
open SlotModel.SysTransition (IssuedCall)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
set_option autoImplicit false
set_option maxRecDepth 8192

def Keep (p : Addr) : Prop :=
  SlotModel.SysTransition.History.Protected p ∨ ∃ i, i < 256 ∧ Window (inodeAddr i).toNat 8296 p ∧
    (i < 3 ∨ p.toNat < (inodeAddr i).toNat + 16 ∨ (inodeAddr i).toNat + 20 ≤ p.toNat)

def Step (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k a c o => Registry.PC.Avoid.Step Keep w e sig k a c o ∨ ResolveTick w e sig k a c o

def Permitted : Prop :=
  ∀ {w e sig b j i n ip l h}, PhysicalEntry LiveQueueVisits w e sig b j i →
    IssuedCall w e sig b j i n ip → ProcessFiles.Arrived w e sig b j i ip 10 l h →
    ProcessRun.field (traceWith e sig b j) i ProcessRun.lm.procFsCapOff ≠ 0 →
    ∃ m, Resume.PlanCost e sig (Step w e sig) (14+m) l h (fun t c =>
      RunGuardCold.Fresh.RepliedW w e sig b j i ip t c ∧
      (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock)

end Kernel.Proofs.Direct.ProcessOutside.Chmod
