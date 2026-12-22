import Kernel.Proofs.ProcessOutExecInterfaces
import Kernel.Proofs.AssemblyExecSchedule

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside.Exec
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotModel.ProcessRun.Family
set_option autoImplicit false
set_option maxRecDepth 8192

def WithInodes (P : Check) : Check :=
  fun k a b o => P k a b o ∧ Frame (Window 0x222ae0 0x206800) a.cpu.external b.cpu.external

def Load : Prop :=
  ∀ {w e sig b k i j a n l c ip}, ExecImageVisit w e sig b k i j a n l c →
    CommitInput w e sig b k i ip j a → Booted pin w e b →
    ∃ cost, Resume.PlanCost e sig (WithInodes (ExecBodyStep w e sig b i)) cost l c
      (fun q y => ExecLoadOutcome w e sig b i j a n q y ∧
        Frame ExecLoadQueueBytes c.cpu.external y.cpu.external)

def Context : Prop :=
  ∀ {w e sig b k i j a n t d ip}, ExecMapped w e sig b i j a n t d →
    CommitInput w e sig b k i ip j a → ExecReplyWords i a.cpu.external →
    ∃ cost, Resume.PlanCost e sig (WithInodes (ExecBodyStep w e sig b i)) cost t d
      (fun l f => ExecFreshVisit w e sig b k i l f ∧
        Frame ExecLoadQueueBytes d.cpu.external f.cpu.external)

end Kernel.Proofs.Direct.ProcessOutside.Exec
