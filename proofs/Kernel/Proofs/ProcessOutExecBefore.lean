import Kernel.Proofs.ProcessOutExecBody

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside.Exec
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotModel.ProcessRun.Family
set_option autoImplicit false
set_option maxRecDepth 8192

def Before (P : Check) : Check :=
  fun k a c o => WithInodes P k a c o ∧ a.cpu.RIP ≠ 0x200cae

def LoadBefore : Prop :=
  ∀ {w e sig b k i j a n l c ip}, ExecImageVisit w e sig b k i j a n l c →
    CommitInput w e sig b k i ip j a → Booted pin w e b →
    ∃ cost, Resume.PlanCost e sig (Before (ExecBodyStep w e sig b i)) cost l c
      (fun q y => ExecLoadOutcome w e sig b i j a n q y ∧
        Frame ExecLoadQueueBytes c.cpu.external y.cpu.external)

def ContextBefore : Prop :=
  ∀ {w e sig b k i j a n t d ip}, ExecMapped w e sig b i j a n t d →
    CommitInput w e sig b k i ip j a →
    ∃ cost, Resume.PlanCost e sig (Before (ExecBodyStep w e sig b i)) cost t d
      (fun l f => (∃ u z, ExecVectors w e sig b i j a n u z ∧
        ExecCommitted w e sig b i j a z.cpu.external l f) ∧
        Frame ExecLoadQueueBytes d.cpu.external f.cpu.external)

def Fresh : Prop :=
  ∀ {w e sig b k i j a n t} {d : PlatformState} {l f ip}, ExecCommitted w e sig b i j a d.cpu.external l f →
    ExecVectors w e sig b i j a n t d → CommitInput w e sig b k i ip j a →
    ExecReplyWords i a.cpu.external →
    Resume.PlanCost e sig (WithInodes (ExecLeafTick w e sig)) 37 l f (fun u c =>
      ExecFreshVisit w e sig b k i u c ∧ Frame FreshWords f.cpu.external c.cpu.external)

end Kernel.Proofs.Direct.ProcessOutside.Exec
