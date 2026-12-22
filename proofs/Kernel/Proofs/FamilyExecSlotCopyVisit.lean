import Kernel.Proofs.FamilyExecSlotCopy
import Kernel.Proofs.FamilyExecCommitCopyVisit

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.RoleLoader (ArgBuffer)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Fin 16}
  {a b d : PlatformState} {k j t : Nat} {ip va src len ret : Addr}

theorem ExecKernelVisit.copyVisitPlanS (v : ExecKernelVisit w e sig b i j a t d)
    (cut : CommitInput w e sig b k i ip j a) (hb : Booted pin w e b)
    (call : ExecStackCopy i va src len ret (view d))
    (low : ret.toNat < 2^30) (buf : ArgBuffer src len) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (ExecCopyTickS i w e sig) cost t d
      (ExecCopyVisit w e sig b i j a va src len ret t d) := by
  obtain ⟨cost,pos,plan⟩ := v.copyPlanS cut hb call low buf
  exact ⟨cost,pos,plan.history.weaken fun out =>
    v.copied hb call low buf (out.1.map (Q := ExecCopyTick i w e sig) fun _ _ _ _ _ s => s.old)
      out.2.2⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
