import Kernel.Proofs.FamilyExecSlotCopyVisit
import Kernel.Proofs.FamilyExecSlotResetPlan
import Kernel.Proofs.FamilyExecCommitStack

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Fin 16}
  {a b d : PlatformState} {k j n t cost : Nat} {ip va src len ret : Addr} {Q : View → Prop}

theorem ExecStackState.leafPlanS (v : ExecStackState w e sig b i j a n t d)
    (hb : Booted pin w e b) (proof : Registry.PC.PhysicalJournal.Cert cost (view d) Q)
    (keep : ∀ {z}, Q z → Frame ExecStackLocal d.cpu.external z.ram) :
    Resume.PlanCost e sig (ExecStackTickS i w e sig) cost t d (fun l f =>
      ExecStackState w e sig b i j a n l f ∧ Frame ExecStackLocal d.cpu.external f.cpu.external ∧
        ∃ z, Q z ∧ Matches z (view f)) := by
  have plan := v.toExecKernelVisit.leafPlan hb proof fun h =>
    (keep h).mono fun _ hp => ExecStackLocal.leaf hp
  apply (plan.map (Q := ExecStackTickS i w e sig) fun _ _ _ _ _ h => .inl h).weaken
  intro l f out
  obtain ⟨z,h,mt⟩ := out.result
  have fr := (keep h).trans (mt.mem.mono fun _ hp => ExecStackLocal.input hp)
  exact ⟨v.advance out.toExecKernelVisit (fr.mono fun _ hp => .inl hp)
    (fr.mono fun q hp => .inr (Direct.UserState.pages_area i q hp)),fr,z,h,mt⟩

theorem ExecStackState.copyPlanS (v : ExecStackState w e sig b i j a n t d)
    (cut : CommitInput w e sig b k i ip j a) (hb : Booted pin w e b)
    (call : ExecStackCopy i va src len ret (view d))
    (low : ret.toNat < 2^30) (buf : Direct.RoleLoader.ArgBuffer src len) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (ExecStackTickS i w e sig) cost t d (fun l f =>
      ExecStackState w e sig b i j a n l f ∧ ExecCopyVisit w e sig b i j a va src len ret t d l f) := by
  obtain ⟨cost,pos,plan⟩ := v.toExecKernelVisit.copyVisitPlanS cut hb call low buf
  refine ⟨cost,pos,(plan.map (Q := ExecStackTickS i w e sig) fun _ _ _ _ _ h => .inr h).weaken ?_⟩
  exact fun out => ⟨v.advance out.toExecKernelVisit out.frame out.result.pages,out⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
