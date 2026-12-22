import Kernel.Proofs.ProcessSwitchImageVmStack
import Kernel.Proofs.FamilyExecSlotRestore

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessSwitch.VmImage (Pages)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Fin 16}
  {a b c d f : PlatformState} {k j n l t u : Nat} {ip : Addr}

theorem ExecCommitted.freshPlanPages (v : ExecCommitted w e sig b i j a d.cpu.external l f)
    (vec : ExecVectors w e sig b i j a n t d) (cut : CommitInput w e sig b k i ip j a)
    (words : ExecReplyWords i a.cpu.external) :
    Resume.PlanCost e sig (ExecLeafTick w e sig) 37 l f (fun u c =>
      ExecFreshVisit w e sig b k i u c ∧ Frame BootPT.area d.cpu.external c.cpu.external) := by
  obtain ⟨_,_,_,here,_,_,_⟩ := cut.history
  have plan := v.toExecRestoring.toExecKernelVisit.finishLeafPlanS here.boot
    (v.successFrom vec cut words) fun post mt => by
      have mem := execRaxActual post.2 mt
      exact ⟨mem.frame.mono (fun _ => .inl),mem.breaks⟩
  apply plan.weaken
  rintro u c ⟨next,z,⟨sch,eq⟩,mt⟩
  have mem := execRaxActual eq mt
  have state : ExecRestoring w e sig b i j a d.cpu.external u c :=
    ⟨next,mem.context v.context,mem.unowned v.unowned,v.frame.trans mem.frame⟩
  exact ⟨state.freshFrom vec cut ⟨mt.pc.trans sch.pc,by rw [mt.regs,sch.sp],by rw [mt.regs,sch.tf],
    (mt.mem.load (by direct_bounds)).trans sch.ret⟩,
    state.frame.mono fun _ hp => .inl (.inr (.inr (.inr (.inr hp))))⟩

theorem ExecVectors.freshPlanPages (vec : ExecVectors w e sig b i j a n t d)
    (cut : CommitInput w e sig b k i ip j a) (words : ExecReplyWords i a.cpu.external) :
    Resume.PlanCost e sig (ExecRestoreTickS i w e sig) execFreshCost t d (fun l f =>
      ExecFreshVisit w e sig b k i l f ∧ Frame BootPT.area d.cpu.external f.cpu.external) := by
  obtain ⟨_,_,_,here,_,_,_⟩ := cut.history
  refine (vec.restorePlanQ cut).bind (m := 3 + 37) ?_
  rintro l1 c1 ⟨v,_⟩
  have tail : Resume.PlanCost e sig (ExecLeafTick w e sig) (3 + 37) l1 c1 (fun l f =>
      ExecFreshVisit w e sig b k i l f ∧ Frame BootPT.area d.cpu.external f.cpu.external) := by
    refine (v.breakPlanQ vec here.boot).bind (m := 37) ?_
    rintro l2 c2 ⟨written,_⟩
    exact written.freshPlanPages vec cut words
  exact tail.map fun _ _ _ _ _ h => .inl (.inl h)

theorem ExecMapped.contextPages (v : ExecMapped w e sig b i j a n t d)
    (cut : CommitInput w e sig b k i ip j a) (words : ExecReplyWords i a.cpu.external) :
    ∃ cost, Resume.PlanCost e sig (ExecBodyStep w e sig b i) cost t d (fun l f =>
      ExecFreshVisit w e sig b k i l f ∧ Frame (Pages i) d.cpu.external f.cpu.external) := by
  obtain ⟨m,_,stack⟩ := v.stackPlanPages cut
  have first := stack.map (Q := ExecBodyStep w e sig b i)
    fun _ _ _ _ _ h => .inr (.inr (.inl h))
  refine ⟨m + execFreshCost,first.bind (m := execFreshCost) ?_⟩
  rintro l f ⟨vec,fr⟩
  have restore := (vec.freshPlanPages cut words).map (Q := ExecBodyStep w e sig b i)
    fun _ _ _ _ _ h => .inr (.inr h)
  exact restore.weaken fun out => ⟨out.1,(fr.trans out.2).mono fun _ hp => hp.area⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
