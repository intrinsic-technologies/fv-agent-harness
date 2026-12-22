import Kernel.Proofs.ProcessSwitchImageVmMap
import Kernel.Proofs.AssemblyExecLoadBranch
import Kernel.Proofs.UserImageRunProgress

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessSwitch.VmImage (Pages)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c d f : PlatformState} {k j t n l : Nat} {i : Fin 16} {ip : Addr}

theorem ExecUnmapped.pagesFrame (u : ExecUnmapped w e sig b i l c t d) :
    Frame (Pages i) c.cpu.external d.cpu.external := by
  apply u.pageFrame.mono
  rintro q ⟨v,ne,page⟩
  exact ⟨page.1,fun leaf => page.2 i ne.symm (Direct.UserImage.leaf_pages i q leaf).bounds⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem elfPages {p : Addr} (hp : Pages i p) :
    Direct.ProcRecovery.Load.outside i 0x123fe40 p := by
  have area := hp.area
  unfold BootPT.area at area
  have cnt := Direct.UserMap.count_nat i
  have si := i.isLt
  have base : 47 * 2^30 ≤ (c6iMetalLayout.slotBase i).toNat := (c6iMetalLayout_slotBounds i).1
  refine ⟨?_,?_,?_,?_⟩
  · unfold Window; simp only [BitVec.reduceToNat]; omega
  · obtain ⟨v,ne,page⟩ := hp
    exact fun hit => page.2 i ne.symm (Direct.ProcRecovery.Load.entries_pages hit).bounds
  · unfold Window; omega
  · unfold Direct.ProcRecovery.Load.data Window; omega

theorem ExecLoaded.branchPages (v : ExecLoaded w e sig b k i j a n t d)
    (cut : CommitInput w e sig b k i ip j a) (hb : Booted pin w e b) :
    ∃ cost, Resume.PlanCost e sig (ExecBodyStep w e sig b i) cost t d (fun l f =>
      ExecLoadOutcome w e sig b i j a n l f ∧ Frame (Pages i) d.cpu.external f.cpu.external) := by
  obtain ⟨_,_,_,back⟩ := v.result.actual
  rcases back.status with ok | short
  · refine ⟨8 + execMapCost,?_⟩
    have first := (v.firstPlan hb ok).map (Q := ExecBodyStep w e sig b i)
      fun _ _ _ _ _ h => .inr (.inl (.inl h))
    refine first.bind (m := execMapCost) ?_
    rintro l f ⟨leaf,call,base⟩
    have fr := leaf.pagesFrame
    have run := (v.mapStart leaf).mapPlanPages cut hb call base
    apply (run.map (Q := ExecBodyStep w e sig b i) fun _ _ _ _ _ h => .inr (.inl h)).weaken
    rintro q g ⟨done,kept⟩
    exact ⟨.inl (v.mapped done),fr.trans kept⟩
  · have err : (view d).regs[0] ≠ 0 := by rw [short]; decide
    have last := (v.shortPlan hb err).map (Q := ExecBodyStep w e sig b i)
      fun _ _ _ _ _ h => .inr (.inl (.inl h))
    refine ⟨17,last.weaken ?_⟩
    rintro l f ⟨leaf,call⟩
    obtain ⟨rs,m,saved⟩ := v.saved
    exact ⟨.inr ⟨leaf.toExecKernelVisit,call,v.header.trans (leaf.frame.mono fun _ hp => .inl hp),
      v.replyFrame.trans (leaf.frame.mono fun _ hp => .inr (.inr (.inr (.inr hp)))),
      rs,m,saved.keep (leaf.frame.mono fun _ hp => .inr (.inr (.inr (.inl hp))))⟩,
      leaf.pagesFrame⟩

theorem ExecImageVisit.loadPages (v : ExecImageVisit w e sig b k i j a n l c)
    (cut : CommitInput w e sig b k i ip j a) (hb : Booted pin w e b) :
    ∃ cost, Resume.PlanCost e sig (ExecBodyStep w e sig b i) cost l c (fun q y =>
      ExecLoadOutcome w e sig b i j a n q y ∧ Frame (Pages i) c.cpu.external y.cpu.external) := by
  apply ExecBodyStep.continueWith ((v.unmapPlanS cut).map (Q := ExecBodyStep w e sig b i)
    fun _ _ _ _ _ h => .inl h)
  intro t d unmap
  have inode := (unmap.atLoad v hb).inodeResultS cut hb
  apply ExecBodyStep.continueWith (inode.map (Q := ExecBodyStep w e sig b i)
    fun _ _ _ _ _ h => .inr (.inr (.inl (.inr h))))
  rintro r f ⟨loaded,_,_,_,_,_,post,mt,_⟩
  have frame := unmap.pagesFrame.trans (((execElfFrame post).mono
    (Q := Pages i) fun _ hp => elfPages hp).trans (mt.direct.mem.mono fun _ hp => hp.input))
  obtain ⟨m,plan⟩ := loaded.branchPages cut hb
  exact ⟨m,plan.weaken fun out => ⟨out.1,frame.trans out.2⟩⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
