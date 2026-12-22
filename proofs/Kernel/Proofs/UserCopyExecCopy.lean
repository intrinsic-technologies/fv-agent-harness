import Kernel.Proofs.FamilyExecSlotCopyVisitStack
import Kernel.Proofs.UserCopyCallerReplay
import Kernel.Proofs.UserCopyCallerOut
import Kernel.Proofs.UserCopyCallerSite
import Kernel.Proofs.UserCopyCallerCost
import Kernel.Proofs.UserCopyTrackFollowKernel

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.RoleLoader (ArgBuffer)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Fin 16}
  {a b d : PlatformState} {k j n t : Nat} {ip va src len ret : Addr}

caller_track [
  Kernel.Proofs.Direct.SlotModel.StackCopyS.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.UserCopy.Bulk.copyOutEntry =>
    Kernel.Proofs.Direct.SlotModel.StackCopy.UserCopy.Bulk.callerOutS
] in
  Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.ExecStackCopy.trackS

theorem ExecKernelVisit.copyPlanChecked (v : ExecKernelVisit w e sig b i j a t d)
    (cut : CommitInput w e sig b k i ip j a) (hb : Booted pin w e b)
    (call : ExecStackCopy i va src len ret (view d))
    (low : ret.toNat < 2^30) (buf : ArgBuffer src len) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (CopyGuard.WithSite e sig i (ExecCopyTickS i w e sig))
      cost t d (fun _ f =>
        HighCert.KernelResult (fun _ => False) w e d (ExecCopyResult i va src len ret (view d)) f) := by
  obtain ⟨n,run⟩ :=
    Kernel.Proofs.CopyTrack.Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.ExecStackCopy.trackS
      call (w := w) hb.1 low buf v.resources.io.data (v.selected.image.slots i)
      (v.resources.io.slots i) v.selected.ready.present
  have ready := HighCert.Ready.ofImage v.selected.ready v.selected.image v.resources.dma
  have handler : KernelHandler w e sig := kernelHandler hb.2.1
  have plan := HighCert.ATrackUS.follow (i := t) run (UserCopy.Bulk.slotStores.protects hb.1 true i)
    handler ready v.selected.kernel (.refl _) (.refl _)
    (HighCert.policyBacking d.cpu.external Direct.HighCert.Policy.none)
    ⟨trivial,fun _ hp => hp⟩ (fun pause => Selected.physPauseAvoid pause)
    (CopyGuard.Caller.kernel handler)
  have carried := CopyGuard.Caller.costCarry
    (X := fun q z _ _ => BootPair.ModelReplay w e sig q z ∧ z.cpu.CR3 = c6iMetalLayout.slotPml4 i)
    (H := fun _ y => restricted w y.cpu.external ∧ y.cpu.CR3 = c6iMetalLayout.slotPml4 i)
    plan ⟨v.availableFrom cut,v.selected.root⟩
    (fun _ chk cur => ⟨⟨chk.1.1.1.modelReplay cur.1,cur.2⟩,
      chk.1.1.1.retain cur.1,chk.1.1.1.root.trans cur.2⟩)
  refine ⟨n+1,by omega,?_⟩
  exact (carried.map (Q := ExecCopyTickS i w e sig) fun _ _ _ _ _ h => h).weaken
    fun out => out.1.2

theorem ExecKernelVisit.copyVisitPlanChecked (v : ExecKernelVisit w e sig b i j a t d)
    (cut : CommitInput w e sig b k i ip j a) (hb : Booted pin w e b)
    (call : ExecStackCopy i va src len ret (view d))
    (low : ret.toNat < 2^30) (buf : ArgBuffer src len) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (CopyGuard.WithSite e sig i (ExecCopyTickS i w e sig))
      cost t d (ExecCopyVisit w e sig b i j a va src len ret t d) := by
  obtain ⟨cost,pos,plan⟩ := v.copyPlanChecked cut hb call low buf
  exact ⟨cost,pos,plan.history.weaken fun out =>
    v.copied hb call low buf (out.1.map (Q := ExecCopyTick i w e sig) fun _ _ _ _ _ s => s.1.old)
      out.2.2⟩

theorem ExecStackState.copyPlanChecked (v : ExecStackState w e sig b i j a n t d)
    (cut : CommitInput w e sig b k i ip j a) (hb : Booted pin w e b)
    (call : ExecStackCopy i va src len ret (view d))
    (low : ret.toNat < 2^30) (buf : ArgBuffer src len) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (CopyGuard.WithSite e sig i (ExecStackTickS i w e sig))
      cost t d (fun l f =>
        ExecStackState w e sig b i j a n l f ∧ ExecCopyVisit w e sig b i j a va src len ret t d l f) := by
  obtain ⟨cost,pos,plan⟩ := v.toExecKernelVisit.copyVisitPlanChecked cut hb call low buf
  refine ⟨cost,pos,(plan.map (Q := CopyGuard.WithSite e sig i (ExecStackTickS i w e sig))
    fun _ _ _ _ _ h => ⟨.inr h.1,h.2⟩).weaken ?_⟩
  exact fun out => ⟨v.advance out.toExecKernelVisit out.frame out.result.pages,out⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
