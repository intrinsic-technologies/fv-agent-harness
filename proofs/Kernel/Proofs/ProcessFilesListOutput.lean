import Kernel.Proofs.ProcessFilesListCopy
import Kernel.Proofs.ProcessFilesListCheck

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open RunGuardCold.Fresh (SegEnd)
open Direct.ProcessFiles.Listing (Plan)
open VisitStatPath (VTick)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b a : PlatformState} {k n : Nat} {i : Fin 16} {Q : View → Prop}

theorem listOutput (handler : KernelHandler w e sig)
    (rd : HighCert.Ready w e a) (kc : KernelState a) (hm : restricted w a.cpu.external)
    (ne : i ≠ 0)
    (cert : ListTrack w (i ≠ 0) SysTransition.PhysKeep (fun _ => False)
      (UserCopy.Bulk.slotStores true i) n (view a) Q) :
    Plan w e sig b n k a fun l c =>
      SegEnd w e sig b k a l c ∧
      ∃ z, Q z ∧ Direct.HighCert.Matches (fun _ => False) z (view c) := by
  have root : OutRoot i a := fun zero => (ne zero).elim
  have path := CopyGuard.Caller.PlanCost.weaken (HighCert.FileTrack.follow (i := k) cert
    (UserCopy.Bulk.slotStores.protects rd.world true i)
    handler rd kc (.refl _) (.refl _) Direct.HighCert.Policy.none trivial
    (fun p => outPause p)) fun h => h.2
  have keep := CopyGuard.Caller.costCarry
    (H := fun _ z => restricted w z.cpu.external ∧ OutRoot i z)
    (X := DentsVisit w e sig b) (CopyGuard.Caller.PlanCost.history path) ⟨hm,root⟩ (by
      intro t u v obs _ hit old
      have raw : OutRaw w e sig i t u v obs := ⟨⟨⟨hit.1.1.1,hit.1.1.2.1⟩,hit.1.2⟩,hit.2⟩
      have rich := outPromote raw old.2
      have trace := hit.1.1.1
      refine ⟨⟨.inr (.inr ⟨i,rich,ne,HighCert.slotEdgeK_of hit⟩),outPaired b rd.world rich old.1⟩,
        trace.retain old.1,?_⟩
      intro zero v' act
      rw [trace.root] at act
      exact old.2 zero v' act)
  refine (CopyGuard.Caller.PlanCost.history (CopyGuard.Caller.PlanCost.map
    (Q := DentsVisit w e sig b) keep (fun _ _ _ _ _ hit => hit.2))).weaken ?_
  rintro l c ⟨body,_,⟨raw,_,res⟩,_⟩
  have seg := outSeg b (i := i) (Q := Q)
    (raw.map fun _ _ _ _ _ hit => ⟨⟨⟨hit.1.1.1,hit.1.1.2.1⟩,hit.1.2⟩,hit.2⟩)
    (body.map fun _ _ _ _ _ hit => VTick.tick hit) res
  obtain ⟨_,_,_,_,z,post,mt,_⟩ := res
  exact ⟨seg.1,z,post,mt⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
