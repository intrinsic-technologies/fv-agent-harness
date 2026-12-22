import Kernel.Proofs.ProcessFilesRelease
import Kernel.Proofs.ProcessFilesMarked
import Kernel.Proofs.ProcessRunTailEffects

namespace Kernel.Proofs.Direct.ProcessFiles
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Proofs.KernelObjects.Ramfs
open SlotModel.ProcessRun (cwd cwdRam contextRam tailRam context_frame cwd_frame
  context_cwd files_bound published_frame tail_entries)
open Direct.FsRecovery (Bounded)
open Direct.FsRecovery.Fork (output_frame)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {m : Ram} {p c : Fin 16}

theorem Survive.cwd (c : Fin 16) (small : (SlotModel.ProcessRun.cwd m p).toNat < 256) :
    Survive m (cwdRam m p c) := by
  have base := Direct.ProcessRun.field_nat c (off := 724) (by decide)
  have ref := KernelObjects.Proc.inodeRefs_toNat small
  have exactRef : (KernelObjects.Proc.inodeRefs (SlotModel.ProcessRun.cwd m p)).toNat =
      (inodeAddr (SlotModel.ProcessRun.cwd m p).toNat).toNat + 32 := by
    rw [inodeAddr_toNat small,ref]; omega
  unfold cwdRam
  dsimp only
  refine Survive.trans (n := memStore m (Direct.ProcessRun.fieldAddr c 724)
    (SlotModel.ProcessRun.cwd m p)) ?_ (Survive.trans ?_
    (Survive.off (KernelObjects.FdPipe.Linked.store_frame _ _ _ (by decide)) (.inr (by decide))))
  · apply Survive.off (KernelObjects.FdPipe.Linked.store_frame _ _ _ (by omega))
    left; omega
  intro j hj _ off bits range
  have := inodeAddr_bounds small
  have := inodeAddr_bounds hj
  have field := fieldAddr_toNat hj (c := off) (by omega)
  symm
  exact load_store_apart _ _ (by omega)
    (apart_ino small hj exactRef field (by decide) (l := bits / 8) (by omega) (by omega))
    (by omega) (Nat.le_refl _)

theorem Survive.forkTail (diff : p ≠ c) (small : (SlotModel.ProcessRun.cwd m p).toNat < 256)
    (bound : Bounded m p) (bp : Addr) : Survive m (tailRam m bp p c) := by
  have hi : (SlotModel.ProcessRun.cwd (contextRam m p c) p).toNat < 256 := by
    rw [context_cwd]; exact small
  refine Survive.trans (Survive.of_frame ((context_frame m p c).mono ?_))
    ((Survive.cwd c hi).trans ((Survive.of_frame
      ((output_frame diff (files_bound c small bound) bp).mono ?_)).trans
        (Survive.of_frame ((published_frame _ c).mono ?_))))
  · intro q h
    unfold SlotModel.ProcessRun.outsideContext
    unfold Window at *
    constructor <;> omega
  · intro q h
    unfold Window at h
    exact ⟨Direct.FsRecovery.fixed_high c (by omega),.inl (by omega)⟩
  · intro q h
    unfold Window at *
    omega

end Kernel.Proofs.Direct.ProcessFiles
