import Kernel.Proofs.ProcessFileBlocksState

namespace Kernel.Proofs.Direct.ProcessFiles.WriteLeaf
open X86.Machine X86Proofs X86Proofs.Refine Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.SymbolRegions FsRun
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {m n : Ram}

theorem Owned.retain (old : Owned m) (bounds : Bound m)
    (same : ∀ a k, a < 256 → k < 2048 → inoBlk n a k ≠ 0 → inoBlk n a k = inoBlk m a k)
    (keep : ∀ a k, a < 256 → k < 2048 → inoBlk n a k ≠ 0 →
      (inoBlk m a k).toNat - 1 < 64 * poolWords →
      BlkUsed m ((inoBlk m a k).toNat - 1) → BlkUsed n ((inoBlk m a k).toNat - 1)) :
    Owned n := by
  constructor
  · intro a k ha hk nz
    have eq := same a k ha hk nz
    have pos : (inoBlk m a k).toNat ≠ 0 :=
      fun z => nz (eq.trans (BitVec.eq_of_toNat_eq z))
    have := bounds a k ha hk
    rw [eq]
    exact keep a k ha hk nz (by omega) (old.used a k ha hk (fun z => nz (eq.trans z)))
  · intro a k b l ha hk hb hl nz eq
    have other : inoBlk n b l ≠ 0 := fun zero => nz (eq.trans zero)
    rw [same b l hb hl other,same a k ha hk nz] at eq
    have prev : inoBlk m a k ≠ 0 := fun z => nz ((same a k ha hk nz).trans z)
    exact old.unique _ _ _ _ ha hk hb hl prev eq

theorem CheckedBlocks.retain (old : CheckedBlocks m)
    (same : ∀ a k, a < 256 → k < 2048 → inoBlk n a k ≠ 0 →
      inoBlk n a k = inoBlk m a k ∧ inoSize n a = inoSize m a)
    (keep : ∀ a k, a < 256 → k < 2048 → inoBlk n a k ≠ 0 →
      (inoBlk m a k).toNat - 1 < 64 * poolWords →
      BlkUsed m ((inoBlk m a k).toNat - 1) → BlkUsed n ((inoBlk m a k).toNat - 1)) :
    CheckedBlocks n := by
  have own := old.toBlocks.toOwned.retain old.bound
    (fun a k ha hk nz => (same a k ha hk nz).1) keep
  refine ⟨⟨own,?_⟩,?_⟩
  · intro a k ha hk nz
    obtain ⟨eq,size⟩ := same a k ha hk nz
    rw [eq] at nz
    rw [size]
    exact old.live a k ha hk nz
  · intro a k ha hk
    by_cases z : inoBlk n a k = 0
    · rw [z]; exact Nat.zero_le _
    rw [(same a k ha hk z).1]
    exact old.bound a k ha hk

theorem CheckedBlocks.ofAgree (old : CheckedBlocks m)
    (agree : AgreeOn ramfsInvSupport m n) : CheckedBlocks n := by
  have h := MetaAgree.of_agreeOn agree (by simp [ramfsInvSupport])
  apply old.retain
  · exact fun a k ha hk _ => ⟨(h.blk a k ha hk).symm,(h.size ha).symm⟩
  · intro a k _ _ _ lt used
    have bb := bitmapAddr_bounds (w := ((inoBlk m a k).toNat-1)/64)
      (by have := pool_size.2.2; omega)
    unfold BlkUsed
    have eq : bitmapWord m (((inoBlk m a k).toNat-1)/64) =
        bitmapWord n (((inoBlk m a k).toNat-1)/64) :=
      agreeOn_load agree (r := blkBitmapRegion) (by simp [ramfsInvSupport]) bb.1 bb.2
    rw [← eq]
    exact used

theorem CheckedBlocks.frame (old : CheckedBlocks m) (fr : Frame Metadata m n) :
    CheckedBlocks n := old.ofAgree (metadata_agreement fr)

theorem CheckedBlocks.framed : Regular.Framed CheckedBlocks := by
  intro m n fr old
  exact old.frame (fr.mono fun _ hp => TableBytes.records (.inl hp))

end Kernel.Proofs.Direct.ProcessFiles.WriteLeaf
