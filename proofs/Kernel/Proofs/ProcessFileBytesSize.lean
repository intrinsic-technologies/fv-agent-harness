import Kernel.Proofs.ProcessFileBytesRounds
import Kernel.Proofs.ProcessFilesWriteLeafEnd

namespace Kernel.Proofs.Direct.ProcessFileBytes
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Guarantees Kernel.Proofs.KernelObjects.Ramfs
open FsRun SlotModel.RamfsWrite ProcessFiles ProcessFiles.WriteLeaf
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000

theorem Point.extend {m : Ram} {i p : Nat} {u : ProcessView.Files.Inode}
    {tag sz : Addr} {v : UInt8} (src : Point u p tag v m) (hi : i < 256)
    (grow : (inoSize m i).toNat ≤ sz.toNat) (old : RamfsInv poolWords m)
    (new : RamfsInv poolWords (memStore m (inodeAddr i + 8) sz)) :
    Point u p tag v (memStore m (inodeAddr i + 8) sz) := by
  obtain ⟨gen,live,byte⟩ := src.sampleEq
  rw [generation_read] at gen
  rw [size_read] at live
  have limit := old.size u.val u.isLt
  have hp : p/4096 < 2048 := by omega
  rw [← ProcessFiles.WriteLeaf.sampleAt m u hp] at byte
  have ai : (inodeAddr i + 8).toNat = (inodeAddr i).toNat + 8 :=
    fieldAddr_toNat hi (c := 8) (by decide)
  have au : (inodeAddr u.val + 8).toNat = (inodeAddr u.val).toNat + 8 :=
    fieldAddr_toNat u.isLt (c := 8) (by decide)
  have := inodeAddr_bounds hi
  have := inodeAddr_bounds u.isLt
  have := blkAddr_bounds u.isLt hp
  let r := memStore m (inodeAddr i + 8) sz
  have len : p < (inoSize r u.val).toNat := by
    by_cases same : i = u.val
    · unfold r
      rw [same,inoSize,word64_at]
      rw [same] at grow
      omega
    have := inodeAddr_apart hi u.isLt same
    have eq : inoSize r u.val = inoSize m u.val :=
      read_past _ _ _ _ _ (by unfold Separate; omega)
    rw [eq]
    exact live
  have id : inoId r u.val = inoId m u.val := by
    unfold inoId r
    apply read_past
    unfold Separate
    by_cases same : i = u.val
    · subst i
      omega
    have := inodeAddr_apart hi u.isLt same
    omega
  have blk : inoBlk r u.val (p/4096) = inoBlk m u.val (p/4096) := by
    unfold inoBlk r
    apply read_past
    unfold Separate
    by_cases same : i = u.val
    · subst i
      omega
    have := inodeAddr_apart hi u.isLt same
    omega
  have pool : PoolFrame m r := by
    refine Frame.afterWrite _ _ _ (.refl _) (by omega) ?_
    intro a h _ _
    have lo : 0x100000000 ≤ a.toNat := h.1
    omega
  have same : sample r r u.val p = sample m m u.val p := by
    simp only [sample,blk]
    exact sampleFrame old u.isLt hp pool
  have result := Point.ofSample (u := u) new (Frame.refl _) len
  change Point u p (inoId r u.val) (sample r r u.val p) r at result
  rw [id,same,gen,byte] at result
  exact result

end Kernel.Proofs.Direct.ProcessFileBytes
