import Kernel.Proofs.ProcessFileSparseRows
import Kernel.Proofs.ProcessFilesBoot

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.WriteLeaf
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Proofs.KernelObjects.Ramfs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {m : Ram} {w : InitialWorld}

omit [Kernel.Proofs.NetworkConfig] in
theorem initialHoles (start : Initial m) :
    ∀ a k, a < 256 → a ≠ 2 → k < 2048 → inoBlk m a k = 0 := by
  obtain ⟨_,r,init,fr⟩ := start.origin
  intro a k ha other hk
  have loc : Inside (fun p => InitialBytes p ∧
      ∀ q : Nat, q < 256 → ¬ Window (q * 8296 + 0x222b00) 4 p) (blkAddr a k) 4 := by
    unfold Inside
    rw [blkAddr_toNat ha hk]
    refine ⟨by omega,by omega,?_⟩
    intro p lo hi
    constructor
    · unfold InitialBytes Window
      by_cases early : a < 3 <;> omega
    intro q _
    unfold Window
    by_cases earlier : q ≤ a <;> omega
  exact (fr.load (n := 32) loc).trans (init.holes a k ha other hk)

omit [Kernel.Proofs.NetworkConfig] in
private theorem firstPointer (start : Initial m) (key : FsRun.Protected w m)
    {a k : Nat} (ha : a < 256) (hk : k < 2048) (nz : inoBlk m a k ≠ 0) :
    a = 2 ∧ k < FsRun.keyPages w ∧ (inoBlk m a k).toNat = k + 1 := by
  have eq : a = 2 := by
    by_cases ne : a = 2
    · exact ne
    exact (nz (initialHoles start a k ha ne hk)).elim
  subst a
  rw [key.key_blk k hk] at nz ⊢
  by_cases used : k < FsRun.keyPages w
  · rw [ite_eq_left used,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    exact ⟨rfl,used,rfl⟩
  exact (nz (ite_eq_right used)).elim

omit [Kernel.Proofs.NetworkConfig] in
theorem installedBlocks (start : Initial m) (key : FsRun.Protected w m)
    (hw : valid w) : Blocks m := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro a k ha hk nz
    obtain ⟨_,used,ptr⟩ := firstPointer start key ha hk nz
    rw [ptr,Nat.add_sub_cancel]
    exact key.key_used k used
  · intro a k b l ha hk hb hl nz eq
    obtain ⟨i,_,ka⟩ := firstPointer start key ha hk nz
    obtain ⟨j,_,lb⟩ := firstPointer start key hb hl (fun zero => nz (eq.trans zero))
    rw [eq,lb] at ka
    exact ⟨i.trans j.symm,by omega⟩
  · intro a k ha hk nz
    obtain ⟨i,used,_⟩ := firstPointer start key ha hk nz
    have limit := (key_length hw).2.1
    rw [i,key.key_size,bump,addr_nat (by omega)]
    unfold FsRun.keyPages at used
    omega

theorem initialBlocks : BlocksAtStart := by
  intro w e sig b j boot first
  rcases (ProcessBoundary.family.work.physical.user boot first.covered first.1).hit with
    ⟨_,_,src⟩ | ⟨priv,_,_⟩
  · exact installedBlocks (checkedFirst boot first) src.resources.tables.boot.key boot.1
  exact absurd (priv.symm.trans first.1) (by decide)

end Kernel.Proofs.Direct.ProcessFiles.WriteLeaf
