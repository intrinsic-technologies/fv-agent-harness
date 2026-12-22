import Kernel.Proofs.WordCompareOpenRollback
import Kernel.Proofs.WordCompareOpenAfter
import Kernel.Proofs.WordCompareOpenSuccess

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Open
open X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.FdPipe
open Kernel.Proofs.KernelObjects.Ramfs (RamfsInv SecretInv inodeAddr inodeAddr_bounds inRegions_head)
open Kernel.Proofs.SymbolRegions (blkBitmapRegion)
open Direct.FsRecovery.Inode (saved_frame)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000

variable {x y z : View} {i words : Nat} {rs : Regs}

namespace Rollback

def writes (i : Nat) : List Prelude.MemoryRegion :=
  [⟨(inodeAddr i).toNat+28,4⟩,⟨0x123fec8,8⟩,⟨0x123fec0,8⟩,
   ⟨(inodeAddr i).toNat,8296⟩,blkBitmapRegion]

theorem Post.frame (h : Post x words i y) (hi : i < 256) :
    RamWriteFrame x.ram y.ram (writes i) := by
  have := inodeAddr_bounds hi
  have := links hi
  have clear : RamWriteFrame x.ram (unlinked x.ram i) [⟨(inodeAddr i).toNat+28,4⟩] :=
    (RamWriteFrame.refl _ _).memStore _ (inRegions_head (by dsimp only; omega))
  have start := clear.trans_append (pushed_frame _ 0x203eea)
  exact (start.trans_append (saved_frame Ofile.stack _ x.regs[5])).trans_append h.effects.writes

theorem range (hi : i < 256) :
    ∀ w ∈ writes i, 0x222ae0 ≤ w.start ∧ w.start + w.size ≤ 0x123fed0 := by
  have := inodeAddr_bounds hi
  intro w hw
  simp only [writes,List.mem_cons,List.mem_nil_iff,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl
  · dsimp only; omega
  · decide
  · decide
  · dsimp only; omega
  · decide

theorem Post.saved (h : Post x words i y) (hi : i < 256) (before : Saved rs x.ram) :
    Saved rs y.ram :=
  before.below (h.frame hi) fun w hw => Nat.le_trans (range hi w hw).2 (by decide)

end Rollback

namespace Mode

def Failed (rs : Regs) (x : View) (words i : Nat) (z : View) : Prop :=
  ∃ y u, After x i none y ∧ Rollback.Post y words i u ∧ Returned rs u z

def failureCost (x : View) (i : Nat) :=
  cost x + (Rollback.cost (output x i none) x.regs[5] i + 8)

end Mode
end Kernel.Proofs.Direct.SlotModel.FsRun.Open
