import Kernel.Proofs.ProcessFilesRenameTransition
import Kernel.Proofs.ProcessFileBlocksClear
import Kernel.Proofs.ProcessFileRegularResult

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Rename.Trace
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.Ramfs
open ProcessFiles.WriteLeaf (CheckedBlocks)
open Paths.Remove (detached)
open Paths (nameUpdate)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000

variable {m n : Ram} {o j d t : Nat}

theorem NameStores.blocks (run : NameStores o m j n) (ho : o < 256)
    (old : CheckedBlocks m) : CheckedBlocks n := by
  have step {a : Ram} {k : Nat} (prev : CheckedBlocks a) (small : k ≤ 60) (v : BitVec 8) :
      CheckedBlocks (nameUpdate a o k v) := by
    have addr := Resolve.field_toNat ho (k := k) (by omega)
    exact prev.header ho v (c := 40+k) (addr.trans (Nat.add_assoc _ _ _)) (by omega) (by omega)
  induction run with
  | limit => exact step old (by decide) _
  | nul small _ => exact step old (Nat.le_of_lt small) _
  | step small _ _ ih => exact ih (step old (Nat.le_of_lt small) _)

theorem Released.blocks (h : Released m t n) (old : CheckedBlocks m) : CheckedBlocks n := by
  obtain ⟨_,ht,r,fr,_,eff,out⟩ := h
  have pre : CheckedBlocks r := by
    rcases fr with rfl | rfl
    · exact old
    refine old.frame ((callFrame m).mono ?_)
    intro p hp
    rcases hp with w | w
    · unfold Window at *
      omega
    unfold Window
    omega
  have save : Frame Direct.FsRun.Metadata (detached r t)
      (memStore (detached r t) 0x123fed8 (0x204cd7#64)) := by
    refine Frame.afterWrite _ _ _ (.refl _) (by decide) ?_
    intro p hp lo hi
    simp only [BitVec.reduceToNat] at lo hi
    unfold Direct.FsRun.Metadata Window at hp
    omega
  exact ((pre.header ht (0#64) (fieldAddr_toNat ht (c := 24) (by decide))
      (by decide) (by decide)).frame save).release ht ⟨by decide,by decide⟩ eff out

theorem Edited.blocks (h : Edited m o t d n) (ho : o < 256)
    (old : CheckedBlocks m) : CheckedBlocks n := by
  obtain ⟨a,prep,stores⟩ := h
  have first : CheckedBlocks a := by
    rcases prep with ⟨_,rfl⟩ | rel
    · exact old
    exact rel.blocks old
  exact stores.blocks ho (first.header ho (BitVec.ofNat 32 d)
    (fieldAddr_toNat ho (c := 24) (by decide)) (by decide) (by decide))

end Kernel.Proofs.Direct.SlotModel.FsRun.Rename.Trace

namespace Kernel.Proofs.Direct.ProcessFiles
open WriteLeaf (CheckedBlocks)

variable [Kernel.Proofs.NetworkConfig]

theorem renameBlocks : Regular.AtResult CheckedBlocks RenameAt := by
  intro w e sig b j i n ip t c _ _ out old
  rcases out.transition with keep | ⟨_,_,_,before,_,_,_,_,_,_,accepted,after⟩
  · exact old.frame (keep.mono fun _ hp => .inl (.inl hp))
  have first := old.frame (before.mono fun _ hp => .inl (.inl hp))
  refine WriteLeaf.CheckedBlocks.frame ?_ (after.mono fun _ hp => .inl (.inl hp))
  obtain ⟨_,hi,_,_,_,_,_,same | moved⟩ := accepted
  · rw [same.2]
    exact first
  exact moved.2.2.blocks hi first

end Kernel.Proofs.Direct.ProcessFiles
