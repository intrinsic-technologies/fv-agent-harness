import Kernel.Proofs.ProcessFilesRemoveEdit
import Kernel.Proofs.ProcessFilesBirth

namespace Kernel.Proofs.Direct.ProcessFiles
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees.ProcessView.Files
open Kernel.Proofs.KernelObjects.Ramfs
open SlotModel.FsRun.Open.Rollback (unlinked links)
open SlotModel.FsRun.Paths.Remove (Edited Change Untouched)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {m n r s : Ram} {j k : Nat}

structure Removed (m n : Ram) (j : Nat) : Prop where
  other : ∀ k, k < 256 → j ≠ k → Fields m n k
  gone : inoId n j = 0 ∨ inoNlink n j = 0
  live : inoId n j ≠ 0 →
    inoId m j = inoId n j ∧ inoSize m j = inoSize n j ∧
    ∀ b, b < 2048 → inoBlk m j b = inoBlk n j b

theorem Removed.frame (rm : Removed m n j) (hj : j < 256)
    (first : Frame (Window 0x222ae0 0x206800) r m)
    (last : Frame (Window 0x222ae0 0x206800) n s) : Removed r s j := by
  have a := Fields.table first hj
  have b := Fields.table last hj
  refine ⟨?_,?_,?_⟩
  · exact fun k hk ne c bits fit => (Fields.table first hk c bits fit).trans
      ((rm.other k hk ne c bits fit).trans (Fields.table last hk c bits fit))
  · rw [← b.id,← b.links]
    exact rm.gone
  intro live
  obtain ⟨gen,len,blk⟩ := rm.live (by rw [b.id]; exact live)
  refine ⟨a.id.trans (gen.trans b.id),?_,fun i hi =>
    (a.block hi).trans ((blk i hi).trans (b.block hi))⟩
  exact (a 8 64 (by decide)).trans (len.trans (b 8 64 (by decide)))

theorem Removed.ofEdit {rs : ProcessRun.Regs} {x : View} (edit : Edited rs m j x)
    (lo : 4 ≤ j) (hi : j < 256) : Removed m x.ram j := by
  have front := Change.clearLink m lo hi (s := 0x123fef8) ⟨by decide,by decide⟩
  have off : ∀ {n : Ram}, Change j 0x123fef8 m n →
      ∀ k, k < 256 → j ≠ k → Fields m n k := by
    intro n change k hk ne
    have := inodeAddr_bounds hk
    have := inodeAddr_apart hi hk ne
    refine Fields.of_slot hk (change.frame.mono ?_)
    intro p hp
    unfold Untouched Window
    unfold Window at hp
    simp only [BitVec.reduceToNat]
    omega
  rcases edit.2.2 with eq | ⟨z,freed,_,_,eq⟩
  · rw [eq]
    refine ⟨off front,.inr ?_,?_⟩
    · unfold inoNlink unlinked
      exact read_back _ _ _ (by decide) (by decide)
    intro _
    have same (c bits : Nat) (fit : c + bits / 8 ≤ 8296)
        (sep : c + bits / 8 ≤ 28 ∨ 32 ≤ c) :
        memLoad m (inodeAddr j + BitVec.ofNat 64 c) bits =
          memLoad (unlinked m j) (inodeAddr j + BitVec.ofNat 64 c) bits := by
      have := inodeAddr_bounds hi
      have src := links hi
      have dst := fieldAddr_toNat hi (c := c) (by omega)
      exact (load_store_apart m 0#32 (by omega)
        (apart_ino hi hi src dst (by decide) (l := bits / 8) fit (by omega))
        (by omega) (Nat.le_refl _)).symm
    refine ⟨?_,same 8 64 (by decide) (by decide),?_⟩
    · have gen := same 0 64 (by decide) (by decide)
      rw [BitVec.add_zero] at gen
      exact gen
    intro b hb
    have blk := same (104 + 4 * b) 32 (by omega) (by omega)
    unfold inodeAddr at blk
    rw [← BitVec.ofNat_add,← Nat.add_assoc] at blk
    exact blk
  rw [eq]
  have zero := clearGeneration hi z
  exact ⟨off (front.trans (Change.free lo hi ⟨by decide,by decide⟩ freed)),
    .inl zero,fun live => (live zero).elim⟩

theorem Removed.delta {x y : PlatformState} {p : Fin 16}
    (rm : Removed x.cpu.external y.cpu.external j)
    (fs : RamfsInv FsRun.poolWords x.cpu.external)
    (pool : Frame c6iMetalLayout.ramfsPool.contains x.cpu.external y.cpu.external) :
    Delta x y p := by
  intro u live
  rw [generation_read] at live
  obtain ⟨gen,len,blk⟩ : inoId x.cpu.external u.val = inoId y.cpu.external u.val ∧
      inoSize x.cpu.external u.val = inoSize y.cpu.external u.val ∧
      ∀ b, b < 2048 → inoBlk x.cpu.external u.val b = inoBlk y.cpu.external u.val b := by
    by_cases eq : j = u.val
    · subst j
      exact rm.live live
    have keep := rm.other u.val u.isLt eq
    exact ⟨keep.id,keep 8 64 (by decide),fun _ hi => keep.block hi⟩
  have same : generation y.cpu.external u = generation x.cpu.external u := by
    rw [generation_read,generation_read,gen]
  refine ⟨fun ch => (ch same).elim,fun _ ch => (ch ?_).elim⟩
  apply List.ext_getElem
  · simp only [contents,List.length_ofFn,size_read,len]
  intro pos _ lt
  rw [contents,List.length_ofFn,size_read] at lt
  have limit := fs.size u.val u.isLt
  have idx : pos / 4096 < 2048 := by omega
  simp only [contents,List.getElem_ofFn,byte,block_read _ u idx,← blk _ idx]
  split
  · rfl
  · unfold ramReadByte
    exact congrArg (fun v : Option UInt8 => v.getD 0)
      (pool _ (poolAddress (pos := pos) (fs.blk _ _ u.isLt idx)))

end Kernel.Proofs.Direct.ProcessFiles
