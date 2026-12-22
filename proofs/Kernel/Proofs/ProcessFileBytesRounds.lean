import Kernel.Proofs.ProcessFileBytesAllocate

namespace Kernel.Proofs.Direct.SlotModel.RamfsWrite
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Guarantees
open _root_.Kernel.Proofs.Direct.FsRun _root_.Kernel.Proofs.KernelObjects.Ramfs
open _root_.Kernel.Proofs.Direct.SlotModel.ColdGuardWrite
open _root_.Kernel.Proofs.Direct.SlotModel.StackCopy
open _root_.Kernel.Proofs.Direct.ProcessFileBytes (Point Inodes sampleCopyPrefix)
open _root_.Kernel.Proofs.Direct.ProcessFiles.WriteLeaf (Owned sample samplePick fsGetBlock getBlockSize)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1100000

variable {w : InitialWorld} {C : Prop} {K : Addr → Prop} {m r : Ram}
    {s off len tag : Addr} {u : ProcessView.Files.Inode} {p i j k n : Nat}
    {v : UInt8} {x y : View}

theorem Rounds.countLower (path : Rounds i off len m k r j n) : k ≤ j := by
  induction path with
  | complete | short => exact Nat.le_refl _
  | step _ _ _ ih => exact Nat.le_trans (Nat.le_add_right _ _) ih

theorem ByteTrack.next (safe : Away w K) (wr : Writer x s i) (more : k < x.regs[1].toNat)
    (loop : Loop x s i k y) (cur : Current w x s i m y.ram)
    (src : Point u p tag v y.ram) :
    ByteTrack w C K (Point u p tag v) 16 y (fun z => Current w x s i m z.ram ∧
      ColdGuardWrite.Checked x s i k z.ram z ∧ z.ram = y.ram) := by
  refine (ByteTrack.fromPoint safe src
    (Local.Kernel.Proofs.Direct.SlotModel.ColdGuardWrite.chunk
      loop wr.stack wr.hi wr.room more)).weaken fun z h => ?_
  rw [h.ram]
  exact ⟨cur,h,rfl⟩

theorem Rounds.byteTrack (path : Rounds i x.regs[6] x.regs[1] m k r j n)
    (hw : valid w) (safe : Away w K) (wr : Writer x s i)
    (loop : Loop x s i k y) (cur : Current w x s i m y.ram)
    (own : Owned m) (fs : RamfsInv poolWords m) (live : p < (inoSize m u.val).toNat)
    (miss : ¬ (u.val = i ∧ x.regs[6].toNat ≤ p ∧ p < x.regs[6].toNat+j)) :
    ByteTrack w C K (Point u p (inoId m u.val) (sample m y.ram u.val p)) n y
      (fun z => Ended w x s i j r z ∧ Sequence w x s i m k y.ram r j z.ram) := by
  induction path generalizing y with
  | complete done =>
    have src := Point.ofSample (u := u) fs (cur.model.mono Inodes.metadata) live
    refine (ByteTrack.fromPoint safe src
      (Local.Kernel.Proofs.Direct.SlotModel.ColdGuardWrite.loop_test
        loop (Nat.le_of_eq done))).weaken ?_
    rintro z ⟨test,mem⟩
    refine ⟨⟨by rw [mem]; exact cur,test.toLoopRegs,
      test.pc.trans (ite_eq_left (Nat.le_of_eq done.symm)),by rw [mem]; exact loop.locals⟩,
      .done ?_⟩
    rw [mem]
    exact Frame.refl _
  | short more hole full =>
    have src := Point.ofSample (u := u) fs (cur.model.mono Inodes.metadata) live
    refine (ByteTrack.next safe wr more loop cur src).bind ?_
    rintro t ⟨now,h,eq⟩
    refine (ByteTrack.fromPoint safe (x := t) (by rw [eq]; exact src)
      (noFree h wr.stack now.state ((now.blockEq wr more).trans hole) now.model full)).weaken ?_
    rintro z ⟨pc,regs,mem⟩
    refine ⟨⟨?_,regs,pc,?_⟩,.done ?_⟩
    · rw [mem]
      exact ⟨scratch_state wr.stack now.state,now.changed.trans (scratch_changed t wr.stack),
        scratch_meta wr.stack now.model⟩
    · rw [mem]
      exact scratch_locals wr.stack h.locals
    · rw [mem,← eq]
      exact stackPool wr.stack (scratch_frame t wr.stack)
  | @step m k a cost r j n more pick rest ih =>
    have src := Point.ofSample (u := u) fs (cur.model.mono Inodes.metadata) live
    have idx := blockBound wr.room more
    have bound : k + part x k ≤ j := rest.countLower
    have lim := fs.size u.val u.isLt
    have hp : p/4096 < 2048 := by omega
    have next := fsGetBlock fs wr.hi idx pick
    have owns := own.getBlock fs wr.hi idx pick
    have same := getBlockId fs wr.hi idx pick u.isLt
    have present : p < (inoSize a u.val).toNat := by
      rw [getBlockSize fs wr.hi idx pick u.isLt]
      exact live
    refine (ByteTrack.next safe wr more loop cur src).bind ?_
    rintro t ⟨now,h,eq⟩
    have get := pick.byteTrack (C := C) (u := u) hw safe wr more now h own fs live
    rw [eq] at get
    refine get.bind ?_
    rintro z ⟨ready,got⟩
    have value := samplePick own fs wr.hi idx got u.isLt hp
    have chunk := Point.copy (C := C) (u := u) hw safe wr more ready owns next present bound miss
    rw [same,value] at chunk
    refine chunk.bind ?_
    rintro q ⟨again,post,copy⟩
    have unchanged := sampleCopyPrefix owns next wr more ready.model ready.nonzero
      (copiedOutside wr.stack copy) u.isLt hp bound miss
    have tail := ih again post owns next present miss
    rw [same,unchanged,value] at tail
    exact tail.weaken fun _ last =>
      ⟨last.1,.step more got ready.toCurrent ready.nonzero copy last.2⟩

end Kernel.Proofs.Direct.SlotModel.RamfsWrite
