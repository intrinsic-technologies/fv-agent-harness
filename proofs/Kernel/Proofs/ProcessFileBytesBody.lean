import Kernel.Proofs.ProcessFileBytesFinish
import Kernel.Proofs.ProcessFilesWriteLeafUpdate

namespace Kernel.Proofs.Direct.SlotModel.RamfsWrite
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Guarantees
open _root_.Kernel.Proofs.Direct.FsRun _root_.Kernel.Proofs.KernelObjects.Ramfs
open _root_.Kernel.Proofs.Direct.SlotModel.ColdGuardWrite
open _root_.Kernel.Proofs.Direct.SlotModel.StackCopy
open _root_.Kernel.Proofs.Direct.ProcessFileBytes (Point Inodes sampleFillPrefix)
open _root_.Kernel.Proofs.Direct.ProcessFiles.WriteLeaf
  (Owned sample sampleFrame sampleSequence fsGetBlock)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1100000

variable {x y : View} {s off len tag : Addr} {i j k n p : Nat} {m a r t : Ram}
    {w : InitialWorld} {C : Prop} {K : Addr → Prop} {u : ProcessView.Files.Inode} {b : UInt8}

theorem Rounds.generation (path : Rounds i off len m k r j n)
    (hi : i < 256) (room : off.toNat + len.toNat ≤ 0x800000)
    (fs : RamfsInv poolWords m) (u : ProcessView.Files.Inode) :
    inoId r u.val = inoId m u.val := by
  induction path with
  | complete | short => rfl
  | step more pick _ ih =>
    have idx := blockBound room more
    exact (ih (fsGetBlock fs hi idx pick)).trans (getBlockId fs hi idx pick u.isLt)

theorem Padded.liveByte (pad : Padded x i t) (wr : Writer x s i)
    (fr : Frame Metadata m x.ram) (md : Frame Metadata m t)
    (own : Owned m) (fs : RamfsInv poolWords m) (live : p < (inoSize m u.val).toNat) :
    sample m t u.val p = sample m x.ram u.val p := by
  unfold Padded at pad
  split at pad
  · rename_i gap
    refine sampleFillPrefix own fs wr fr gap ?_ u.isLt live
    intro q h
    rcases h with header | rest
    · exact (md q header).trans (fr q header).symm
    exact pad.frame q rest
  have lim := fs.size u.val u.isLt
  exact sampleFrame fs u.isLt (by omega) pad

theorem ByteTrack.loopStart (safe : Away w K) (st : Stack s)
    (old : ColdGuardWrite.State w x.ram) (fr : Frame Metadata m x.ram)
    (fetch : memLoad x.ram (s+136) 64 = 0x20283e) (h : GapExit w x s i y)
    (pad : Padded x i y.ram) (src : Point u p tag b y.ram) :
    ByteTrack w C K (Point u p tag b) 13 y
      (fun z => Loop x s i 0 z ∧ Current w x s i m z.ram ∧ Padded x i z.ram) := by
  refine (ByteTrack.fromPoint safe src (Local.Kernel.Proofs.Direct.SlotModel.ColdGuardWrite.prepare
    h st (h.state st old).layout)).weaken ?_
  rintro z ⟨pc,regs,mem⟩
  have after := setup_frame y.ram x i st
  have pf : Frame (offPool w s 136) x.ram z.ram := by
    rw [mem]
    exact (h.outside st).trans (after.mono fun _ hp => hp.1)
  have keep : ∀ p, (peek x.ram p).isSome → (peek z.ram p).isSome := by
    rw [mem]
    exact fun p hp => setup_keep _ _ _ _ _ (h.backed p hp)
  have records := offPool.records st pf
  refine ⟨⟨regs,pc,?_⟩,⟨old.frame records keep,Changed.pool pf keep,
    fr.trans (records.mono fun _ hp => TableBytes.records (.inl hp))⟩,?_⟩
  · rw [mem]
    exact setup_locals h st fetch
  · rw [mem]
    exact pad.after (stackPool st after)

theorem ByteTrack.within (hw : valid w) (safe : Away w K)
    (h : Start w s i m off len x) (limited : Limited x s y)
    (room : off.toNat + len.toNat ≤ 0x800000)
    (path : Rounds i off len m 0 r k n) (fit : k ≤ len.toNat)
    (own : Owned m) (fs : RamfsInv poolWords m) (live : p < (inoSize m u.val).toNat)
    (miss : ¬ (u.val = i ∧ off.toNat ≤ p ∧ p < off.toNat+k)) :
    ByteTrack w C K (Point u p (inoId m u.val) (sample m x.ram u.val p))
      (gapCost m off i + (13+(n+endCost r i off k))) y
      (fun z => Recorded w x s i m (endValue k) z ∧
        Point u p (inoId m u.val) (sample m x.ram u.val p) z.ram) := by
  rw [← h.pos,← h.length] at room path
  rw [← h.length] at fit
  rw [← h.pos] at miss ⊢
  have wr : Writer x s i := ⟨h.stack,h.hi,h.ordinary,room,h.buf,h.limit⟩
  have lim := fs.size u.val u.isLt
  have hp : p/4096 < 2048 := by omega
  refine (Point.gap (u := u) hw safe wr h.state h.model h.arg limited own fs live).bind ?_
  rintro q ⟨gap,pad⟩
  have md : Frame Metadata m q.ram := h.model.trans
    ((offPool.records wr.stack (gap.outside wr.stack)).mono fun _ hq => TableBytes.records (.inl hq))
  have gapSrc := Point.ofSample (u := u) fs (md.mono Inodes.metadata) live
  rw [pad.liveByte (u := u) wr h.model md own fs live] at gapSrc
  refine (ByteTrack.loopStart safe h.stack h.state h.model h.fetch gap pad gapSrc).bind ?_
  rintro z ⟨loop,cur,initial⟩
  have same := initial.liveByte (u := u) wr h.model cur.model own fs live
  have run := path.byteTrack (C := C) (u := u) hw safe wr loop cur own fs live miss
  rw [same] at run
  refine run.bind ?_
  rintro t ⟨stop,seq⟩
  obtain ⟨_,size,finalFs,value⟩ := sampleSequence wr u.isLt hp seq fs own
  rw [Nat.add_zero,ite_eq_right miss,same] at value
  have present : p < (inoSize r u.val).toNat := by rw [size]; exact live
  have terminal := Point.ofSample (u := u) finalFs (stop.model.mono Inodes.metadata) present
  rw [path.generation h.hi room fs u,value] at terminal
  refine (ByteTrack.finish safe wr fit stop terminal).weaken ?_
  rintro v ⟨out,eq,last⟩
  refine ⟨⟨out,?_⟩,last⟩
  rw [eq]
  exact .ran wr fit path initial seq stop.model

end Kernel.Proofs.Direct.SlotModel.RamfsWrite
