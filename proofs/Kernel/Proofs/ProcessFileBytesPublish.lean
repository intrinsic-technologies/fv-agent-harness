import Kernel.Proofs.ProcessFileBytesBitmap

namespace Kernel.Proofs.Direct.SlotModel.RamfsWrite
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Guarantees
open _root_.Kernel.Proofs.Direct.FsRun _root_.Kernel.Proofs.KernelObjects.Ramfs
open _root_.Kernel.Proofs.Direct.SlotModel.ColdGuardWrite
open _root_.Kernel.Proofs.Direct.ProcessFileBytes (Point Inodes)
open _root_.Kernel.Proofs.Direct.ProcessFiles.WriteLeaf
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {w : InitialWorld} {C : Prop} {K : Addr → Prop} {m r a t : Ram}
    {s off tag : Addr} {u : ProcessView.Files.Inode} {p i j k n d : Nat}
    {v : UInt8} {x z : View}

theorem getBlockId (fs : RamfsInv poolWords m) (hi : i < 256) (idx : blockIndex off k < 2048)
    (pick : GetBlock i off k m r n) (hu : j < 256) : inoId r j = inoId m j := by
  cases pick with
  | present => rfl
  | @fresh l b _ f =>
    have bound : probeIdx m l < poolWords :=
      wordIdx_lt (fs.hint.resolve_right (by decide)) f.wordLt
    have := inodeAddr_bounds hu
    have := inodeAddr_bounds hi
    have := blkAddr_bounds hi idx
    have same : inoId (mark m (probeIdx m l) b) j = inoId m j := by
      apply (markData (m := m) (b := b) bound).load
      exact ⟨by omega,by omega,fun _ _ _ => .inl (by unfold Inodes; omega)⟩
    refine Eq.trans ?_ same
    unfold inoId allocation publish
    apply read_past
    unfold Separate
    by_cases eq : i = j
    · subst j
      omega
    have := inodeAddr_apart hi hu eq
    omega

theorem pointOfPick (own : Owned m) (fs : RamfsInv poolWords m)
    (hi : i < 256) (idx : blockIndex off k < 2048) (pick : Picked i off k m a r t)
    (md : Frame Metadata r t) (live : p < (inoSize m u.val).toNat) :
    Point u p (inoId m u.val) (sample m a u.val p) t := by
  obtain ⟨_,get⟩ := pick.pick
  have lim := fs.size u.val u.isLt
  have next := fsGetBlock fs hi idx get
  have len := getBlockSize fs hi idx get u.isLt
  have same := getBlockId fs hi idx get u.isLt
  have byte := samplePick own fs hi idx pick u.isLt (show p/4096 < 2048 by omega)
  rw [← same,← byte]
  exact Point.ofSample next (md.mono Inodes.metadata) (by rw [len]; exact live)

theorem ByteTrack.publishBlock (safe : Away w K) (h : ReadyBlock x s k d 0x203740 z)
    (saved : SavedCursor x s i k z.ram) (st : Stack s) (hd : d < 64*poolWords)
    (hi : i < 256) (idx : blockIndex x.regs[6] k < 2048)
    (before : Point u p tag v z.ram)
    (after : Point u p tag v (publish z.ram i (blockIndex x.regs[6] k) d)) :
    ByteTrack w C K (Point u p tag v) 11 z (fun a => Piece x s i k a ∧ a.pc = 0x203580 ∧
      a.ram = publish z.ram i (blockIndex x.regs[6] k) d) := by
  refine (ByteTrack.fromPoint safe before (publishArgs h saved st hd)).bind (k := 7) ?_
  rintro t ⟨ready,ptr,val,ram⟩
  have src : Point u p tag v t.ram := by rw [ram]; exact before
  refine (ByteTrack.one (slotStore safe ready ptr val hi idx) src).bind (k := 6) ?_
  rintro q ⟨next,mem⟩
  rw [ram] at mem
  rw [← mem] at after ⊢
  exact ByteTrack.fromPoint safe after
    (reloadCopy next (by rw [mem]; exact saved.afterBlock st hi idx _) st hd)

end Kernel.Proofs.Direct.SlotModel.RamfsWrite
