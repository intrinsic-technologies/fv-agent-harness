import Kernel.Proofs.ProcessFileBytesPoint

namespace Kernel.Proofs.Direct.SlotModel.RamfsWrite
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Guarantees
open _root_.Kernel.Proofs.Direct.FsRun _root_.Kernel.Proofs.KernelObjects.Ramfs
open _root_.Kernel.Proofs.Direct.SlotModel.ColdGuardWrite
open _root_.Kernel.Proofs.Direct.SlotModel.StackCopy
open _root_.Kernel.Proofs.Direct.ProcessFileBytes (Point FileData Inodes)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable {w : InitialWorld} {C : Prop} {K : Addr → Prop} {m r : Ram}
    {s tag : Addr} {u : ProcessView.Files.Inode} {p j b k n : Nat}
    {v : UInt8} {x y z : View} {Q : View → Prop}

theorem ByteTrack.fromPoint (safe : Away w K) (src : Point u p tag v x.ram)
    (code : SCert n x Q) : ByteTrack w C K (Point u p tag v) n x Q :=
  ByteTrack.stack code safe.stack fun _ fr => src.frame (fr.mono FileData.stack)

theorem scratchData (y : View) (st : Stack s) : Frame FileData y.ram (scratch y s) := by
  apply (scratch_frame y st).mono
  intro q h win
  apply FileData.stack q h
  have := st.lo
  have := st.hi
  unfold Window at win
  unfold KStack
  omega

theorem bitmapData (hj : j < poolWords) (a : Addr) :
    Frame FileData m (memStore m (bitmapAddr j) a) := by
  have := bitmapAddr_bounds (Nat.lt_trans hj pool_size.2.2)
  refine Frame.afterWrite _ _ _ (.refl _) (by omega) ?_
  rintro q (inode | pool) lo hi
  · unfold Inodes at inode
    omega
  have : 0x100000000 ≤ q.toNat := pool.1
  omega

theorem markData (hj : j < poolWords) : Frame FileData m (mark m j b) := by
  unfold mark
  refine Frame.afterWrite _ _ _ (bitmapData hj _) (by decide) ?_
  intro q h lo hi
  change 0x4292e8 ≤ q.toNat at lo
  change q.toNat < 0x4292e8+64/8 at hi
  rcases h with inode | pool
  · unfold Inodes at inode
    omega
  have : 0x100000000 ≤ q.toNat := pool.1
  omega

theorem ByteTrack.markPair (safe : Away w K) (ip : x.pc = 0x2036c3) (idx : x.regs[6] = bump j)
    (val : x.regs[9] = (1#64 <<< b) ||| bitmapWord x.ram j) (hj : j < poolWords)
    (src : Point u p tag v x.ram) :
    ByteTrack w C K (Point u p tag v) 2 x
      (fun t => t.pc = 0x2036d2 ∧ t.regs = x.regs ∧ t.ram = mark x.ram j b) := by
  have bounds := bitmapAddr_bounds (Nat.lt_trans hj pool_size.2.2)
  rw [ByteTrack]
  refine ⟨src,metaStore64 safe (n := 0) (a := bitmapAddr j) (next := 0x2036cb) ip2036c3
    (tame_auto ip2036c3 rfl mxField_rfl) ip (by decide +kernel) ?_ val (by omega) bounds.2 ?_⟩
  · change x.regs[6] <<< 3 + 0x429300#64 = _
    rw [idx,word_ea]
  refine HighCert.ATrackTP.done ?_
  rw [ByteTrack]
  refine ⟨src.frame (bitmapData hj _),metaStore64 safe (n := 0)
    (a := 0x4292e8) (next := 0x2036d2) ip2036cb
    (tame_auto ip2036cb rfl mxField_rfl) rfl (by decide +kernel) ?_ idx
    (by decide) (by decide) ?_⟩
  · change (0x2036cb : Addr) + 7 + (0x225c16#32).signExtend 64 = 0x4292e8
    decide +kernel
  exact .done (ByteTrack.done ⟨rfl,rfl,rfl⟩)

theorem ByteTrack.markBitmap (safe : Away w K) (h : BitCursor y s k b 0x2036c0 z)
    (mask : z.regs[9] = 1#64 <<< b) (hj : scanIdx y s k < poolWords)
    (src : Point u p tag v (scratch y s)) :
    ByteTrack w C K (Point u p tag v) 3 z
      (fun t => t.pc = 0x2036d2 ∧ KeepsRegs [9] z.regs t.regs ∧
        t.ram = mark (scratch y s) (scanIdx y s k) b) := by
  rw [ByteTrack]
  refine ⟨by rw [h.ram]; exact src,?_⟩
  apply HighCert.ATrackTP.atPc h.ip
  tame_stepP ip2036c0 with [h.word,mask,h.ram]
  refine HighCert.ATrackTP.done ?_
  refine ByteTrack.weaken (ByteTrack.markPair (b := b) safe (by rfl) ?_ ?_ hj src) ?_
  · simpa using h.si
  · simp only [Vector.getElem_set,↓reduceIte]
    rfl
  · rintro a ⟨ip,regs,mem⟩
    refine ⟨ip,?_,mem⟩
    rw [regs]
    intro l hl free
    simp at free
    simp [Ne.symm free]

theorem ByteTrack.prepareZero (safe : Away w K) (h : BitCursor y s k b 0x2036c0 z)
    (mask : z.regs[9] = 1#64 <<< b) (hj : scanIdx y s k < poolWords)
    (src : Point u p tag v (scratch y s)) :
    ByteTrack w C K (Point u p tag v) 10 z (ZeroArgs y s (scanIdx y s k) b) := by
  refine (ByteTrack.markBitmap safe h mask hj src).bind (k := 7) ?_
  rintro t ⟨pc,keep,ram⟩
  refine ByteTrack.fromPoint safe ?_ (zeroSetup h pc keep ram)
  rw [ram]
  exact src.frame (markData hj)

end Kernel.Proofs.Direct.SlotModel.RamfsWrite
