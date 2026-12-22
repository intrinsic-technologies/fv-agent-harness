import Kernel.Proofs.FsRunFileFields

namespace Kernel.Proofs.Direct.FsRun.Paths
open X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Proofs.KernelObjects.Ramfs Kernel.Proofs.KernelObjects.FdPipe Kernel.Proofs.SymbolRegions
open Kernel.Spec.Guarantees.Transport
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {m n : Ram} {i j : Nat}

def DirectoryBytes (p : Addr) : Prop :=
  (0x20d000 ≤ p.toNat ∧ p.toNat < 0x228c38) ∨ Window 0x4292f0 4 p

theorem directoryFiles (old : RuntimeTables w m) (fr : Frame DirectoryBytes m n) :
    FdTables n ∧ Balanced n ∧ Ends n ∧ SameChannels m n := by
  have agree : AgreeOn fdInvSupport m n := by
    have bounds : ∀ r ∈ fdInvSupport, 0x20d210 ≤ r.start ∧ r.start + r.size ≤ 0x222ae0 :=
      by decide +kernel
    intro r hr k hk
    have := bounds r hr
    symm
    apply fr
    left
    rw [addr_nat (by omega)]
    omega
  have files : Frame Registry.fileBytes m n := fr.mono fun _ hp => by
    have := Registry.file_bounds hp
    exact .inl ⟨by omega,by omega⟩
  have same := SameChannels.of_files files
  have fd (u : Fin 16) (d : Fin 32) :
      ramReadU16 m (fdAddr lm u d) = ramReadU16 n (fdAddr lm u d) := by
    rw [fd_low,fd_low,same.fd]
  exact ⟨FdTables.stable agree old.files,old.balanced.frame fd same.refs,
    old.ends.of_files files,same⟩

theorem directoryTables (old : RuntimeTables w m) (fr : Frame DirectoryBytes m n)
    (fs : RamfsInv poolWords n) (key : Protected w n) : RuntimeTables w n ∧ SameChannels m n := by
  obtain ⟨files,bal,ends,same⟩ := directoryFiles old fr
  have pool : Inside DirectoryBytes 0x20d000 8 :=
    ⟨by decide,by decide,fun _ l u => .inl ⟨l,by simp only [BitVec.reduceToNat] at u; omega⟩⟩
  refine ⟨⟨⟨fs,key,old.boot.work.frame (fr.mono fun _ => .inr),
    (fr.load (n := 64) pool).trans old.boot.pool⟩,
    old.dir.frame (fr.mono ?_),files,bal,ends⟩,same⟩
  intro p hp
  unfold Window at hp
  exact .inl ⟨by omega,by omega⟩

def OtherRecords (i : Nat) (p : Addr) : Prop :=
  Records p ∧ ¬ Window (inodeAddr i).toNat 8296 p ∧ ¬ Window 0x4292e0 8 p

theorem directoryOther (lo : 4 ≤ i) (hi : i < 256) (p : Addr) (hp : DirectoryBytes p) :
    OtherRecords i p := by
  have := inodeAddr_bounds hi
  have := inodeAddr_toNat hi
  unfold DirectoryBytes Window at hp
  unfold OtherRecords Records Window
  omega

theorem otherInode (hi : i < 256) (hj : j < 256) (ne : j ≠ i) :
    Inside (OtherRecords i) (inodeAddr j) 8296 := by
  have := inodeAddr_bounds hj
  have := inodeAddr_apart hj hi ne
  refine ⟨by omega,by omega,?_⟩
  intro p l u
  unfold OtherRecords Records Window
  omega

theorem otherBlock (hi : i < 256) (hj : j < 256) (ne : j ≠ i)
    (fr : Frame (OtherRecords i) m n) (r : Nat) (hr : r < 2048) :
    inoBlk n j r = inoBlk m j r := by
  have area := otherInode hi hj ne
  have := blkAddr_bounds hj hr
  have := area.1
  have := area.2.1
  exact fr.load (a := blkAddr j r) (n := 32) ⟨by omega,by omega,fun p l u => area.2.2 p (by omega) (by omega)⟩

def Blocks (i : Nat) (m n : Ram) : Prop :=
  ∀ r, r < 2048 → inoBlk n i r = 0 ∨ inoBlk n i r = inoBlk m i r

theorem changedFs (old : RamfsInv poolWords m) (hi : i < 256)
    (fr : Frame (OtherRecords i) m n) (par : (inoParent n i).toNat < 256)
    (size : (inoSize n i).toNat ≤ 0x800000) (blocks : Blocks i m n) :
    RamfsInv poolWords n := by
  constructor
  · intro j hj
    by_cases e : j = i
    · exact e.symm ▸ par
    have eq : inoParent n j = inoParent m j :=
      fr.load (n := 32) ((otherInode hi hj e).sub 24 4 (by decide))
    rw [eq]
    exact old.parent j hj
  · intro j hj
    by_cases e : j = i
    · exact e.symm ▸ size
    have eq : inoSize n j = inoSize m j :=
      fr.load (n := 64) ((otherInode hi hj e).sub 8 8 (by decide))
    rw [eq]
    exact old.size j hj
  · intro j r hj hr
    by_cases e : j = i
    · subst j
      rcases blocks r hr with h|h
      · rw [h]; exact Nat.zero_le _
      · rw [h]; exact old.blk i r hi hr
    rw [otherBlock hi hj e fr r hr]
    exact old.blk j r hj hr
  · have eq : blkHint n = blkHint m := by
      unfold blkHint
      have := inodeAddr_bounds hi
      apply fr.load
      refine ⟨by decide,by decide,?_⟩
      intro p l u
      simp only [BitVec.reduceToNat] at l u
      unfold OtherRecords Records Window
      omega
    rw [eq]
    exact old.hint

theorem changedKey (old : Protected w m) (lo : 4 ≤ i) (hi : i < 256)
    (fr : Frame (OtherRecords i) m n) (blocks : Blocks i m n) (files : FdTables n) :
    Protected w n := by
  have root := otherInode (j := 0) hi (by decide) (by omega)
  have dir := otherInode (j := 1) hi (by decide) (by omega)
  have key := otherInode (j := 2) hi (by decide) (by omega)
  refine ⟨old.key_blocks,
    (fr.load (n := 32) (root.sub 20 4 (by decide))).trans old.root_uid,
    (fr.load (n := 32) (root.sub 16 4 (by decide))).trans old.root_mode,
    (fr.load (n := 64) (dir.sub 0 8 (by decide))).trans old.dir_id,
    (fr.load (n := 32) (dir.sub 20 4 (by decide))).trans old.dir_uid,
    (fr.load (n := 32) (dir.sub 16 4 (by decide))).trans old.dir_mode,
    (fr.load (n := 32) (dir.sub 24 4 (by decide))).trans old.dir_parent,
    (fr.load (n := 32) (dir.sub 28 4 (by decide))).trans old.dir_nlink,
    (fr.load (n := 56) (dir.sub 40 7 (by decide))).trans old.dir_name,
    (fr.load (n := 64) (key.sub 0 8 (by decide))).trans old.key_id,
    (fr.load (n := 32) (key.sub 20 4 (by decide))).trans old.key_uid,
    (fr.load (n := 32) (key.sub 16 4 (by decide))).trans old.key_mode,
    (fr.load (n := 32) (key.sub 24 4 (by decide))).trans old.key_parent,
    (fr.load (n := 32) (key.sub 28 4 (by decide))).trans old.key_nlink,
    (fr.load (n := 64) (key.sub 8 8 (by decide))).trans old.key_size,
    (fr.load (n := 80) (key.sub 40 10 (by decide))).trans old.key_name,
    fun r hr => (otherBlock (j := 2) hi (by decide) (by omega) fr r hr).trans (old.key_blk r hr),
    ?_,?_,Registry.no_key_fd files⟩
  · intro b hb
    have bounds := bitmapAddr_bounds (w := b/64) (by have := old.key_blocks; omega)
    have := inodeAddr_bounds hi
    have eq : bitmapWord n (b/64) = bitmapWord m (b/64) := by
      unfold bitmapWord
      apply fr.load
      refine ⟨by omega,by omega,?_⟩
      intro p l u
      unfold OtherRecords Records Window
      omega
    unfold BlkUsed
    rw [eq]
    exact old.key_used b hb
  · intro j r hj ne hr
    by_cases e : j = i
    · subst j
      rcases blocks r hr with h|h
      · exact .inl h
      · rw [h]; exact old.excl i r hi ne hr
    rw [otherBlock hi hj e fr r hr]
    exact old.excl j r hj ne hr

theorem changedTables (old : RuntimeTables w m) (lo : 4 ≤ i) (hi : i < 256)
    (fr : Frame (OtherRecords i) m n) (par : (inoParent n i).toNat < 256)
    (size : (inoSize n i).toNat ≤ 0x800000) (blocks : Blocks i m n) :
    RuntimeTables w n ∧ SameChannels m n := by
  have keep := fr.mono (directoryOther lo hi)
  exact directoryTables old keep (changedFs old.boot.fs hi fr par size blocks)
    (changedKey old.boot.key lo hi fr blocks (directoryFiles old keep).1)

theorem allocatedTables (old : RuntimeTables w m) (pos : 0 < i) (hi : i < 256)
    (free : inoId m i = 0) (fr : Frame (OtherRecords i) m n)
    (par : (inoParent n i).toNat < 256) (size : inoSize n i = 0)
    (empty : ∀ r, r < 2048 → inoBlk n i r = 0) :
    RuntimeTables w n ∧ SameChannels m n :=
  changedTables old (old.dir.fresh old.boot.key pos free) hi fr par (by rw [size]; decide)
    (fun r hr => .inl (empty r hr))

end Kernel.Proofs.Direct.FsRun.Paths
