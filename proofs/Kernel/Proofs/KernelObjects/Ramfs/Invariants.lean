import Kernel.Proofs.KernelTables.RuntimeRamfsMemory

set_option autoImplicit false
set_option maxRecDepth 4096

namespace Kernel.Proofs.KernelObjects.Ramfs

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open X86Proofs.Refine Prelude Kernel.Proofs.SymbolRegions

def inodeAddr (i : Nat) : Word := BitVec.ofNat 64 (0x222ae0 + 8296 * i)

theorem inodeAddr_toNat {i : Nat} (hi : i < 256) : (inodeAddr i).toNat = 0x222ae0 + 8296 * i := by
  unfold inodeAddr
  rw [BitVec.toNat_ofNat]
  omega

theorem inodeAddr_bounds {i : Nat} (hi : i < 256) :
    0x222ae0 ≤ (inodeAddr i).toNat ∧ (inodeAddr i).toNat + 8296 ≤ 0x4292e0 := by
  rw [inodeAddr_toNat hi]
  omega

theorem inodeAddr_apart {i i' : Nat} (hi : i < 256) (hi' : i' < 256) (h : i ≠ i') :
    (inodeAddr i).toNat + 8296 ≤ (inodeAddr i').toNat ∨
      (inodeAddr i').toNat + 8296 ≤ (inodeAddr i).toNat := by
  rw [inodeAddr_toNat hi, inodeAddr_toNat hi']
  omega

def inoId (m : Ram) (i : Nat) : Word := memLoad m (inodeAddr i) 64
def inoSize (m : Ram) (i : Nat) : Word := memLoad m (inodeAddr i + 8) 64
def inoMode (m : Ram) (i : Nat) : BitVec 32 := memLoad m (inodeAddr i + 16) 32
def inoUid (m : Ram) (i : Nat) : BitVec 32 := memLoad m (inodeAddr i + 20) 32
def inoParent (m : Ram) (i : Nat) : BitVec 32 := memLoad m (inodeAddr i + 24) 32
def inoNlink (m : Ram) (i : Nat) : BitVec 32 := memLoad m (inodeAddr i + 28) 32
def inoRefs (m : Ram) (i : Nat) : BitVec 32 := memLoad m (inodeAddr i + 32) 32
def blkAddr (i j : Nat) : Word := BitVec.ofNat 64 (0x222ae0 + 8296 * i + 104 + 4 * j)
def inoBlk (m : Ram) (i j : Nat) : BitVec 32 := memLoad m (blkAddr i j) 32

theorem blkAddr_toNat {i j : Nat} (hi : i < 256) (hj : j < 2048) :
    (blkAddr i j).toNat = 0x222ae0 + 8296 * i + 104 + 4 * j := by
  unfold blkAddr
  rw [BitVec.toNat_ofNat]
  omega

theorem blkAddr_bounds {i j : Nat} (hi : i < 256) (hj : j < 2048) :
    (inodeAddr i).toNat + 104 ≤ (blkAddr i j).toNat ∧
      (blkAddr i j).toNat + 4 ≤ (inodeAddr i).toNat + 8296 := by
  rw [inodeAddr_toNat hi, blkAddr_toNat hi hj]
  omega

theorem blkAddr_apart {i j j' : Nat} (hi : i < 256) (hj : j < 2048) (hj' : j' < 2048) (h : j ≠ j') :
    (blkAddr i j).toNat + 4 ≤ (blkAddr i j').toNat ∨
      (blkAddr i j').toNat + 4 ≤ (blkAddr i j).toNat := by
  rw [blkAddr_toNat hi hj, blkAddr_toNat hi hj']
  omega

def permBits (mode iuid uid : BitVec 32) : BitVec 32 :=
  if uid = iuid then (mode >>> 6) &&& 7 else mode &&& 7

def PermOk (mode iuid uid want : BitVec 32) : Prop := permBits mode iuid uid &&& want = want

theorem permOk_iff (mode iuid uid want : BitVec 32) :
    ((cmpSpec ((if (!(cmpSpec iuid uid).ZF) = true then mode else mode >>> 6) &&& want &&& 7)
      want).ZF = true) ↔ PermOk mode iuid uid want := by
  simp only [cmpSpec_ZF, PermOk, permBits, beq_iff_eq, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]
  by_cases h : iuid = uid
  · subst h
    simp only [not_true_eq_false, ite_false, ite_true]
    constructor <;> intro h <;> bv_kernel
  · have h' : ¬ uid = iuid := fun e => h e.symm
    simp only [h, h', not_false_eq_true, ite_true, ite_false]
    constructor <;> intro h <;> bv_kernel

theorem permOk_private {mode iuid uid want : BitVec 32} (hu : uid ≠ iuid) (hm : mode &&& 7 = 0)
    (hw : want ≠ 0) : ¬ PermOk mode iuid uid want := by
  intro h
  simp only [PermOk, permBits, hu, ite_false, hm] at h
  exact hw (by rw [← h]; bv_kernel)

def bitmapAddr (w : Nat) : Word := BitVec.ofNat 64 (0x429300 + 8 * w)
def bitmapWord (m : Ram) (w : Nat) : Word := memLoad m (bitmapAddr w) 64
def BlkUsed (m : Ram) (b : Nat) : Prop := (bitmapWord m (b / 64)).getLsbD (b % 64) = true
def blkHint (m : Ram) : Word := memLoad m 0x4292e8 64

def poolBase (m : Ram) : Word := memLoad m 2150400 64

theorem bitmapAddr_toNat {w : Nat} (hw : w < 0x40000) :
    (bitmapAddr w).toNat = 0x429300 + 8 * w := by
  unfold bitmapAddr
  rw [BitVec.toNat_ofNat]
  omega

theorem bitmapAddr_bounds {w : Nat} (hw : w < 0x40000) :
    0x429300 ≤ (bitmapAddr w).toNat ∧ (bitmapAddr w).toNat + 8 ≤ 0x629300 := by
  rw [bitmapAddr_toNat hw]
  omega

theorem bitmapAddr_apart {w w' : Nat} (hw : w < 0x40000) (hw' : w' < 0x40000) (h : w ≠ w') :
    (bitmapAddr w).toNat + 8 ≤ (bitmapAddr w').toNat ∨
      (bitmapAddr w').toNat + 8 ≤ (bitmapAddr w).toNat := by
  rw [bitmapAddr_toNat hw, bitmapAddr_toNat hw']
  omega

def ofileAddr (k : Nat) : Word := BitVec.ofNat 64 (0x211d60 + 24 * k)
def ofKind (m : Ram) (k : Nat) : BitVec 32 := memLoad m (ofileAddr k + 4) 32
def ofObj (m : Ram) (k : Nat) : BitVec 32 := memLoad m (ofileAddr k + 8) 32

theorem ofileAddr_bounds {k : Nat} (hk : k < 128) :
    0x211d60 ≤ (ofileAddr k).toNat ∧ (ofileAddr k).toNat + 24 ≤ 0x212960 := by
  unfold ofileAddr
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

theorem agreeOn_load {reads : List MemoryRegion} {m m' : Ram} (h : AgreeOn reads m m')
    {r : MemoryRegion} (hr : r ∈ reads) {a : Word} {n : Nat} (hlo : r.start ≤ a.toNat)
    (hhi : a.toNat + n / 8 ≤ r.start + r.size) : memLoad m a n = memLoad m' a n := by
  apply memLoad_congr
  intro i hi
  have hx : a + BitVec.ofNat 64 i = BitVec.ofNat 64 (r.start + (a.toNat - r.start + i)) := by
    rw [show r.start + (a.toNat - r.start + i) = a.toNat + i by omega, BitVec.ofNat_add,
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
  simp only [memByte, PhysicalMemory.read]
  rw [hx, h r hr _ (by omega)]

structure RamfsInv (words : Nat) (m : Ram) : Prop where
  parent : ∀ i, i < 256 → (inoParent m i).toNat < 256
  size : ∀ i, i < 256 → (inoSize m i).toNat ≤ 0x800000
  blk : ∀ i j, i < 256 → j < 2048 → (inoBlk m i j).toNat ≤ 64 * words
  hint : (blkHint m).toNat < words ∨ words = 0

structure SecretInv (nk : Nat) (ksz : Word) (m : Ram) : Prop where
  key_blocks : nk ≤ 2048
  root_uid : inoUid m 0 = 0
  root_mode : inoMode m 0 = 0x41ED
  dir_id : inoId m 1 = 2
  dir_uid : inoUid m 1 = 0
  dir_mode : inoMode m 1 = 0x41ED
  dir_parent : inoParent m 1 = 0
  dir_nlink : inoNlink m 1 = 1
  dir_name : memLoad m (inodeAddr 1 + 40) 56 = 0x00746572636573
  key_id : inoId m 2 = 3
  key_uid : inoUid m 2 = 0
  key_mode : inoMode m 2 = 0x8100
  key_parent : inoParent m 2 = 1
  key_nlink : inoNlink m 2 = 1
  key_size : inoSize m 2 = ksz
  key_name : memLoad m (inodeAddr 2 + 40) 80 = 0x006e656b6f745f697061
  key_blk : ∀ j, j < 2048 → inoBlk m 2 j = if j < nk then BitVec.ofNat 32 (j + 1) else 0
  key_used : ∀ b, b < nk → BlkUsed m b
  excl : ∀ i j, i < 256 → i ≠ 2 → j < 2048 → inoBlk m i j = 0 ∨ nk < (inoBlk m i j).toNat
  no_fd : ∀ k, k < 128 → ¬ (ofKind m k = 1 ∧ ofObj m k = 2)

theorem SecretInv.key_private {nk : Nat} {ksz : Word} {m : Ram} (S : SecretInv nk ksz m)
    {uid want : BitVec 32} (hu : uid ≠ 0) (hw : want ≠ 0) :
    ¬ PermOk (inoMode m 2) (inoUid m 2) uid want := by
  rw [S.key_mode, S.key_uid]
  exact permOk_private hu (by decide) hw

structure MetaAgree (m m' : Ram) : Prop where
  ino : ∀ i, i < 256 → ∀ (c n : Nat), c + n / 8 ≤ 8296 →
    memLoad m (inodeAddr i + BitVec.ofNat 64 c) n = memLoad m' (inodeAddr i + BitVec.ofNat 64 c) n
  blk : ∀ i j, i < 256 → j < 2048 → inoBlk m i j = inoBlk m' i j

theorem MetaAgree.of_agreeOn {reads : List MemoryRegion} {m m' : Ram} (h : AgreeOn reads m m')
    (hr : inodesRegion ∈ reads) : MetaAgree m m' where
  ino i hi c n hc := by
    have hb := inodeAddr_bounds hi
    refine agreeOn_load h hr ?_ ?_
    · simp only [inodesRegion]; bv_omega
    · simp only [inodesRegion]; bv_omega
  blk i j hi hj := by
    have hb := inodeAddr_bounds hi
    have hb' := blkAddr_bounds hi hj
    refine agreeOn_load h hr ?_ ?_
    · simp only [inodesRegion]; omega
    · simp only [inodesRegion]; omega

theorem MetaAgree.id {m m' : Ram} (h : MetaAgree m m') {i : Nat} (hi : i < 256) :
    inoId m i = inoId m' i := by
  have := h.ino i hi 0 64 (by decide)
  rwa [show inodeAddr i + BitVec.ofNat 64 0 = inodeAddr i by bv_kernel] at this
theorem MetaAgree.size {m m' : Ram} (h : MetaAgree m m') {i : Nat} (hi : i < 256) :
    inoSize m i = inoSize m' i := h.ino i hi 8 64 (by decide)
theorem MetaAgree.mode {m m' : Ram} (h : MetaAgree m m') {i : Nat} (hi : i < 256) :
    inoMode m i = inoMode m' i := h.ino i hi 16 32 (by decide)
theorem MetaAgree.uid {m m' : Ram} (h : MetaAgree m m') {i : Nat} (hi : i < 256) :
    inoUid m i = inoUid m' i := h.ino i hi 20 32 (by decide)
theorem MetaAgree.parent {m m' : Ram} (h : MetaAgree m m') {i : Nat} (hi : i < 256) :
    inoParent m i = inoParent m' i := h.ino i hi 24 32 (by decide)
theorem MetaAgree.nlink {m m' : Ram} (h : MetaAgree m m') {i : Nat} (hi : i < 256) :
    inoNlink m i = inoNlink m' i := h.ino i hi 28 32 (by decide)

theorem RamfsInv.of_agree {words : Nat} {m m' : Ram} (I : RamfsInv words m) (h : MetaAgree m m')
    (hh : blkHint m = blkHint m') : RamfsInv words m' where
  parent i hi := by rw [← h.parent hi]; exact I.parent i hi
  size i hi := by rw [← h.size hi]; exact I.size i hi
  blk i j hi hj := by rw [← h.blk i j hi hj]; exact I.blk i j hi hj
  hint := by rw [← hh]; exact I.hint

theorem SecretInv.of_agree {nk : Nat} {ksz : Word} {m m' : Ram} (S : SecretInv nk ksz m)
    (h : MetaAgree m m') (hb : ∀ b, b < nk → bitmapWord m (b / 64) = bitmapWord m' (b / 64))
    (hk : ∀ k, k < 128 → ofKind m k = ofKind m' k ∧ ofObj m k = ofObj m' k) :
    SecretInv nk ksz m' where
  key_blocks := S.key_blocks
  root_uid := by rw [← h.uid (by decide)]; exact S.root_uid
  root_mode := by rw [← h.mode (by decide)]; exact S.root_mode
  dir_id := by rw [← h.id (by decide)]; exact S.dir_id
  dir_uid := by rw [← h.uid (by decide)]; exact S.dir_uid
  dir_mode := by rw [← h.mode (by decide)]; exact S.dir_mode
  dir_parent := by rw [← h.parent (by decide)]; exact S.dir_parent
  dir_nlink := by rw [← h.nlink (by decide)]; exact S.dir_nlink
  dir_name := (h.ino 1 (by decide) 40 56 (by decide)).symm.trans S.dir_name
  key_id := by rw [← h.id (by decide)]; exact S.key_id
  key_uid := by rw [← h.uid (by decide)]; exact S.key_uid
  key_mode := by rw [← h.mode (by decide)]; exact S.key_mode
  key_parent := by rw [← h.parent (by decide)]; exact S.key_parent
  key_nlink := by rw [← h.nlink (by decide)]; exact S.key_nlink
  key_size := by rw [← h.size (by decide)]; exact S.key_size
  key_name := (h.ino 2 (by decide) 40 80 (by decide)).symm.trans S.key_name
  key_blk j hj := by rw [← h.blk 2 j (by decide) hj]; exact S.key_blk j hj
  key_used b hb' := by
    have := S.key_used b hb'
    unfold BlkUsed at this ⊢
    rwa [← hb b hb']
  excl i j hi hne hj := by rw [← h.blk i j hi hj]; exact S.excl i j hi hne hj
  no_fd k hk' := by rw [← (hk k hk').1, ← (hk k hk').2]; exact S.no_fd k hk'

theorem RamfsInv.of_agreeOn {words : Nat} {m m' : Ram} (h : AgreeOn ramfsInvSupport m m')
    (I : RamfsInv words m) : RamfsInv words m' :=
  I.of_agree (.of_agreeOn h (by simp [ramfsInvSupport]))
    (agreeOn_load h (r := blkHintRegion) (by simp [ramfsInvSupport]) (by decide) (by decide))

theorem SecretInv.of_agreeOn {nk : Nat} {ksz : Word} {m m' : Ram}
    (h : AgreeOn secretMetaRegions m m') (S : SecretInv nk ksz m) : SecretInv nk ksz m' := by
  refine S.of_agree (.of_agreeOn h (by simp [secretMetaRegions])) (fun b hb => ?_) (fun k hk => ?_)
  · have hw : b / 64 < 0x40000 := by have := S.key_blocks; omega
    have hb' := bitmapAddr_bounds hw
    refine agreeOn_load h (r := blkBitmapRegion) (by simp [secretMetaRegions]) ?_ ?_
    · simp only [blkBitmapRegion]; omega
    · simp only [blkBitmapRegion]; omega
  · have hb' := ofileAddr_bounds hk
    constructor
    · refine agreeOn_load h (r := ofilesRegion) (by simp [secretMetaRegions]) ?_ ?_
      · simp only [ofilesRegion]; bv_omega
      · simp only [ofilesRegion]; bv_omega
    · refine agreeOn_load h (r := ofilesRegion) (by simp [secretMetaRegions]) ?_ ?_
      · simp only [ofilesRegion]; bv_omega
      · simp only [ofilesRegion]; bv_omega

theorem RamfsInv.frame {words : Nat} {m m' : Ram} {W : List MemoryRegion} (I : RamfsInv words m)
    (f : RamWriteFrame m m' W) (hW : ∀ r ∈ ramfsInvSupport, RegionFree W r) : RamfsInv words m' :=
  I.of_agreeOn (AgreeOn.of_frame f (readsOutside_of_forall hW))

theorem SecretInv.frame {nk : Nat} {ksz : Word} {m m' : Ram} {W : List MemoryRegion}
    (S : SecretInv nk ksz m) (f : RamWriteFrame m m' W)
    (hW : ∀ r ∈ secretMetaRegions, RegionFree W r) : SecretInv nk ksz m' :=
  S.of_agreeOn (AgreeOn.of_frame f (readsOutside_of_forall hW))

theorem free_of_high {W : List MemoryRegion} (hW : ∀ w ∈ W, 0x629300 ≤ w.start)
    {r : MemoryRegion} (hr : r ∈ ramfsInvSupport ∨ r ∈ secretMetaRegions) : RegionFree W r := by
  have h4 : r = inodesRegion ∨ r = blkBitmapRegion ∨ r = blkHintRegion ∨ r = ofilesRegion := by
    simp only [ramfsInvSupport, secretMetaRegions, List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with (h | h | h) | (h | h | h) <;> simp [h]
  refine .inr ⟨?_, fun w hw => .inl ?_⟩
  · rcases h4 with rfl | rfl | rfl | rfl <;> decide
  · have := hW w hw
    rcases h4 with rfl | rfl | rfl | rfl <;>
      simp only [inodesRegion, blkBitmapRegion, blkHintRegion, ofilesRegion] <;> omega

theorem RamfsInv.frame_high {words : Nat} {m m' : Ram} {W : List MemoryRegion}
    (I : RamfsInv words m) (f : RamWriteFrame m m' W) (hW : ∀ w ∈ W, 0x629300 ≤ w.start) :
    RamfsInv words m' :=
  I.frame f (fun _ hr => free_of_high hW (.inl hr))

theorem SecretInv.frame_high {nk : Nat} {ksz : Word} {m m' : Ram} {W : List MemoryRegion}
    (S : SecretInv nk ksz m) (f : RamWriteFrame m m' W) (hW : ∀ w ∈ W, 0x629300 ≤ w.start) :
    SecretInv nk ksz m' :=
  S.frame f (fun _ hr => free_of_high hW (.inr hr))

theorem ramfs_free_of_off {W : List MemoryRegion}
    (hW : ∀ w ∈ W, w.start + w.size ≤ 0x222ae0 ∨ 0x629300 ≤ w.start)
    {r : MemoryRegion} (hr : r ∈ ramfsInvSupport) : RegionFree W r := by
  have h3 : r = inodesRegion ∨ r = blkBitmapRegion ∨ r = blkHintRegion := by
    simp only [ramfsInvSupport, List.mem_cons, List.mem_nil_iff, or_false] at hr
    exact hr
  refine .inr ⟨?_, fun w hw => ?_⟩
  · rcases h3 with rfl | rfl | rfl <;> decide
  · rcases hW w hw with h | h
    · refine .inr ?_
      rcases h3 with rfl | rfl | rfl <;>
        simp only [inodesRegion, blkBitmapRegion, blkHintRegion] <;> omega
    · refine .inl ?_
      rcases h3 with rfl | rfl | rfl <;>
        simp only [inodesRegion, blkBitmapRegion, blkHintRegion] <;> omega

theorem RamfsInv.frame_off {words : Nat} {m m' : Ram} {W : List MemoryRegion}
    (I : RamfsInv words m) (f : RamWriteFrame m m' W)
    (hW : ∀ w ∈ W, w.start + w.size ≤ 0x222ae0 ∨ 0x629300 ≤ w.start) : RamfsInv words m' :=
  I.frame f (fun _ hr => ramfs_free_of_off hW hr)

end Kernel.Proofs.KernelObjects.Ramfs
