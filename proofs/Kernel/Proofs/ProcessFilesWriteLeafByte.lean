import Kernel.Proofs.ProcessFilesWriteLeafSequence
import Kernel.Proofs.ProcessFilesReadByte
import Kernel.Proofs.ProcessFileBlocksAllocate

namespace Kernel.Proofs.Direct.ProcessFiles.WriteLeaf
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.Ramfs FsRun SlotModel.RamfsWrite SlotModel.ColdGuardWrite
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000

variable {m r a t : Ram} {p q i j u k n b : Nat} {off d : Addr} {word : BitVec 32}

def address (word : BitVec 32) (p : Nat) : Addr := blockPa word + bump (p%4096)

def sample (m a : Ram) (u p : Nat) : UInt8 :=
  let word := inoBlk m u (p/4096)
  if word = 0 then 0 else (peek a (address word p)).getD 0

theorem sampleAt (m : Ram) (u : Guarantees.ProcessView.Files.Inode) (hp : p/4096 < 2048) :
    sample m m u.val p = Guarantees.ProcessView.Files.byte m u p :=
  fileByteAt m u hp

theorem samplePool (fs : RamfsInv poolWords m) (hu : u < 256) (hp : p/4096 < 2048)
    (nz : inoBlk m u (p/4096) ≠ 0) :
    c6iMetalLayout.ramfsPool.contains (address (inoBlk m u (p/4096)) p) := by
  rw [address,fileAddress _ nz]
  exact poolAddress (pos := p) (fs.blk _ _ hu hp)

theorem sampleFrame (fs : RamfsInv poolWords m) (hu : u < 256) (hp : p/4096 < 2048)
    (fr : PoolFrame a t) : sample m t u p = sample m a u p := by
  simp only [sample]
  split
  · rfl
  rename_i nz
  rw [fr _ (samplePool fs hu hp nz)]

theorem addressNat (nz : word ≠ 0) (p : Nat) :
    (address word p).toNat = 0x100000000 + 4096 * (word.toNat - 1) + p%4096 := by
  have pos := Nat.pos_of_ne_zero (fun h : word.toNat = 0 => nz (BitVec.eq_of_toNat_eq h))
  have base := blockPa_nat word pos
  have := word.isLt
  rw [address,bump,addr_sum _ _ (by omega),base]

private theorem hitRange (owner : Owned m) (hi : i < 256) (hq : q/4096 < 2048)
    (hu : u < 256) (hp : p/4096 < 2048) (small : q%4096+n ≤ 4096)
    (nz : inoBlk m i (q/4096) ≠ 0) (live : inoBlk m u (p/4096) ≠ 0)
    (hit : Window (address (inoBlk m i (q/4096)) q).toNat n
      (address (inoBlk m u (p/4096)) p)) : u = i ∧ q ≤ p ∧ p < q+n := by
  unfold Window at hit
  rw [addressNat nz,addressNat live] at hit
  have src : (inoBlk m u (p/4096)).toNat ≠ 0 := fun h => live (BitVec.eq_of_toNat_eq h)
  have dst : (inoBlk m i (q/4096)).toNat ≠ 0 := fun h => nz (BitVec.eq_of_toNat_eq h)
  have eq : (inoBlk m u (p/4096)).toNat = (inoBlk m i (q/4096)).toNat := by omega
  obtain ⟨same,index⟩ := owner.unique _ _ _ _ hu hp hi hq live (BitVec.eq_of_toNat_eq eq)
  exact ⟨same,by omega,by omega⟩

theorem samplePut {f : Nat → UInt8} (owner : Owned m) (fs : RamfsInv poolWords m)
    (hi : i < 256) (hq : q/4096 < 2048) (nz : inoBlk m i (q/4096) ≠ 0)
    (small : q%4096+n ≤ 4096) (dst : d = address (inoBlk m i (q/4096)) q)
    (put : ∀ j, j < n → peek t (d + bump j) = some (f j))
    (fr : Frame (fun p => c6iMetalLayout.ramfsPool.contains p ∧ ¬ Window d.toNat n p) a t)
    (hu : u < 256) (hp : p/4096 < 2048) :
    sample m t u p = if u = i ∧ q ≤ p ∧ p < q+n then f (p-q) else sample m a u p := by
  subst d
  by_cases hit : u = i ∧ q ≤ p ∧ p < q+n
  · rw [ite_eq_left hit]
    obtain ⟨same,lo,lt⟩ := hit
    subst i
    have ix : p/4096 = q/4096 := by omega
    have plus : address (inoBlk m u (q/4096)) p =
        address (inoBlk m u (q/4096)) q + bump (p-q) := by
      unfold address bump
      rw [BitVec.add_assoc,← BitVec.ofNat_add,show q%4096 + (p-q) = p%4096 by omega]
    simp only [sample,ix,ite_eq_right nz,plus,put (p-q) (by omega),Option.getD_some]
  rw [ite_eq_right hit]
  simp only [sample]
  split
  · rfl
  rename_i live
  rw [fr _ ⟨samplePool fs hu hp live,
    fun h => hit (hitRange owner hi hq hu hp small nz live h)⟩]

theorem clearedRead (clear : Cleared a t d n) (lt : j < n) :
    peek t (d + bump j) = some 0 := by
  have eq := clear.bytes j lt
  rw [BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.setWidth_eq] at eq
  exact eq

private theorem pageNat (hj : j < poolWords) (hb : b < 64) :
    (page j b).toNat = 0x100000000 + 4096*(64*j+b) := by
  rw [pool_size.2.1] at hj
  unfold page bump
  rw [BitVec.toNat_add,BitVec.toNat_add,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,
    BitVec.toNat_ofNat,BitVec.toNat_ofNat]
  change ((j % 2^64 * 2^18 % 2^64 + 0x100000000) % 2^64 + 4096*b % 2^64) % 2^64 = _
  omega

theorem samplePick (owner : Owned m) (fs : RamfsInv poolWords m)
    (hi : i < 256) (idx : blockIndex off k < 2048) (pick : Picked i off k m a r t)
    (hu : u < 256) (hp : p/4096 < 2048) :
    sample r t u p = sample m a u p := by
  cases pick with
  | present => rfl
  | @fresh j b t hole f clear =>
    have hj : probeIdx m j < poolWords := wordIdx_lt (fs.hint.resolve_right (by decide)) f.wordLt
    have hb := f.bitLt
    have hd : 64*probeIdx m j+b < 64*poolWords := by omega
    have pa := pageNat hj hb
    by_cases hit : u = i ∧ p/4096 = blockIndex off k
    · obtain ⟨sameInode,same⟩ := hit
      subst i
      have entry : (inoBlk (allocation m u (blockIndex off k) j b) u (p/4096)).toNat =
          64*probeIdx m j+b+1 := by
        rw [same]
        unfold allocation publish inoBlk
        rw [memLoad_memStore_same32,blockValue hd]
      have live : inoBlk (allocation m u (blockIndex off k) j b) u (p/4096) ≠ 0 := by
        intro z
        rw [z] at entry
        exact Nat.succ_ne_zero _ entry.symm
      have base : blockPa (inoBlk (allocation m u (blockIndex off k) j b) u (p/4096)) =
          page (probeIdx m j) b := by
        apply BitVec.eq_of_toNat_eq
        rw [blockPa_nat _ (by omega),entry,pa,Nat.add_sub_cancel]
      have old : inoBlk m u (p/4096) = 0 := by rw [same]; exact hole
      simp only [sample,old,ite_true,ite_eq_right live,address,base,
        clearedRead clear (Nat.mod_lt p (by decide : 0 < 4096)),Option.getD_some]
    have eq := getBlockOther fs hi idx (.fresh hole f) hu hp hit
    simp only [sample,eq]
    split
    · rfl
    rename_i nz
    have outside : ¬ Window (page (probeIdx m j) b).toNat 4096
        (address (inoBlk m u (p/4096)) p) := by
      have unused := owner.unclaimed (freeAtUnused f) hu hp
      have pos : (inoBlk m u (p/4096)).toNat ≠ 0 := fun h => nz (BitVec.eq_of_toNat_eq h)
      unfold Window
      rw [pa,addressNat nz]
      omega
    rw [clear.frame _ ⟨samplePool fs hu hp nz,outside⟩]

end Kernel.Proofs.Direct.ProcessFiles.WriteLeaf
