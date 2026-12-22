import Kernel.Proofs.FsRecoveryInodeEffects

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Open.Truncate
open X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.Ramfs Kernel.Proofs.KernelTables.RuntimeInode.Release
open Kernel.Proofs.SymbolRegions
open Direct.FsRecovery.Inode (saved saved_frame saved_high Stack)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 380000

variable {i j words : Nat} {m n : Ram} {bp : Addr}

def top : Addr := 0x123fec8

theorem stack : Stack top := by unfold Stack top; decide

def zeroSize (n : Ram) (i : Nat) := memStore n (inodeAddr i + 8) (0#64)

def changes (i : Nat) : List Prelude.MemoryRegion :=
  [⟨(inodeAddr i).toNat+104,8192⟩,blkBitmapRegion,⟨(inodeAddr i).toNat+8,8⟩]

structure Effects (words i : Nat) (m : Ram) (bp : Addr) (n : Ram) : Prop where
  writes : RamWriteFrame (saved m top bp) n (changes i)
  inv : RamfsInv words n
  secret : ∀ nk ksz, i ≠ 2 → SecretInv nk ksz m → SecretInv nk ksz n
  size : inoSize n i = 0
  holes : ∀ j, j < 2048 → inoBlk n i j = 0
  bits : ReleasedBits words m n i

theorem clear (hi : i < 256) (hw : words ≤ 0x40000)
    (scan : Scan words m i 2048 (saved m top bp) n) :
    Effects words i m bp (zeroSize n i) := by
  have b := inodeAddr_bounds hi
  have sz : (inodeAddr i + 8).toNat = (inodeAddr i).toNat + 8 :=
    fieldAddr_toNat hi (c := 8) (by decide)
  have f : RamWriteFrame n (zeroSize n i) [⟨(inodeAddr i).toNat+8,8⟩] :=
    (RamWriteFrame.refl _ _).memStore _ (inRegions_head (by dsimp only; omega))
  have hdr : RamWriteFrame n (zeroSize n i) [⟨(inodeAddr i).toNat,104⟩] :=
    (RamWriteFrame.refl _ _).memStore _ (inRegions_head (by dsimp only; omega))
  refine ⟨scan.frame.trans_append f,scan.inv.store_size hi 0 (by decide),?_,
    read_back _ _ _ (by decide) (by decide),?_,scan.finish hw hi hdr⟩
  · intro nk ksz ne sec
    have start := sec.frame_high (saved_frame stack m bp) (saved_high stack)
    exact (scan.secret nk ksz ne start).store_hdr hi (c := 8) (0#64) sz (by decide)
      (.inr (.inr ⟨ne,by decide,by decide⟩))
  · intro j hj
    have loc := blkAddr_bounds hi hj
    unfold inoBlk zeroSize
    rw [read_past _ _ _ _ _ (by unfold Separate; omega)]
    exact scan.blk j hj

theorem Effects.stackWords (h : Effects words i m bp n) (hi : i < 256) :
    memLoad n 0x123fec0 64 = bp ∧ memLoad n 0x123fec8 64 = memLoad m 0x123fec8 64 := by
  have bounds := inodeAddr_bounds hi
  have away (a : Addr) (lo : 0x123fec0 ≤ a.toNat) (high : a.toNat ≤ 0x123fec8) :
      memLoad n a 64 = memLoad (saved m top bp) a 64 := by
    apply h.writes.memLoad_eq
    simp only [changes,outside_cons,outside_nil,blkBitmapRegion]
    omega
  rw [away _ (by decide) (by decide),away _ (by decide) (by decide)]
  exact ⟨read_back _ _ _ (by decide) (by decide),read_past _ _ _ _ _ (by decide)⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.Open.Truncate
