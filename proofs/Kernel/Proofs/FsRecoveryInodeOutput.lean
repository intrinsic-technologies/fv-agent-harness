import Kernel.Proofs.FsRecoverySlotInode

namespace Kernel.Proofs.Direct.SlotModel.FsRecovery.Inode
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.Ramfs Kernel.Proofs.KernelTables.RuntimeInode.Release
open Kernel.Proofs.Direct.FsRecovery.Inode
set_option autoImplicit false
set_option maxHeartbeats 380000
set_option maxRecDepth 8192

variable {x y : View} {m start : Ram} {i j words : Nat}

def clearEntry (r : Ram) (i j : Nat) :=
  let v := inoBlk r i j
  if v = 0 then r else memStore (unmark r (v.toNat-1)) (blkAddr i j) 0#32

def walk (r : Ram) (i : Nat) : Nat → Ram
  | 0 => r
  | j+1 => clearEntry (walk r i j) i j

theorem clearEntry_cert (hi : i < 256) (hj : j < 2048) (hw : words ≤ 0x40000)
    (scan : Scan words m i j start x.ram)
    (base : x.regs[0] = BitVec.ofNat 64 (8296*i)) (idx : x.regs[6] = BitVec.ofNat 64 j)
    (r : Read x (inoBlk x.ram i j) y) :
    Cert (releaseCost (inoBlk x.ram i j)) y
      (fun z => Next x words m i j start z ∧ z.ram = clearEntry x.ram i j) := by
  have keep := r.keep.mono (d := [1,7]) (by simp)
  by_cases zero : inoBlk x.ram i j = 0
  · rw [releaseCost,ite_eq_left zero]
    apply Cert.done
    refine ⟨⟨r.pc.trans (ite_eq_left zero),keep,?_⟩,?_⟩
    · rw [r.ram]; exact scan.skip hj zero
    · simpa only [clearEntry,ite_eq_left zero] using r.ram
  · rw [releaseCost,ite_eq_right zero]
    have bound := scan.inv.blk i j hi hj
    refine (mask zero (r.pc.trans (ite_eq_right zero)) r.block).bind (m := 3) ?_
    intro z h
    have base' := (r.keep 0 (by decide) (by decide)).trans base
    have idx' := (r.keep 6 (by decide) (by decide)).trans idx
    apply (erase hi hj zero (by omega) h base' idx').weaken
    rintro t ⟨out,regs,ram⟩
    rw [r.ram] at ram
    refine ⟨⟨out,?_,?_⟩,?_⟩
    · rw [regs]; exact keep.trans h.keep
    · rw [ram]; exact scan.step hw hi hj zero
    · simpa only [clearEntry,ite_eq_right zero] using ram

theorem walk_cert (hi : i < 256) (hw : words ≤ 0x40000)
    (base : x.regs[0] = BitVec.ofNat 64 (8296*i)) (pc : x.pc = 0x20332c)
    (idx : x.regs[6] = 0) (init : Scan words m i 0 x.ram x.ram)
    (j : Nat) (hj : j ≤ 2048) :
    Cert (scanCost m i j) x (fun t => Progress x words m i j t ∧ t.ram = walk x.ram i j) := by
  induction j with
  | zero => exact .done ⟨⟨pc,idx,.refl _ _,init⟩,rfl⟩
  | succ j ih =>
    have lt : j < 2048 := hj
    rw [scanCost]
    apply (ih (by omega)).bind
    rintro y ⟨h,mem⟩
    have ip := h.pc.trans (ite_eq_right (Nat.ne_of_lt lt))
    have base' := (h.keep 0 (by decide) (by decide)).trans base
    rw [← h.scan.suffix j (Nat.le_refl _) lt]
    apply (read hi lt ip base' h.idx).bind
    intro z hz
    apply (clearEntry_cert hi lt hw h.scan base' h.idx hz).bind
    rintro t ⟨ht,updated⟩
    have index := (ht.keep 6 (by decide) (by decide)).trans h.idx
    apply (advance lt ht.pc index).weaken
    rintro u ⟨out,next,keep,ram⟩
    refine ⟨⟨out,next,h.keep.trans ?_,?_⟩,?_⟩
    · exact (ht.keep.mono (d := [1,6,7]) (by intro k hk; simp at hk ⊢; omega)).trans (keep.mono (by simp))
    · rw [ram]; exact ht.scan
    · rw [ram,updated,mem,walk]

end Kernel.Proofs.Direct.SlotModel.FsRecovery.Inode
