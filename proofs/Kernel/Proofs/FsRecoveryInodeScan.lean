import Kernel.Proofs.FsRecoveryInodeBlocks

namespace Kernel.Proofs.Direct.FsRecovery.Inode
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.Ramfs Kernel.Proofs.KernelTables.RuntimeInode.Release
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {x y : View} {m start : Ram} {i j words : Nat}

def releaseCost (v : BitVec 32) := if v = 0 then 0 else 7

def scanCost (m : Ram) (i : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => scanCost m i j + (3 + (releaseCost (inoBlk m i j) + 3))

structure Next (x : View) (words : Nat) (m : Ram) (i j : Nat) (start : Ram) (y : View) : Prop where
  pc : y.pc = 0x203320
  keep : KeepsRegs [1,7] x.regs y.regs
  scan : Scan words m i (j+1) start y.ram

theorem release (hi : i < 256) (hj : j < 2048) (hw : words ≤ 0x40000)
    (scan : Scan words m i j start x.ram)
    (base : x.regs[0] = BitVec.ofNat 64 (8296*i)) (idx : x.regs[6] = BitVec.ofNat 64 j)
    (r : Read x (inoBlk x.ram i j) y) :
    Cert (releaseCost (inoBlk x.ram i j)) y (Next x words m i j start) := by
  have keep := r.keep.mono (d := [1,7]) (by simp)
  by_cases zero : inoBlk x.ram i j = 0
  · rw [releaseCost,ite_eq_left zero]
    apply Cert.done
    refine ⟨r.pc.trans (ite_eq_left zero),keep,?_⟩
    rw [r.ram]
    exact scan.skip hj zero
  · rw [releaseCost,ite_eq_right zero]
    have bound := scan.inv.blk i j hi hj
    have ip := r.pc.trans (ite_eq_right zero)
    refine (mask zero ip r.block).bind (m := 3) ?_
    intro z h
    have base' := (r.keep 0 (by decide) (by decide)).trans base
    have idx' := (r.keep 6 (by decide) (by decide)).trans idx
    apply (erase hi hj zero (by omega) h base' idx').weaken
    rintro t ⟨out,regs,ram⟩
    refine ⟨out,?_,?_⟩
    · rw [regs]
      exact keep.trans h.keep
    · rw [ram,r.ram]
      exact scan.step hw hi hj zero

structure Progress (x : View) (words : Nat) (m : Ram) (i j : Nat) (y : View) : Prop where
  pc : y.pc = head j
  idx : y.regs[6] = BitVec.ofNat 64 j
  keep : KeepsRegs [1,6,7] x.regs y.regs
  scan : Scan words m i j x.ram y.ram

theorem scanStep (hi : i < 256) (hj : j < 2048) (hw : words ≤ 0x40000)
    (base : x.regs[0] = BitVec.ofNat 64 (8296*i)) (h : Progress x words m i j y) :
    Cert (3 + (releaseCost (inoBlk m i j) + 3)) y (Progress x words m i (j+1)) := by
  have pc := h.pc.trans (ite_eq_right (Nat.ne_of_lt hj))
  have base' := (h.keep 0 (by decide) (by decide)).trans base
  rw [← h.scan.suffix j (Nat.le_refl _) hj]
  apply (read hi hj pc base' h.idx).bind
  intro z hz
  apply (release hi hj hw h.scan base' h.idx hz).bind
  intro t ht
  have idx := (ht.keep 6 (by decide) (by decide)).trans h.idx
  apply (advance hj ht.pc idx).weaken
  rintro u ⟨out,index,keep,ram⟩
  refine ⟨out,index,h.keep.trans ?_,?_⟩
  · exact (ht.keep.mono (d := [1,6,7]) (by intro k hk; simp at hk ⊢; omega)).trans (keep.mono (by simp))
  · rw [ram]
    exact ht.scan

theorem scanLoop (hi : i < 256) (hw : words ≤ 0x40000)
    (base : x.regs[0] = BitVec.ofNat 64 (8296*i)) (pc : x.pc = 0x20332c)
    (idx : x.regs[6] = 0) (init : Scan words m i 0 x.ram x.ram)
    (j : Nat) (hj : j ≤ 2048) :
    Cert (scanCost m i j) x (Progress x words m i j) := by
  induction j with
  | zero => exact .done ⟨pc,idx,.refl _ _,init⟩
  | succ j ih =>
    rw [scanCost]
    exact (ih (by omega)).bind fun _ prev => scanStep hi hj hw base prev

end Kernel.Proofs.Direct.FsRecovery.Inode
