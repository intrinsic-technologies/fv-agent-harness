import Kernel.Proofs.ProcessOutRemoveRoute

namespace Kernel.Proofs.Direct.ProcessOutside.PutJournal
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Registry.PC Kernel.Proofs.KernelObjects.Ramfs
open Direct.LoaderBoundary (Avoids)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000

theorem editing {n : Nat} {x : View} {Q : View → Prop} (i : Nat) (h : Cert n x Q) :
    EditCert i n x Q := h.mono fun _ hp => hp.imp_right And.left

theorem fromRelease {i : Nat} (p : Addr) (hp : edited i p) : released i p := by
  rcases hp with old | ⟨table,off | parent⟩
  · exact .inl old
  · exact .inr ⟨table,.inl off⟩
  · exact .inr ⟨table,.inr (by unfold Window at parent ⊢; omega)⟩

theorem editStore {a : Addr} {n i : Nat} {v : BitVec n} (hi : i < 256)
    (whereAt : (0x429300 ≤ a.toNat ∧ a.toNat + n/8 ≤ 0x629300) ∨
      ((inodeAddr i).toNat ≤ a.toNat ∧ a.toNat + n/8 ≤ (inodeAddr i).toNat + 8296 ∧
       (a.toNat + n/8 ≤ (inodeAddr i).toNat + 24 ∨ (inodeAddr i).toNat + 32 ≤ a.toNat))) :
    Avoids (edited i) (Write.store a v).journal := by
  exact (eraseStore (a := a) (v := v) hi whereAt).mono fromRelease

theorem linkStore {i : Nat} (hi : i < 256) :
    Avoids (edited i) (Write.store (inodeAddr i + 28) 0#32).journal := by
  have prev := SlotModel.FsRun.Paths.inodeWrite (off := 28) (v := 0#32) hi (by decide)
  have b := inodeAddr_bounds hi
  have off : (inodeAddr i + 28).toNat = (inodeAddr i).toNat + 28 :=
    fieldAddr_toNat hi (c := 28) (by decide)
  have untouched : Avoids (fun p => Window 0x222ae0 0x206800 p ∧
      (¬ Window (inodeAddr i).toNat 8296 p ∨ Window ((inodeAddr i).toNat + 24) 4 p))
      (Write.store (inodeAddr i + 28) 0#32).journal := by
    refine .store prev.1 ?_ (by omega)
    rintro p hp ⟨_,rest⟩
    unfold Window at hp rest
    omega
  exact ⟨prev.1,fun p y mem h => h.elim (prev.2 p y mem) (untouched.2 p y mem)⟩

end Kernel.Proofs.Direct.ProcessOutside.PutJournal

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove.Unlink
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.Ramfs Kernel.Proofs.KernelTables.RuntimeInode.Release
open Kernel.Proofs.Registry.PC.Avoid (markOther)
open Kernel.Proofs.Registry.PC.Mx (unchanged)
open Direct.LoaderBoundary (AvoidCert)
open Direct.ProcessOutside.PutJournal (EditCert editing editStore)
open Direct.FsRecovery.Inode (slot_addr and_value bit_addr size_ea name_ea releaseCost scanCost)
open Kernel.Proofs.OutRemoveRead.Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove.Unlink
  renaming mask → maskRead
open Kernel.Proofs.OutRemoveRead.Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove.Unlink
  renaming read → slotRead
open Kernel.Proofs.OutRemoveRead.Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove.Unlink
  renaming advance → advanceRead
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000

variable {x y : View} {m start : Ram} {i j words : Nat} {v : BitVec 32}

theorem eraseOutside {y : View} (hi : i < 256) (hj : j < 2048)
    (nz : v ≠ 0) (bound : v.toNat ≤ 64*0x40000) (h : Masked x v y)
    (base : x.regs[2] = BitVec.ofNat 64 (8296*i)) (idx : x.regs[7] = BitVec.ofNat 64 j) :
    EditCert i 3 y (fun z => z.pc = 0x204a37 ∧ z.regs = y.regs ∧
      z.ram = memStore (unmark x.ram (v.toNat-1)) (blkAddr i j) 0#32) := by
  have base' := (h.keep 2 (by decide) (by decide)).trans base
  have idx' := (h.keep 7 (by decide) (by decide)).trans idx
  have addr : (y.regs[1] <<< 3) + 0x429300#64 = bitmapAddr ((v.toNat-1)/64) := by
    rw [h.rcx,bit_addr nz]
  have bb := bitmapAddr_bounds (w := (v.toNat-1)/64) (by omega)
  have kb := blkAddr_bounds hi hj
  have ib := inodeAddr_bounds hi
  apply AvoidCert.atPc h.pc
  slot_avoid_step (markOther _ _ ip204a5d rfl unchanged rfl) with [FsRecovery.Inode.andMem64,h.r8,and_value,addr]
  · exact FsRecovery.Inode.bitmap (by omega)
  · exact editStore hi (by omega)
  slot_avoid_step (markOther _ _ ip204a65 rfl unchanged rfl) with [FsRecovery.Fork.storeImm32,base',idx',slot_addr]
  · exact FsRecovery.Inode.slot hi hj
  · exact editStore hi (by omega)
  refine AvoidCert.jump (markOther _ _ ip204a70 rfl unchanged rfl) 0x204a37 (by decide +kernel) (by decide) rfl ?_
  apply AvoidCert.done
  refine ⟨rfl,rfl,?_⟩
  rw [h.ram]
  rfl

theorem headerOutside (hi : j < 256) (pc : x.pc = 0x204a7e)
    (base : x.regs[2] = BitVec.ofNat 64 (8296*j)) (ptr : x.regs[0] = inodeAddr j)
    (mode : x.regs[6] = inodeAddr j + 16#64) :
    EditCert j 4 x (fun y =>
      y.pc = 0x204a9d ∧ y.regs = x.regs ∧ y.ram = clearSlot x.ram j) := by
  have ib := inodeAddr_bounds hi
  have o8 : (inodeAddr j + 8#64).toNat = (inodeAddr j).toNat + 8 :=
    fieldAddr_toNat hi (c := 8) (by decide)
  have o16 : (inodeAddr j + 16#64).toNat = (inodeAddr j).toNat + 16 :=
    fieldAddr_toNat hi (c := 16) (by decide)
  have o40 : (inodeAddr j + 40#64).toNat = (inodeAddr j).toNat + 40 :=
    fieldAddr_toNat hi (c := 40) (by decide)
  apply AvoidCert.atPc pc
  slot_avoid_step (markOther _ _ ip204a7e rfl unchanged rfl) with [Form.storeImm,base,size_ea]
  · exact (inodeArea hi).sub 8 8 (by decide)
  · exact editStore hi (by omega)
  slot_avoid_step (markOther _ _ ip204a89 rfl unchanged rfl) with [Form.storeImm,ptr]
  · exact FsRecovery.Inode.first hi
  · exact editStore hi (by omega)
  slot_avoid_step (markOther _ _ ip204a90 rfl unchanged rfl) with
    [FsRecovery.Fork.storeImm32,mode]
  · exact (inodeArea hi).sub 16 4 (by decide)
  · exact editStore hi (by omega)
  slot_avoid_step (markOther _ _ ip204a96 rfl unchanged rfl) with
    [FsRecovery.Inode.storeImm8,base,name_ea]
  · exact (inodeArea hi).sub 40 1 (by decide)
  · exact editStore hi (by omega)
  apply AvoidCert.done
  exact ⟨rfl,rfl,rfl⟩

theorem releaseOutside (hi : i < 256) (hj : j < 2048) (hw : words ≤ 0x40000)
    (scan : Scan words m i j start x.ram)
    (base : x.regs[2] = BitVec.ofNat 64 (8296*i)) (idx : x.regs[7] = BitVec.ofNat 64 j)
    (r : Read x (inoBlk x.ram i j) y) :
    EditCert i (releaseCost (inoBlk x.ram i j)) y (Next x words m i j start) := by
  have keep := r.keep.mono (d := [1,8]) (by simp)
  by_cases zero : inoBlk x.ram i j = 0
  · rw [releaseCost,ite_eq_left zero]
    apply AvoidCert.done
    refine ⟨r.pc.trans (ite_eq_left zero),keep,?_⟩
    rw [r.ram]
    exact scan.skip hj zero
  · rw [releaseCost,ite_eq_right zero]
    have bound := scan.inv.blk i j hi hj
    have ip := r.pc.trans (ite_eq_right zero)
    refine (editing i (maskRead zero ip r.block)).bind (k := 3) ?_
    intro z h
    have base' := (r.keep 2 (by decide) (by decide)).trans base
    have idx' := (r.keep 7 (by decide) (by decide)).trans idx
    apply (eraseOutside hi hj zero (by omega) h base' idx').weaken
    rintro t ⟨out,regs,ram⟩
    refine ⟨out,?_,?_⟩
    · rw [regs]
      exact keep.trans h.keep
    · rw [ram,r.ram]
      exact scan.step hw hi hj zero

theorem scanStepOutside (hi : i < 256) (hj : j < 2048) (hw : words ≤ 0x40000)
    (base : x.regs[2] = BitVec.ofNat 64 (8296*i)) (h : Progress x words m i j y) :
    EditCert i (3 + (releaseCost (inoBlk m i j) + 3)) y (Progress x words m i (j+1)) := by
  have pc := h.pc.trans (ite_eq_right (Nat.ne_of_lt hj))
  have base' := (h.keep 2 (by decide) (by decide)).trans base
  rw [← h.scan.suffix j (Nat.le_refl _) hj]
  apply (editing i (slotRead hi hj pc base' h.idx)).bind
  intro z hz
  apply (releaseOutside hi hj hw h.scan base' h.idx hz).bind
  intro t ht
  have idx := (ht.keep 7 (by decide) (by decide)).trans h.idx
  apply (editing i (advanceRead hj ht.pc idx)).weaken
  rintro u ⟨out,index,keep,ram⟩
  refine ⟨out,index,h.keep.trans ?_,?_⟩
  · exact (ht.keep.mono (d := [1,7,8]) (by intro k hk; simp at hk ⊢; omega)).trans (keep.mono (by intro k hk; simp at hk ⊢; omega))
  · rw [ram]
    exact ht.scan

theorem scanLoopOutside (hi : i < 256) (hw : words ≤ 0x40000)
    (base : x.regs[2] = BitVec.ofNat 64 (8296*i)) (pc : x.pc = 0x204a43)
    (idx : x.regs[7] = 0) (init : Scan words m i 0 x.ram x.ram)
    (j : Nat) (hj : j ≤ 2048) :
    EditCert i (scanCost m i j) x (Progress x words m i j) := by
  induction j with
  | zero => exact .done ⟨pc,idx,.refl _ _,init⟩
  | succ j ih =>
    rw [scanCost]
    exact (ih (by omega)).bind fun _ prev => scanStepOutside hi hj hw base prev

end Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove.Unlink
