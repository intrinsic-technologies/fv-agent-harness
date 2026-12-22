import Kernel.Proofs.ProcessOutRemoveRefs

namespace Kernel.Proofs.Direct.ProcessOutside.PutJournal
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.Ramfs Kernel.Proofs.Registry.PC
open NetRun.DenialVisit (Widen)
open Direct.LoaderBoundary (Avoids)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

def kept (p : Addr) : Prop := Widen Journal.kept p ∨ Window 0x222ae0 0x206800 p

abbrev Cert := Avoid.OtherCert kept

def edited (i : Nat) (p : Addr) : Prop :=
  Widen Journal.kept p ∨ Window 0x222ae0 0x206800 p ∧
    (¬ Window (inodeAddr i).toNat 8296 p ∨ Window ((inodeAddr i).toNat + 24) 4 p)

def protectedAt (m : Ram) (i : Nat) (p : Addr) : Prop := PutKeptRefs m i p ∨ edited i p

abbrev EditCert (i : Nat) := Avoid.OtherCert (edited i)

def released (i : Nat) (p : Addr) : Prop :=
  Widen Journal.kept p ∨ Window 0x222ae0 0x206800 p ∧
    (¬ Window (inodeAddr i).toNat 8296 p ∨ Window ((inodeAddr i).toNat + 24) 8 p)

abbrev FreeCert (i : Nat) := Avoid.OtherCert (released i)

theorem above {a : Addr} {n : Nat} {v : BitVec n}
    (lo : 0x1220000 ≤ a.toNat) (hi : a.toNat + n/8 ≤ 0x1240000) :
    Avoids kept (Write.store a v).journal := by
  have prev := PhysicalJournal.above (v := v) lo hi
  have untouched : Avoids (Window 0x222ae0 0x206800) (Write.store a v).journal := by
    refine .store prev.1 ?_ (by omega)
    intro p hp hit
    unfold Window at hp hit
    omega
  exact ⟨prev.1,fun p b mem h => h.elim (prev.2 p b mem) (untouched.2 p b mem)⟩

theorem eraseStore {a : Addr} {n i : Nat} {v : BitVec n} (hi : i < 256)
    (whereAt : (0x429300 ≤ a.toNat ∧ a.toNat + n/8 ≤ 0x629300) ∨
      ((inodeAddr i).toNat ≤ a.toNat ∧ a.toNat + n/8 ≤ (inodeAddr i).toNat + 8296 ∧
       (a.toNat + n/8 ≤ (inodeAddr i).toNat + 24 ∨ (inodeAddr i).toNat + 32 ≤ a.toNat))) :
    Avoids (released i) (Write.store a v).journal := by
  have b := inodeAddr_bounds hi
  have prev := ReapJournal.inodeStore (a := a) (v := v) (by omega) (by omega) (by omega)
  have untouched : Avoids (fun p => Window 0x222ae0 0x206800 p ∧
      (¬ Window (inodeAddr i).toNat 8296 p ∨ Window ((inodeAddr i).toNat + 24) 8 p))
      (Write.store a v).journal := by
    refine .store prev.1 ?_ (by omega)
    rintro p hp ⟨table,rest⟩
    unfold Window at hp table rest
    omega
  exact ⟨prev.1,fun p y mem h => h.elim (prev.2 p y mem) (untouched.2 p y mem)⟩

leaf_journal_in Kernel.Proofs.Direct.ProcessOutside.PutJournal SlotModel.FsRecovery.Inode.enter
leaf_journal_in Kernel.Proofs.Direct.ProcessOutside.PutJournal SlotModel.FsRecovery.Inode.identify
leaf_journal_in Kernel.Proofs.Direct.ProcessOutside.PutJournal SlotModel.FsRecovery.Inode.links
leaf_journal_in Kernel.Proofs.Direct.ProcessOutside.PutJournal SlotModel.FsRecovery.Inode.refs
leaf_journal_in Kernel.Proofs.Direct.ProcessOutside.PutJournal SlotModel.FsRecovery.Inode.beginScan
leaf_journal_in Kernel.Proofs.Direct.ProcessOutside.PutJournal SlotModel.FsRecovery.Inode.read
leaf_journal_in Kernel.Proofs.Direct.ProcessOutside.PutJournal SlotModel.FsRecovery.Inode.mask
leaf_journal_in Kernel.Proofs.Direct.ProcessOutside.PutJournal SlotModel.FsRecovery.Inode.advance
leaf_journal_in Kernel.Proofs.Direct.ProcessOutside.PutJournal SlotModel.FsRecovery.Inode.early
leaf_journal_in Kernel.Proofs.Direct.ProcessOutside.PutJournal SlotModel.FsRecovery.Inode.finish_exact

end Kernel.Proofs.Direct.ProcessOutside.PutJournal

namespace Kernel.Proofs.Direct.SlotModel.FsRecovery.Inode
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.Ramfs Kernel.Proofs.KernelTables.RuntimeInode.Release
open Kernel.Proofs.Direct.FsRecovery.Inode
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Registry.PC.Avoid (markOther)
open Kernel.Proofs.Registry.PC.Mx (unchanged)
open Kernel.Proofs.Direct.ProcessOutside.PutJournal (FreeCert eraseStore)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem _root_.Kernel.Proofs.Direct.ProcessOutside.PutJournal.erase
    {x : View} {i j : Nat} {v : BitVec 32} {y : View} (hi : i < 256) (hj : j < 2048)
    (nz : v ≠ 0) (bound : v.toNat ≤ 64*0x40000) (h : Masked x v y)
    (base : x.regs[0] = BitVec.ofNat 64 (8296*i)) (idx : x.regs[6] = BitVec.ofNat 64 j) :
    FreeCert i 3 y (fun z => z.pc = 0x203320 ∧ z.regs = y.regs ∧
      z.ram = memStore (unmark x.ram (v.toNat-1)) (blkAddr i j) 0#32) := by
  have base' := (h.keep 0 (by decide) (by decide)).trans base
  have idx' := (h.keep 6 (by decide) (by decide)).trans idx
  have addr : (y.regs[1] <<< 3) + 0x429300#64 = bitmapAddr ((v.toNat-1)/64) := by
    rw [h.rcx,bit_addr nz]
  have bb := bitmapAddr_bounds (w := (v.toNat-1)/64) (by omega)
  have kb := blkAddr_bounds hi hj
  have ib := inodeAddr_bounds hi
  apply AvoidCert.atPc h.pc
  slot_avoid_step (markOther _ _ ip203346 rfl unchanged rfl) with [andMem64,h.rdi,and_value,addr]
  · exact bitmap (by omega)
  · exact eraseStore hi (by omega)
  slot_avoid_step (markOther _ _ ip20334e rfl unchanged rfl) with [Fork.storeImm32,base',idx',slot_addr]
  · exact slot hi hj
  · exact eraseStore hi (by omega)
  refine AvoidCert.jump (markOther _ _ ip203359 rfl unchanged rfl) 0x203320 (by decide +kernel) (by decide) rfl ?_
  apply AvoidCert.done
  refine ⟨rfl,rfl,?_⟩
  rw [h.ram]
  rfl

theorem _root_.Kernel.Proofs.Direct.ProcessOutside.PutJournal.header
    {x : View} {i : Nat} (hi : i < 256) (pc : x.pc = 0x20335b)
    (base : x.regs[0] = BitVec.ofNat 64 (8296*i)) (ptr : x.regs[2] = inodeAddr i) :
    FreeCert i 4 x
      (fun y => y.pc = 0x20337e ∧ y.regs = x.regs ∧ y.ram = clearSlot x.ram i) := by
  have ib := inodeAddr_bounds hi
  have o8 : (inodeAddr i + 8#64).toNat = (inodeAddr i).toNat + 8 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  have o16 : (inodeAddr i + 16#64).toNat = (inodeAddr i).toNat + 16 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  have o40 : (inodeAddr i + 40#64).toNat = (inodeAddr i).toNat + 40 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  apply AvoidCert.atPc pc
  slot_avoid_step (markOther _ _ ip20335b rfl unchanged rfl) with [Form.storeImm,base,size_ea]
  · exact (inode hi).sub 8 8 (by decide)
  · exact eraseStore hi (by omega)
  slot_avoid_step (markOther _ _ ip203366 rfl unchanged rfl) with [Form.storeImm,ptr]
  · exact first hi
  · exact eraseStore hi (by omega)
  slot_avoid_step (markOther _ _ ip20336d rfl unchanged rfl) with [Fork.storeImm32,base,mode_ea]
  · exact (inode hi).sub 16 4 (by decide)
  · exact eraseStore hi (by omega)
  slot_avoid_step (markOther _ _ ip203377 rfl unchanged rfl) with [storeImm8,base,name_ea]
  · exact (inode hi).sub 40 1 (by decide)
  · exact eraseStore hi (by omega)
  apply AvoidCert.done
  exact ⟨rfl,rfl,rfl⟩

end Kernel.Proofs.Direct.SlotModel.FsRecovery.Inode
