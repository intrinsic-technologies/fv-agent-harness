import Kernel.Proofs.FsSyscallInodeJournal
import Kernel.Proofs.RegistryPCJournalRule

namespace Kernel.Proofs.Direct.SlotModel.FsRecovery.Inode
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.Ramfs Kernel.Proofs.KernelTables.RuntimeInode.Release
open Kernel.Proofs.Direct.FsRecovery.Inode
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Registry.PC.Mx (mark unchanged)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem _root_.Kernel.Proofs.Registry.PC.Journal.Checked.SlotModel.FsRecovery.Inode.enter
    {x : View} {i : Nat} {s : Addr} (hi : i < 256) (st : Stack s) (pc : x.pc = 0x2032e0)
    (sp : x.regs[4] = s) (arg : x.regs[7].setWidth 32 = BitVec.ofNat 32 i) :
    Kernel.Proofs.Registry.PC.Journal.Cert 4 x (Enter x i s) := by
  have prev := st.prev
  have prev' : (s - 8#64).toNat = s.toNat - 8 := prev
  have bounds := st
  unfold Stack at bounds
  apply AvoidCert.atPc pc
  slot_avoid_step (mark _ _ ip2032e0 rfl unchanged) with [sp]
  · exact Stack.saved st
  · exact Kernel.Proofs.Registry.PC.Journal.above (by omega) (by omega)
  slot_avoid_step (mark _ _ ip2032e1 rfl unchanged) with [sp]
  slot_avoid_step (mark _ _ ip2032e4 rfl unchanged) with [Direct.PrepMap.test32,arg]
  refine AvoidCert.jcc (mark _ _ ip2032e6 rfl unchanged) 0x203307 0x2032e8
    (by decide +kernel) (by decide) (by decide) rfl ?_
  all_goals try direct_normalize
  apply AvoidCert.done
  refine ⟨test_index hi _,?_,?_,?_⟩
  · simp
  · intro k hk free
    simp at free
    simp (disch := omega)
  · rfl

theorem _root_.Kernel.Proofs.Registry.PC.Journal.Checked.SlotModel.FsRecovery.Inode.erase
    {x : View} {i j : Nat} {v : BitVec 32} {y : View} (hi : i < 256) (hj : j < 2048)
    (nz : v ≠ 0) (bound : v.toNat ≤ 64*0x40000) (h : Masked x v y)
    (base : x.regs[0] = BitVec.ofNat 64 (8296*i)) (idx : x.regs[6] = BitVec.ofNat 64 j) :
    Kernel.Proofs.Registry.PC.Journal.Cert 3 y (fun z => z.pc = 0x203320 ∧ z.regs = y.regs ∧
      z.ram = memStore (unmark x.ram (v.toNat-1)) (blkAddr i j) 0#32) := by
  have base' := (h.keep 0 (by decide) (by decide)).trans base
  have idx' := (h.keep 6 (by decide) (by decide)).trans idx
  have addr : (y.regs[1] <<< 3) + 0x429300#64 = bitmapAddr ((v.toNat-1)/64) := by
    rw [h.rcx,bit_addr nz]
  have bb := bitmapAddr_bounds (w := (v.toNat-1)/64) (by omega)
  have kb := blkAddr_bounds hi hj
  have ib := inodeAddr_bounds hi
  apply AvoidCert.atPc h.pc
  slot_avoid_step (mark _ _ ip203346 rfl unchanged) with [andMem64,h.rdi,and_value,addr]
  · exact bitmap (by omega)
  · exact Kernel.Proofs.Registry.PC.Journal.high (by omega) (by omega)
  slot_avoid_step (mark _ _ ip20334e rfl unchanged) with [Fork.storeImm32,base',idx',slot_addr]
  · exact slot hi hj
  · exact Kernel.Proofs.Registry.PC.Journal.high (by omega) (by omega)
  refine AvoidCert.jump (mark _ _ ip203359 rfl unchanged) 0x203320 (by decide +kernel) (by decide) rfl ?_
  apply AvoidCert.done
  refine ⟨rfl,rfl,?_⟩
  rw [h.ram]
  rfl

theorem _root_.Kernel.Proofs.Registry.PC.Journal.Checked.SlotModel.FsRecovery.Inode.header
    {x : View} {i : Nat} (hi : i < 256) (pc : x.pc = 0x20335b)
    (base : x.regs[0] = BitVec.ofNat 64 (8296*i)) (ptr : x.regs[2] = inodeAddr i) :
    Kernel.Proofs.Registry.PC.Journal.Cert 4 x
      (fun y => y.pc = 0x20337e ∧ y.regs = x.regs ∧ y.ram = clearSlot x.ram i) := by
  have ib := inodeAddr_bounds hi
  have o8 : (inodeAddr i + 8#64).toNat = (inodeAddr i).toNat + 8 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  have o16 : (inodeAddr i + 16#64).toNat = (inodeAddr i).toNat + 16 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  have o40 : (inodeAddr i + 40#64).toNat = (inodeAddr i).toNat + 40 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  apply AvoidCert.atPc pc
  slot_avoid_step (mark _ _ ip20335b rfl unchanged) with [Form.storeImm,base,size_ea]
  · exact (inode hi).sub 8 8 (by decide)
  · exact Kernel.Proofs.Registry.PC.Journal.high (by omega) (by omega)
  slot_avoid_step (mark _ _ ip203366 rfl unchanged) with [Form.storeImm,ptr]
  · exact first hi
  · exact Kernel.Proofs.Registry.PC.Journal.high (by omega) (by omega)
  slot_avoid_step (mark _ _ ip20336d rfl unchanged) with [Fork.storeImm32,base,mode_ea]
  · exact (inode hi).sub 16 4 (by decide)
  · exact Kernel.Proofs.Registry.PC.Journal.high (by omega) (by omega)
  slot_avoid_step (mark _ _ ip203377 rfl unchanged) with [storeImm8,base,name_ea]
  · exact (inode hi).sub 40 1 (by decide)
  · exact Kernel.Proofs.Registry.PC.Journal.high (by omega) (by omega)
  apply AvoidCert.done
  exact ⟨rfl,rfl,rfl⟩

end Kernel.Proofs.Direct.SlotModel.FsRecovery.Inode

namespace Kernel.Proofs.Registry.PC.Journal
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
registry_journal SlotModel.FsRecovery.Inode.ramfs_inode_put_exact
registry_journal SlotModel.FsRecovery.Close.putInode
end Kernel.Proofs.Registry.PC.Journal
