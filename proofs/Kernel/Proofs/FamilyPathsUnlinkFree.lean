import Kernel.Proofs.FamilyPathsUnlinkScan
import Kernel.Proofs.FamilyPathsMkdirIdentify

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove.Unlink
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Direct.ProcessRun (Regs)
open Kernel.Proofs.Direct.FsRun (poolWords)
open Kernel.Proofs.KernelObjects.Ramfs Kernel.Proofs.KernelTables.RuntimeInode.Release
open Kernel.Proofs.Registry.PC
open Kernel.Proofs.Registry.PC.Avoid (markOther)
open Kernel.Proofs.Registry.PC.Mx (unchanged)
open Direct.LoaderBoundary (AvoidCert)
open Direct.FsRecovery.Inode (size_ea name_ea scanCost)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {j : Nat} {x : View} {m : Ram} {rs : Regs}

theorem header (hi : j < 256) (pc : x.pc = 0x204a7e)
    (base : x.regs[2] = BitVec.ofNat 64 (8296*j)) (ptr : x.regs[0] = inodeAddr j)
    (mode : x.regs[6] = inodeAddr j + 16#64) :
    PhysicalJournal.Cert 4 x (fun y =>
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
  · exact ReapJournal.inodeStore (by omega) (by omega) (by omega)
  slot_avoid_step (markOther _ _ ip204a89 rfl unchanged rfl) with [Form.storeImm,ptr]
  · exact FsRecovery.Inode.first hi
  · exact ReapJournal.inodeStore (by omega) (by omega) (by omega)
  slot_avoid_step (markOther _ _ ip204a90 rfl unchanged rfl) with
    [FsRecovery.Fork.storeImm32,mode]
  · exact (inodeArea hi).sub 16 4 (by decide)
  · exact ReapJournal.inodeStore (by omega) (by omega) (by omega)
  slot_avoid_step (markOther _ _ ip204a96 rfl unchanged rfl) with
    [FsRecovery.Inode.storeImm8,base,name_ea]
  · exact (inodeArea hi).sub 40 1 (by decide)
  · exact ReapJournal.inodeStore (by omega) (by omega) (by omega)
  apply AvoidCert.done
  exact ⟨rfl,rfl,rfl⟩

structure Located (rs : Regs) (m : Ram) (j : Nat) (x : View) : Prop where
  sp : x.regs[4] = 0x123ff00
  stride : x.regs[15] = rs[15]
  base : x.regs[2] = BitVec.ofNat 64 (8296*j)
  ptr : x.regs[0] = inodeAddr j
  ram : x.ram = m

theorem Located.beginScan (h : Located rs m j x) (pc : x.pc = 0x204a2c) :
    PhysicalJournal.Cert 3 x (fun y =>
      y.pc = 0x204a43 ∧ y.regs[6] = inodeAddr j + 16#64 ∧ y.regs[7] = 0 ∧ Located rs m j y) := by
  apply AvoidCert.atPc pc
  jstep (markOther _ _ ip204a2c rfl unchanged rfl) with [h.base,Direct.FsRecovery.Inode.mode_ea]
  jstep (markOther _ _ ip204a33 rfl unchanged rfl) with []
  refine AvoidCert.jump (markOther _ _ ip204a35 rfl unchanged rfl) 0x204a43
    (by decide) (by decide) rfl (.done ?_)
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,h.ram⟩
  all_goals simp [h.sp,h.stride,h.base,h.ptr]

end Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove.Unlink
