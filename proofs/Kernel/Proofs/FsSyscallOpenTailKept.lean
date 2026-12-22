import Kernel.Proofs.FsSyscallOpenTailOfile
import Kernel.Proofs.WordCompareOpenFinish
import Kernel.Proofs.FsSyscallInodeLeaves
import Kernel.Proofs.RunGuardPhysicalReleaseJournal
import Kernel.Proofs.FsSyscallPipe2Lift

namespace Kernel.Proofs.Registry.PC.Journal
open X86 X86.Helpers X86.Machine X86Proofs
open Direct.LoaderBoundary (Avoids)
theorem openStore {a : BitVec 64} {n : Nat} {v : BitVec n} (lo : 0x222ae0 ≤ a.toNat)
    (tight : a.toNat + n/8 ≤ 0x629300) : Avoids kept (Direct.Write.store a v).journal :=
  high lo (by omega)
end Kernel.Proofs.Registry.PC.Journal

namespace Kernel.Proofs.Registry.PC.PhysicalJournal
open X86 X86.Helpers X86.Machine X86Proofs
open Direct.LoaderBoundary (Avoids)
theorem openStore {a : BitVec 64} {n : Nat} {v : BitVec n} (lo : 0x222ae0 ≤ a.toNat)
    (tight : a.toNat + n/8 ≤ 0x629300) :
    Avoids (Direct.NetRun.DenialVisit.Widen Journal.kept) (Direct.Write.store a v).journal :=
  ReapJournal.inodeStore lo (by omega) tight
end Kernel.Proofs.Registry.PC.PhysicalJournal

namespace Kernel.Proofs.Registry.PC.ReapJournal
open X86 X86.Helpers X86.Machine X86Proofs
open Direct.LoaderBoundary (Avoids)
theorem openStore {a : BitVec 64} {n : Nat} {v : BitVec n} (lo : 0x222ae0 ≤ a.toNat)
    (tight : a.toNat + n/8 ≤ 0x629300) : Avoids kept (Direct.Write.store a v).journal :=
  inodeStore lo (by omega) tight
end Kernel.Proofs.Registry.PC.ReapJournal

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Open.Mode
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.Ramfs (inodeAddr inodeAddr_bounds fieldAddr_toNat mode_addr
  idx_scale zext32_low inoMode)
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Registry.PC.Mx (mark unchanged)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

theorem _root_.Kernel.Proofs.Registry.PC.Journal.Checked.SlotModel.FsRun.Open.Mode.load
    {x : View} {i : Nat} (hi : i < 256) (pc : x.pc = 0x203e3c) (bp : x.regs[5] = 0x123ff10)
    (ino : memLoad x.ram 0x123fee4 32 = BitVec.ofNat 32 i) :
    Kernel.Proofs.Registry.PC.Journal.Cert 5 x (Loaded x i) := by
  have word : memLoad x.ram 0x123fee4#64 32 = BitVec.ofNat 32 i := ino
  apply AvoidCert.atPc pc
  jstep (mark _ _ ip203e3c rfl unchanged) with [bp]
  · slot_guard [bp]
  · refine Kernel.Proofs.Registry.PC.Journal.above ?_ ?_ <;> simp only [BitVec.reduceToNat] <;> omega
  jstep (mark _ _ ip203e40 rfl unchanged) with [Direct.RandomRun.load32X,bp,word]
  · slot_guard [bp]
  jstep (mark _ _ ip203e44 rfl unchanged) with [scale hi]
  jstep (mark _ _ ip203e4b rfl unchanged) with []
  jstep (mark _ _ ip203e50 rfl unchanged) with [maskX,modeEa,Direct.UserMap.and_value]
  · exact ((FsRecovery.Inode.inode hi).sub 16 4 (by decide)).mono fun _ => Workspace.input
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_,?_,rfl⟩
  · simp only [Vector.getElem_set_self,maskLow]
    change memLoad (spill x) (inodeAddr i + 16#64) 32 &&& 0xf000#32 = _
    rw [spillMode x hi]
    rfl
  · simp
  · simp
  · intro k hk free
    simp at free
    simp (disch := omega)

theorem _root_.Kernel.Proofs.Registry.PC.Journal.Checked.SlotModel.FsRun.Open.Mode.call
    {x : View} (pc : x.pc = 0x203e65) (sp : x.regs[4] = 0x123fed0) :
    Kernel.Proofs.Registry.PC.Journal.Cert 4 x (Args x) := by
  apply AvoidCert.atPc pc
  jstep (mark _ _ ip203e65 rfl unchanged) with []
  jstep (mark _ _ ip203e67 rfl unchanged) with
    [Direct.PrepMemory.andImm32,Direct.UserMap.and_value,zext32_low]
  jstep (mark _ _ ip203e6d rfl unchanged) with [Direct.PrepCert.Form.move32X]
  refine AvoidCert.call (mark _ _ ip203e70 rfl unchanged) 0x202160 0x203e75
    (by decide) rfl (by decide) rfl ?_ ?_ ?_
  · direct_normalize
    slot_guard [sp]
  · direct_normalize
    simp only [sp]
    exact Kernel.Proofs.Registry.PC.Journal.above (by decide) (by decide)
  direct_normalize
  apply AvoidCert.done
  simp only [sp]
  refine ⟨rfl,?_,?_,?_,?_,rfl⟩
  · simp
  · simp
  · simp
  · intro k hk free
    simp at free
    simp (disch := omega)
end Kernel.Proofs.Direct.SlotModel.FsRun.Open.Mode

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Open
open X86 X86.Helpers X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.Ramfs (RamfsInv inRegions_head)
open Direct.FsRecovery.Inode (scanCost)
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Registry.PC.Mx (mark unchanged)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

namespace Cut
theorem _root_.Kernel.Proofs.Registry.PC.Journal.Checked.SlotModel.FsRun.Open.Cut.call
    {x : View} {i : Nat} (pc : x.pc = 0x203e9e) (sp : x.regs[4] = 0x123fed0)
    (ino : x.regs[15].setWidth 32 = BitVec.ofNat 32 i) :
    Kernel.Proofs.Registry.PC.Journal.Cert 3 x (Called x i) := by
  apply AvoidCert.atPc pc
  jstep (mark _ _ ip203e9e rfl unchanged) with [Direct.PrepCert.Form.move32X]
  jstep (mark _ _ ip203ea1 rfl unchanged) with []
  refine AvoidCert.call (mark _ _ ip203ea4 rfl unchanged) 0x203270 0x203ea9
    (by decide) rfl (by decide) rfl ?_ ?_ ?_
  · direct_normalize
    slot_guard [sp]
  · direct_normalize
    simp only [sp]
    exact Kernel.Proofs.Registry.PC.Journal.above (by decide) (by decide)
  direct_normalize
  apply AvoidCert.done
  simp only [sp]
  refine ⟨rfl,by simp,by simp,?_,?_,rfl⟩
  · simpa using ino
  · intro k hk free
    simp at free
    simp (disch := omega)
end Cut
end Kernel.Proofs.Direct.SlotModel.FsRun.Open

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Open.Truncate
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.Ramfs Kernel.Proofs.KernelTables.RuntimeInode.Release
open Direct.FsRecovery.Inode (saved saved_scan scanCost scale size_ea slot_addr branch32
  rol_value shr_value and_value mask_value bit_addr)
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Registry.PC.Mx (mark unchanged)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

theorem _root_.Kernel.Proofs.Registry.PC.Journal.Checked.SlotModel.FsRun.Open.Truncate.entry
    {x : View} {i : Nat} (hi : i < 256) (pc : x.pc = 0x203270) (sp : x.regs[4] = 0x123fec8)
    (arg : x.regs[7].setWidth 32 = BitVec.ofNat 32 i) :
    Kernel.Proofs.Registry.PC.Journal.Cert 6 x (Enter x i) := by
  apply AvoidCert.atPc pc
  jstep (mark _ _ ip203270 rfl unchanged) with [sp]
  · slot_guard [sp]
  · refine Kernel.Proofs.Registry.PC.Journal.above ?_ ?_ <;> simp only [BitVec.reduceToNat] <;> omega
  jstep (mark _ _ ip203271 rfl unchanged) with []
  jstep (mark _ _ ip203274 rfl unchanged) with []
  jstep (mark _ _ ip203276 rfl unchanged) with [scale hi arg]
  jstep (mark _ _ ip20327d rfl unchanged) with []
  refine AvoidCert.jump (mark _ _ ip20327f rfl unchanged) 0x20329c (by decide) (by decide) rfl ?_
  apply AvoidCert.done
  refine ⟨rfl,by simp,by simp,by simp,?_,rfl⟩
  intro j hj free
  simp at free
  simp (disch := omega)

theorem _root_.Kernel.Proofs.Registry.PC.Journal.Checked.SlotModel.FsRun.Open.Truncate.erase
    {x : View} {i j : Nat} {v : BitVec 32} {y : View} (hi : i < 256) (hj : j < 2048)
    (nz : v ≠ 0) (bound : v.toNat ≤ 64*0x40000) (h : Masked x v y)
    (base : x.regs[0] = BitVec.ofNat 64 (8296*i)) (idx : x.regs[2] = BitVec.ofNat 64 j) :
    Kernel.Proofs.Registry.PC.Journal.Cert 3 y (fun z => z.pc = 0x203290 ∧ z.regs = y.regs ∧
      z.ram = memStore (unmark x.ram (v.toNat-1)) (blkAddr i j) 0#32) := by
  have base' := (h.keep 0 (by decide) (by decide)).trans base
  have idx' := (h.keep 2 (by decide) (by decide)).trans idx
  have addr : (y.regs[1] <<< 3) + 0x429300#64 = bitmapAddr ((v.toNat-1)/64) := by
    rw [h.rcx,bit_addr nz]
  have bb := bitmapAddr_bounds (w := (v.toNat-1)/64) (by omega)
  have kb := blkAddr_bounds hi hj
  have ib := inodeAddr_bounds hi
  apply AvoidCert.atPc h.pc
  jstep (mark _ _ ip2032b6 rfl unchanged) with [FsRecovery.Inode.andMem64,h.rsi,and_value,addr]
  · exact FsRecovery.Inode.bitmap (by omega)
  · exact Kernel.Proofs.Registry.PC.Journal.openStore (by omega) (by omega)
  jstep (mark _ _ ip2032be rfl unchanged) with [FsRecovery.Fork.storeImm32,base',idx',slot_addr]
  · exact FsRecovery.Inode.slot hi hj
  · exact Kernel.Proofs.Registry.PC.Journal.openStore (by omega) (by omega)
  refine AvoidCert.jump (mark _ _ ip2032c9 rfl unchanged) 0x203290 (by decide +kernel) (by decide) rfl ?_
  apply AvoidCert.done
  refine ⟨rfl,rfl,?_⟩
  rw [h.ram]
  rfl
registry_journal SlotModel.FsRun.Open.Truncate.leave

theorem _root_.Kernel.Proofs.Registry.PC.Journal.Checked.SlotModel.FsRun.Open.Truncate.finish
    {x y z : View} {i words : Nat} (hi : i < 256) (hw : words ≤ 0x40000)
    (ret : memLoad x.ram 0x123fec8 64 = 0x203ea9)
    (start : Enter x i y) (endLoop : Progress y words x.ram i 2048 z) :
    Kernel.Proofs.Registry.PC.Journal.Cert 3 z (Post x words i) := by
  have pc : z.pc = 0x2032cb := endLoop.pc
  have base := (endLoop.keep 0 (by decide) (by decide)).trans start.base
  have scan := endLoop.scan
  rw [start.ram] at scan
  have ib := inodeAddr_bounds hi
  have o8 : (inodeAddr i + 8#64).toNat = (inodeAddr i).toNat + 8 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  apply AvoidCert.atPc pc
  jstep (mark _ _ ip2032cb rfl unchanged) with [base,size_ea]
  · exact (FsRecovery.Inode.inode hi).sub 8 8 (by decide)
  · exact Kernel.Proofs.Registry.PC.Journal.openStore (by omega) (by omega)
  change Kernel.Proofs.Registry.PC.Journal.Cert 2 ⟨0x2032d6,z.regs,z.flags,zeroSize z.ram i⟩ _
  refine Kernel.Proofs.Registry.PC.Journal.Checked.SlotModel.FsRun.Open.Truncate.leave
    hi rfl ?_ ret ?_ (clear hi hw scan)
  · exact (endLoop.keep 4 (by decide) (by decide)).trans start.sp
  · exact (start.keep.mono (d := [0,1,2,4,5,6]) (by intro k hk; simp at hk ⊢; omega)).trans
      (endLoop.keep.mono (by intro k hk; simp at hk ⊢; omega))
end Kernel.Proofs.Direct.SlotModel.FsRun.Open.Truncate

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Open.Rollback
open X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.Ramfs (inodeAddr inodeAddr_bounds fieldAddr_toNat RamfsInv SecretInv)
open Direct.FsRecovery.Inode (links_ea)
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Registry.PC.Mx (mark unchanged)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

theorem _root_.Kernel.Proofs.Registry.PC.Journal.Checked.SlotModel.FsRun.Open.Rollback.call
    {x : View} {i : Nat} (hi : i < 256) (pc : x.pc = 0x203ed3) (sp : x.regs[4] = 0x123fed0)
    (base : x.regs[12] = BitVec.ofNat 64 (8296*i))
    (ino : x.regs[15].setWidth 32 = BitVec.ofNat 32 i) :
    Kernel.Proofs.Registry.PC.Journal.Cert 4 x (Called x i) := by
  have ib := inodeAddr_bounds hi
  have o28 : (inodeAddr i + 28#64).toNat = (inodeAddr i).toNat + 28 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  apply AvoidCert.atPc pc
  jstep (mark _ _ ip203ed3 rfl unchanged) with [base,links_ea]
  · exact (FsRecovery.Inode.inode hi).sub 28 4 (by decide)
  · exact Kernel.Proofs.Registry.PC.Journal.openStore (by omega) (by omega)
  jstep (mark _ _ ip203edf rfl unchanged) with [Direct.PrepCert.Form.move32X]
  jstep (mark _ _ ip203ee2 rfl unchanged) with []
  refine AvoidCert.call (mark _ _ ip203ee5 rfl unchanged) 0x2032e0 0x203eea
    (by decide) rfl (by decide) rfl ?_ ?_ ?_
  · direct_normalize
    slot_guard [sp]
  · direct_normalize
    simp only [sp]
    exact Kernel.Proofs.Registry.PC.Journal.above (by decide) (by decide)
  direct_normalize
  apply AvoidCert.done
  simp only [sp]
  exact ⟨rfl,by simp,by simp,by simp,by simpa using ino,rfl⟩
end Kernel.Proofs.Direct.SlotModel.FsRun.Open.Rollback

namespace Kernel.Proofs.Direct.SlotModel
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
registry_journal SlotModel.FsRun.Open.Mode.prepare
registry_journal SlotModel.FsRun.Open.Route.run
registry_journal SlotModel.FsRun.Open.Rollback.run
end Kernel.Proofs.Direct.SlotModel

namespace Kernel.Proofs.Registry.PC.PhysicalJournal
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
leaf_journal SlotModel.FsRun.Open.Mode.prepare
leaf_journal SlotModel.FsRun.Open.Route.run
end Kernel.Proofs.Registry.PC.PhysicalJournal

leaf_journal_in Kernel.Proofs.Registry.PC.ReapJournal SlotModel.FsRun.Open.Rollback.run
