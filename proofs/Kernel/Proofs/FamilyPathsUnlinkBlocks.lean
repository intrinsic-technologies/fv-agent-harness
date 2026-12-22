import Kernel.Proofs.FamilyPathsUnlinkSites
import Kernel.Proofs.RunGuardPhysicalReleaseJournal

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove.Unlink
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.Ramfs Kernel.Proofs.KernelTables.RuntimeInode.Release
open Kernel.Proofs.Registry.PC
open Kernel.Proofs.Registry.PC.Avoid (markOther)
open Kernel.Proofs.Registry.PC.Mx (unchanged)
open Direct.LoaderBoundary (AvoidCert)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 380000

open Direct.FsRecovery.Inode (slot_addr branch32 rol_value shr_value and_value mask_value bit_addr)
variable {x : View} {i j : Nat} {v : BitVec 32}

structure Read (x : View) (v : BitVec 32) (y : View) : Prop where
  pc : y.pc = if v = 0 then 0x204a37 else 0x204a4e
  block : y.regs[1] = v.setWidth 64
  keep : KeepsRegs [1] x.regs y.regs
  ram : y.ram = x.ram

theorem read (hi : i < 256) (hj : j < 2048) (pc : x.pc = 0x204a43)
    (base : x.regs[2] = BitVec.ofNat 64 (8296*i)) (idx : x.regs[7] = BitVec.ofNat 64 j) :
    PhysicalJournal.Cert 3 x (Read x (inoBlk x.ram i j)) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (markOther _ _ ip204a43 rfl unchanged rfl) with [Direct.Form.load32, base, idx, slot_addr]
  · exact (FsRecovery.Inode.slot hi hj).mono fun _ => Workspace.input
  slot_avoid_step (markOther _ _ ip204a4a rfl unchanged rfl) with [Direct.PrepMap.test32, zext32_low]
  refine AvoidCert.jcc (markOther _ _ ip204a4c rfl unchanged rfl) 0x204a37 0x204a4e (by decide +kernel) (by decide) (by decide) rfl ?_
  all_goals try direct_normalize
  apply AvoidCert.done
  refine ⟨branch32 _ _ _ _,?_,?_,rfl⟩
  · simp [inoBlk]
  · intro k hk free
    have ne : 1 ≠ k := fun e => free (by simp [e])
    simp [ne]

structure Masked (x : View) (v : BitVec 32) (y : View) : Prop where
  pc : y.pc = 0x204a5d
  rcx : y.regs[1] = ((v - 1#32) >>> 6).setWidth 64
  r8 : y.regs[8] = clearMask ((v.toNat-1)%64)
  keep : KeepsRegs [1,8] x.regs y.regs
  ram : y.ram = x.ram

theorem mask (nz : v ≠ 0) (pc : x.pc = 0x204a4e) (block : x.regs[1] = v.setWidth 64) :
    PhysicalJournal.Cert 4 x (Masked x v) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (markOther _ _ ip204a4e rfl unchanged rfl) with [Direct.RandomRun.dec32,Direct.RandomRun.dec_value,block,zext32_low]
  slot_avoid_step (markOther _ _ ip204a50 rfl unchanged rfl) with [zext32_low]
  slot_avoid_step (markOther _ _ ip204a57 rfl unchanged rfl) with [Direct.FsRecovery.Inode.rolCL,rol_value]
  slot_avoid_step (markOther _ _ ip204a5a rfl unchanged rfl) with [Direct.FsRecovery.Inode.shr32,shr_value,zext32_low]
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_,rfl⟩
  · simp
  · rw [← mask_value nz]
    have trim : (4294967295 + v.toNat) % 4294967296 % 18446744073709551616 =
        (4294967295 + v.toNat) % 4294967296 :=
      Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))
    simp [shiftCount,trim]
    have mod64 : (4294967295 + v.toNat) % 4294967296 % 64 =
        (4294967295 + v.toNat) % 64 := by omega
    unfold BitVec.rotateLeft
    rw [mod64]
  · intro k hk free
    simp at free
    simp (disch := omega)

theorem erase {y : View} (hi : i < 256) (hj : j < 2048)
    (nz : v ≠ 0) (bound : v.toNat ≤ 64*0x40000) (h : Masked x v y)
    (base : x.regs[2] = BitVec.ofNat 64 (8296*i)) (idx : x.regs[7] = BitVec.ofNat 64 j) :
    PhysicalJournal.Cert 3 y (fun z => z.pc = 0x204a37 ∧ z.regs = y.regs ∧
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
  · exact ReapJournal.inodeStore (by omega) (by omega) (by omega)
  slot_avoid_step (markOther _ _ ip204a65 rfl unchanged rfl) with [FsRecovery.Fork.storeImm32,base',idx',slot_addr]
  · exact FsRecovery.Inode.slot hi hj
  · exact ReapJournal.inodeStore (by omega) (by omega) (by omega)
  refine AvoidCert.jump (markOther _ _ ip204a70 rfl unchanged rfl) 0x204a37 (by decide +kernel) (by decide) rfl ?_
  apply AvoidCert.done
  refine ⟨rfl,rfl,?_⟩
  rw [h.ram]
  rfl

def head (j : Nat) : Addr := if j = 2048 then 0x204a7e else 0x204a43

theorem advance_branch (hj : j < 2048) :
    (if condHolds 4 (cmpSpec (Direct.bump (j+1)) 2048#64)
      then (0x204a7e : Addr) else 0x204a43) = head (j+1) := by
  have aux (f : StatusFlags) :
      (if condHolds 4 f then (0x204a7e : Addr) else 0x204a43) =
      (if condHolds 5 f then (0x204a43 : Addr) else 0x204a7e) := by
    change (if f.ZF then _ else _) = (if !f.ZF then _ else _)
    cases f.ZF <;> rfl
  rw [aux]
  exact bump_branch (limit := 2048) _ hj (by decide) _ _

theorem advance (hj : j < 2048) (pc : x.pc = 0x204a37)
    (idx : x.regs[7] = Direct.bump j) :
    PhysicalJournal.Cert 3 x (fun y => y.pc = head (j+1) ∧ y.regs[7] = Direct.bump (j+1) ∧
      KeepsRegs [7] x.regs y.regs ∧ y.ram = x.ram) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (markOther _ _ ip204a37 rfl unchanged rfl) with [idx,bump_next]
  slot_avoid_step (markOther _ _ ip204a3a rfl unchanged rfl) with [bump_next]
  refine AvoidCert.jcc (markOther _ _ ip204a41 rfl unchanged rfl) 0x204a7e 0x204a43 (by decide) rfl (by decide) rfl ?_
  all_goals try direct_normalize
  apply AvoidCert.done
  refine ⟨advance_branch hj,?_,?_,rfl⟩
  · simp
  · intro k hk free
    have ne : 7 ≠ k := fun e => free (by simp [e])
    simp [ne]

end Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove.Unlink
