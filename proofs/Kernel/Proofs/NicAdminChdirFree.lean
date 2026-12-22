import Kernel.Proofs.NicAdminChdirMode
import Kernel.Proofs.FsRecoveryInodeOutput

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.ProcessRun Kernel.Proofs.KernelObjects.Ramfs
open Direct.LoaderBoundary (AvoidCert Avoids)
open Kernel.Proofs.Direct.SlotModel.SysTransition.History (stamp sameMx)
open Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre (cmp_eq4 ne_none jne4 dil_byte test_z)
open Kernel.Proofs.Direct.FsRecovery.Inode
open Kernel.Proofs.KernelTables.RuntimeInode.Release
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option pp.structureInstances false

theorem protectedHigh {a : Addr} {n : Nat} {v : BitVec n}
    (lo : 0x222ae0 ≤ a.toNat) (hi : a.toNat + n/8 ≤ 0x62a9c6) :
    Direct.LoaderBoundary.Avoids SysTransition.History.Protected (Write.store a v).journal := by
  have h := SlotModel.LoaderBoundary.protectedStore (v := v)
    (by unfold Separate; (try simp only [BitVec.reduceToNat]); omega)
    (by unfold Separate; (try simp only [BitVec.reduceToNat]); omega)
    lo (by omega)
  refine ⟨h.1,?_⟩
  rintro p b mem (orig | files)
  · exact h.2 p b mem orig
  obtain ⟨j,hj,rfl,_⟩ := (BusMemory.entry_iff a p v b).mp mem
  have upper := (Registry.file_bounds files).2
  rw [addr_sum _ _ (by omega)] at upper
  omega

variable {x y : View} {m start : Ram} {i j words : Nat} {v : BitVec 32}

structure ChdirRead (x : View) (v : BitVec 32) (y : View) : Prop where
  pc : y.pc = if v = 0 then 0x204e00 else 0x204e17
  block : y.regs[1] = v.setWidth 64
  keep : KeepsRegs [1] x.regs y.regs
  ram : y.ram = x.ram

theorem chdirRead (hi : i < 256) (hj : j < 2048) (pc : x.pc = 0x204e0c)
    (base : x.regs[0] = BitVec.ofNat 64 (8296*i)) (idx : x.regs[6] = BitVec.ofNat 64 j) :
    SysTransition.History.Safe.Proof 3 x (ChdirRead x (inoBlk x.ram i j)) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204e0c rfl sameMx) with
    [Direct.Form.load32,base,idx,Direct.FsRecovery.Inode.slot_addr]
  · exact (SlotModel.FsRecovery.Inode.slot hi hj).mono fun _ => Workspace.input
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204e13 rfl sameMx) with
    [Direct.PrepMap.test32,zext32_low]
  refine AvoidCert.jcc (stamp _ _ SlotModel.ProcessRun.ip204e15 rfl sameMx) 0x204e00
    0x204e17 (by decide +kernel) rfl (by decide) rfl ?_
  all_goals try direct_normalize
  apply AvoidCert.done
  refine ⟨Direct.FsRecovery.Inode.branch32 _ _ _ _,?_,?_,rfl⟩
  · simp [inoBlk]
  · intro k hk free
    have ne : 1 ≠ k := fun e => free (by simp [e])
    simp [ne]

structure ChdirMasked (x : View) (v : BitVec 32) (y : View) : Prop where
  pc : y.pc = 0x204e26
  rcx : y.regs[1] = ((v - 1#32) >>> 6).setWidth 64
  rdi : y.regs[7] = clearMask ((v.toNat-1)%64)
  keep : KeepsRegs [1,7] x.regs y.regs
  ram : y.ram = x.ram

set_option maxHeartbeats 1800000 in
theorem chdirMask (nz : v ≠ 0) (pc : x.pc = 0x204e17) (block : x.regs[1] = v.setWidth 64) :
    SysTransition.History.Safe.Proof 4 x (ChdirMasked x v) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204e17 rfl sameMx) with
    [Direct.RandomRun.dec32,Direct.RandomRun.dec_value,block,zext32_low]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204e19 rfl sameMx) with [zext32_low]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204e20 rfl sameMx) with
    [Direct.FsRecovery.Inode.rolCL,Direct.FsRecovery.Inode.rol_value]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204e23 rfl sameMx) with
    [Direct.Form.shr32,Direct.Form.ShiftKind.fixed,Direct.Form.ShiftKind.result,
      Direct.Form.shr_bits,Direct.FsRecovery.Inode.shr_value,zext32_low]
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_,rfl⟩
  · simp
  · rw [← Direct.FsRecovery.Inode.mask_value nz]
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

def chdirHead (j : Nat) : Addr := if j = 2048 then 0x204e47 else 0x204e0c

theorem chdirAdvanceBranch (hj : j < 2048) :
    (if condHolds 4 (cmpSpec (Direct.bump (j+1)) 2048#64)
      then (0x204e47 : Addr) else 0x204e0c) = chdirHead (j+1) := by
  have aux (f : StatusFlags) :
      (if condHolds 4 f then (0x204e47 : Addr) else 0x204e0c) =
      (if condHolds 5 f then (0x204e0c : Addr) else 0x204e47) := by
    change (if f.ZF then _ else _) = (if !f.ZF then _ else _)
    cases f.ZF <;> rfl
  rw [aux]
  exact Direct.bump_branch (limit := 2048) _ hj (by decide) _ _

theorem chdirAdvance (hj : j < 2048) (pc : x.pc = 0x204e00)
    (idx : x.regs[6] = Direct.bump j) :
    SysTransition.History.Safe.Proof 3 x (fun y => y.pc = chdirHead (j+1) ∧
      y.regs[6] = Direct.bump (j+1) ∧ KeepsRegs [6] x.regs y.regs ∧ y.ram = x.ram) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204e00 rfl sameMx) with
    [idx,Direct.bump_next]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204e03 rfl sameMx) with
    [Direct.bump_next]
  refine AvoidCert.jcc (stamp _ _ SlotModel.ProcessRun.ip204e0a rfl sameMx) 0x204e47
    0x204e0c (by decide +kernel) rfl (by decide) rfl ?_
  all_goals try direct_normalize
  apply AvoidCert.done
  refine ⟨chdirAdvanceBranch hj,?_,?_,rfl⟩
  · simp
  · intro k hk free
    have ne : 6 ≠ k := fun e => free (by simp [e])
    simp [ne]

structure ChdirNext (x : View) (words : Nat) (m : Ram) (i j : Nat) (start : Ram) (y : View) :
    Prop where
  pc : y.pc = 0x204e00
  keep : KeepsRegs [1,7] x.regs y.regs
  scan : KernelTables.RuntimeInode.Release.Scan words m i (j+1) start y.ram

structure ChdirProgress (x : View) (words : Nat) (m : Ram) (i j : Nat) (y : View) : Prop where
  pc : y.pc = chdirHead j
  idx : y.regs[6] = BitVec.ofNat 64 j
  keep : KeepsRegs [1,6,7] x.regs y.regs
  scan : KernelTables.RuntimeInode.Release.Scan words m i j x.ram y.ram

end Kernel.Proofs.Direct.SlotModel.ProcessRun
