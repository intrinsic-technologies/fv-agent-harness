import Kernel.Proofs.WordCompareOpenTruncSites

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Open.Truncate
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.Ramfs Kernel.Proofs.KernelTables.RuntimeInode.Release
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 380000

open Direct.FsRecovery.Inode (slot_addr branch32 rol_value shr_value and_value mask_value bit_addr)
variable {x : View} {i j : Nat} {v : BitVec 32}

structure Read (x : View) (v : BitVec 32) (y : View) : Prop where
  pc : y.pc = if v = 0 then 0x203290 else 0x2032a7
  block : y.regs[1] = v.setWidth 64
  keep : KeepsRegs [1] x.regs y.regs
  ram : y.ram = x.ram

theorem read (hi : i < 256) (hj : j < 2048) (pc : x.pc = 0x20329c)
    (base : x.regs[0] = BitVec.ofNat 64 (8296*i)) (idx : x.regs[2] = BitVec.ofNat 64 j) :
    Cert 3 x (Read x (inoBlk x.ram i j)) := by
  apply Cert.atPc pc
  slot_step ip20329c with [Direct.Form.load32, base, idx, slot_addr]
  · exact (FsRecovery.Inode.slot hi hj).mono fun _ => Workspace.input
  slot_step ip2032a3 with [Direct.PrepMap.test32, zext32_low]
  refine Cert.jcc ip2032a5 0x203290 0x2032a7 (by decide +kernel) (by decide) (by decide) rfl ?_
  all_goals try direct_normalize
  apply Cert.done
  refine ⟨branch32 _ _ _ _,?_,?_,rfl⟩
  · simp [inoBlk]
  · intro k hk free
    have ne : 1 ≠ k := fun e => free (by simp [e])
    simp [ne]

structure Masked (x : View) (v : BitVec 32) (y : View) : Prop where
  pc : y.pc = 0x2032b6
  rcx : y.regs[1] = ((v - 1#32) >>> 6).setWidth 64
  rsi : y.regs[6] = clearMask ((v.toNat-1)%64)
  keep : KeepsRegs [1,6] x.regs y.regs
  ram : y.ram = x.ram

theorem mask (nz : v ≠ 0) (pc : x.pc = 0x2032a7) (block : x.regs[1] = v.setWidth 64) :
    Cert 4 x (Masked x v) := by
  apply Cert.atPc pc
  slot_step ip2032a7 with [Direct.RandomRun.dec32,Direct.RandomRun.dec_value,block,zext32_low]
  slot_step ip2032a9 with [zext32_low]
  slot_step ip2032b0 with [Direct.FsRecovery.Inode.rolCL,rol_value]
  slot_step ip2032b3 with [Direct.FsRecovery.Inode.shr32,shr_value,zext32_low]
  apply Cert.done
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
    (base : x.regs[0] = BitVec.ofNat 64 (8296*i)) (idx : x.regs[2] = BitVec.ofNat 64 j) :
    Cert 3 y (fun z => z.pc = 0x203290 ∧ z.regs = y.regs ∧
      z.ram = memStore (unmark x.ram (v.toNat-1)) (blkAddr i j) 0#32) := by
  have base' := (h.keep 0 (by decide) (by decide)).trans base
  have idx' := (h.keep 2 (by decide) (by decide)).trans idx
  have addr : (y.regs[1] <<< 3) + 0x429300#64 = bitmapAddr ((v.toNat-1)/64) := by
    rw [h.rcx,bit_addr nz]
  apply Cert.atPc h.pc
  slot_step ip2032b6 with [FsRecovery.Inode.andMem64,h.rsi,and_value,addr]
  · exact FsRecovery.Inode.bitmap (by omega)
  slot_step ip2032be with [FsRecovery.Fork.storeImm32,base',idx',slot_addr]
  · exact FsRecovery.Inode.slot hi hj
  refine Cert.jump ip2032c9 0x203290 (by decide +kernel) (by decide) rfl ?_
  apply Cert.done
  refine ⟨rfl,rfl,?_⟩
  rw [h.ram]
  rfl

def head (j : Nat) : Addr := if j = 2048 then 0x2032cb else 0x20329c

theorem advance_branch (hj : j < 2048) :
    (if condHolds 4 (cmpSpec (Direct.bump (j+1)) 2048#64)
      then (0x2032cb : Addr) else 0x20329c) = head (j+1) := by
  have aux (f : StatusFlags) :
      (if condHolds 4 f then (0x2032cb : Addr) else 0x20329c) =
      (if condHolds 5 f then (0x20329c : Addr) else 0x2032cb) := by
    change (if f.ZF then _ else _) = (if !f.ZF then _ else _)
    cases f.ZF <;> rfl
  rw [aux]
  exact bump_branch (limit := 2048) _ hj (by decide) _ _

theorem advance (hj : j < 2048) (pc : x.pc = 0x203290)
    (idx : x.regs[2] = Direct.bump j) :
    Cert 3 x (fun y => y.pc = head (j+1) ∧ y.regs[2] = Direct.bump (j+1) ∧
      KeepsRegs [2] x.regs y.regs ∧ y.ram = x.ram) := by
  apply Cert.atPc pc
  slot_step ip203290 with [idx,bump_next]
  slot_step ip203293 with [bump_next]
  refine Cert.jcc ip20329a 0x2032cb 0x20329c (by decide) rfl (by decide) rfl ?_
  all_goals try direct_normalize
  apply Cert.done
  refine ⟨advance_branch hj,?_,?_,rfl⟩
  · simp
  · intro k hk free
    have ne : 2 ≠ k := fun e => free (by simp [e])
    simp [ne]

end Kernel.Proofs.Direct.SlotModel.FsRun.Open.Truncate
