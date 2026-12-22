import Kernel.Proofs.FsRecoveryInodeSites
import Kernel.Proofs.KernelTables.RuntimeInodeReleaseBits
import Kernel.Proofs.Loop

namespace Kernel.Proofs.Direct.FsRecovery.Inode
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.Ramfs Kernel.Proofs.KernelTables.RuntimeInode.Release
open scoped X86.Runtime.Syntax X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

variable {x : View} {i j : Nat} {v : BitVec 32}

theorem slot_addr (i j : Nat) :
    BitVec.ofNat 64 (8296*i) + (BitVec.ofNat 64 j <<< 2) + 0x222b48#64 = blkAddr i j :=
  blk_addr i j

theorem slot (hi : i < 256) (hj : j < 2048) : Inside Workspace (blkAddr i j) 4 := by
  have := blkAddr_bounds hi hj
  have := inodeAddr_bounds hi
  exact ⟨by omega,by omega,fun _ _ _ => .inl (by omega)⟩

theorem bitmap (hj : j < 0x40000) : Inside Workspace (bitmapAddr j) 8 := by
  have := bitmapAddr_bounds hj
  exact ⟨by omega,by omega,fun _ _ _ => .inl (by omega)⟩

theorem branch32 (af : Bool) (v : BitVec 32) (yes no : Addr) :
    (if condHolds 4 (testSpec af v v) then yes else no) = if v = 0 then yes else no := by
  change (if v &&& v == 0 then yes else no) = _
  simp [BitVec.and_self]

structure Read (x : View) (v : BitVec 32) (y : View) : Prop where
  pc : y.pc = if v = 0 then 0x203320 else 0x203337
  block : y.regs[1] = v.setWidth 64
  keep : KeepsRegs [1] x.regs y.regs
  ram : y.ram = x.ram

theorem read (hi : i < 256) (hj : j < 2048) (pc : x.pc = 0x20332c)
    (base : x.regs[0] = BitVec.ofNat 64 (8296*i)) (idx : x.regs[6] = BitVec.ofNat 64 j) :
    Cert 3 x (Read x (inoBlk x.ram i j)) := by
  apply Cert.atPc pc
  reg_step ip20332c with [Form.load32, base, idx, slot_addr]
  · exact (slot hi hj).mono fun _ => .inl
  reg_step ip203333 with [PrepMap.test32, zext32_low]
  direct_jcc ip203335 to 0x203320 else 0x203337
  apply Cert.done
  refine ⟨branch32 _ _ _ _,?_,?_,rfl⟩
  · simp [inoBlk]
  · intro k hk free
    have ne : 1 ≠ k := fun e => free (by simp [e])
    simp [ne]

theorem rol_value (old : StatusFlags) (ofl : Bool) (c : Nat) (x : Addr) :
    (rolSpec old ofl c x).1 = x.rotateLeft c := rfl

theorem shr_value (old : StatusFlags) (ofl af : Bool) (c : Nat) (x : BitVec 32) :
    (shrSpec old ofl af c x).1 = x >>> c := rfl

theorem and_value (af : Bool) (x y : Addr) : (andSpec af x y).1 = x &&& y := rfl

theorem mask_value (nz : v ≠ 0) :
    BitVec.rotateLeft 0xfffffffffffffffe#64 (shiftCount 64 ((v - 1#32).setWidth 8)) =
      clearMask ((v.toNat-1)%64) := by
  change BitVec.rotateLeft _ (shiftCount 64 ((v - 1).setWidth 8)) = _
  rw [shiftCount_blk nz]
  rfl

theorem bit_addr (nz : v ≠ 0) :
    (((v - 1#32) >>> 6).setWidth 64 <<< 3) + 0x429300#64 =
      bitmapAddr ((v.toNat - 1)/64) := bitmap_addr nz

structure Masked (x : View) (v : BitVec 32) (y : View) : Prop where
  pc : y.pc = 0x203346
  rcx : y.regs[1] = ((v - 1#32) >>> 6).setWidth 64
  rdi : y.regs[7] = clearMask ((v.toNat-1)%64)
  keep : KeepsRegs [1,7] x.regs y.regs
  ram : y.ram = x.ram

theorem mask (nz : v ≠ 0) (pc : x.pc = 0x203337) (block : x.regs[1] = v.setWidth 64) :
    Cert 4 x (Masked x v) := by
  apply Cert.atPc pc
  reg_step ip203337 with [RandomRun.dec32,RandomRun.dec_value,block,zext32_low]
  reg_step ip203339 with [zext32_low]
  reg_step ip203340 with [rolCL,rol_value]
  reg_step ip203343 with [shr32,shr_value,zext32_low]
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
    (base : x.regs[0] = BitVec.ofNat 64 (8296*i)) (idx : x.regs[6] = BitVec.ofNat 64 j) :
    Cert 3 y (fun z => z.pc = 0x203320 ∧ z.regs = y.regs ∧
      z.ram = memStore (unmark x.ram (v.toNat-1)) (blkAddr i j) 0#32) := by
  have base' := (h.keep 0 (by decide) (by decide)).trans base
  have idx' := (h.keep 6 (by decide) (by decide)).trans idx
  have addr : (y.regs[1] <<< 3) + 0x429300#64 = bitmapAddr ((v.toNat-1)/64) := by
    rw [h.rcx,bit_addr nz]
  apply Cert.atPc h.pc
  reg_step ip203346 with [andMem64,h.rdi,and_value,addr]
  · exact bitmap (by omega)
  reg_step ip20334e with [Fork.storeImm32,base',idx',slot_addr]
  · exact slot hi hj
  direct_jump ip203359 to 0x203320
  apply Cert.done
  refine ⟨rfl,rfl,?_⟩
  rw [h.ram]
  rfl

def head (j : Nat) : Addr := if j = 2048 then 0x20335b else 0x20332c

theorem advance_branch (hj : j < 2048) :
    (if condHolds 4 (cmpSpec (Direct.bump (j+1)) 2048#64)
      then (0x20335b : Addr) else 0x20332c) = head (j+1) := by
  have aux (f : StatusFlags) :
      (if condHolds 4 f then (0x20335b : Addr) else 0x20332c) =
      (if condHolds 5 f then (0x20332c : Addr) else 0x20335b) := by
    change (if f.ZF then _ else _) = (if !f.ZF then _ else _)
    cases f.ZF <;> rfl
  rw [aux]
  exact bump_branch (limit := 2048) _ hj (by decide) _ _

theorem advance (hj : j < 2048) (pc : x.pc = 0x203320)
    (idx : x.regs[6] = Direct.bump j) :
    Cert 3 x (fun y => y.pc = head (j+1) ∧ y.regs[6] = Direct.bump (j+1) ∧
      KeepsRegs [6] x.regs y.regs ∧ y.ram = x.ram) := by
  apply Cert.atPc pc
  reg_step ip203320 with [idx,bump_next]
  reg_step ip203323 with [bump_next]
  direct_jcc ip20332a to 0x20335b else 0x20332c
  apply Cert.done
  refine ⟨advance_branch hj,?_,?_,rfl⟩
  · simp
  · intro k hk free
    have ne : 6 ≠ k := fun e => free (by simp [e])
    simp [ne]

end Kernel.Proofs.Direct.FsRecovery.Inode
