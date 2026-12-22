import Kernel.Proofs.FsRecoveryForkBlocks
import Kernel.Proofs.FsRecoveryForms
import Kernel.Proofs.FsRecoveryTest
import Kernel.Proofs.FsRecoveryForkWrites

namespace Kernel.Proofs.Direct.FsRecovery.Fork
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees.Transport
open scoped X86.Runtime.Syntax X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

local notation "lm" => KernelLinkMap.pinned
variable {x : View} {p c : Fin 16} {d : Fin 32}

theorem slot_addr (p : Fin 16) (d : Fin 32) :
    proc lm p + (BitVec.ofNat 64 d.val <<< 2) + 0x308#64 = fdAddr lm p d :=
  (descriptor_addr p d).symm

theorem flag_addr (p : Fin 16) (d : Fin 32) :
    proc lm p + (BitVec.ofNat 64 d.val <<< 2) + 0x30a#64 = fdAddr lm p d + 2#64 := by
  rw [descriptor_addr, BitVec.add_assoc (proc lm p + _)]
  rfl

theorem flag_branch (af : Bool) (v : BitVec 8) :
    (if condHolds 5 (testSpec af v 2) then (0x208630 : Addr) else 0x20864e) =
      if v &&& 2 = 0 then 0x20864e else 0x208630 := by
  change (if !(v &&& 2 == 0) then _ else _) = _
  simp

theorem select (pc : x.pc = 0x208644) (index : x.regs[0] = BitVec.ofNat 64 d.val)
    (src : x.regs[6] = proc lm p) :
    Cert 2 x (fun y =>
      y.pc = (if (entry x.ram p d).extractLsb' 16 8 &&& 2 = 0 then 0x20864e else 0x208630) ∧
      y.regs = x.regs ∧ y.ram = x.ram) := by
  apply Cert.atPc pc
  reg_step Form16.ip208644 with [Form16.test8,src,index,flag_addr]
  · exact ((slot p d).sub 2 1 (by decide)).mono fun _ => .inl
  direct_jcc ip20864c to 0x208630 else 0x20864e
  apply Cert.done
  refine ⟨?_,rfl,rfl⟩
  rw [entry_flag]
  exact flag_branch _ _

theorem clear (pc : x.pc = 0x208630) (index : x.regs[0] = BitVec.ofNat 64 d.val)
    (dst : x.regs[7] = proc lm c) :
    Cert 1 x (fun y => y.pc = 0x20863b ∧ y.regs = x.regs ∧
      y.ram = memStore x.ram (fdAddr lm c d) 0#32) := by
  apply Cert.atPc pc
  reg_step ip208630 with [storeImm32,dst,index,slot_addr]
  · exact slot c d
  apply Cert.done
  exact ⟨rfl,rfl,rfl⟩

theorem load_number (m : Ram) (i : Fin 16) (f : Fin 32) :
    (memLoad m (fdAddr lm i f) 16).setWidth 64 =
      BitVec.ofNat 64 (number (entry m i f)) := by
  rw [(descriptor_reads m i f).1, entry_number]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth,BitVec.toNat_ofNat]
  rfl

theorem number_branch (af : Bool) (v : BitVec 32) :
    (if condHolds 4 (testSpec af (BitVec.ofNat 64 (number v)) (BitVec.ofNat 64 (number v)))
      then (0x20863b : Addr) else 0x208669) =
      if number v = 0 then 0x20863b else 0x208669 := by
  have small : number v < 2^64 := by
    unfold number
    have := (v.extractLsb' 0 16).isLt
    omega
  have zero : BitVec.ofNat 64 (number v) = 0 ↔ number v = 0 := by
    rw [addr_eq,addr_nat small]
    rfl
  simp only [Form.test_equal, beq_iff_eq, zero]

structure LookedUp (x : View) (v : BitVec 32) (y : View) : Prop where
  pc : y.pc = if number v = 0 then 0x20863b else 0x208669
  rcx : y.regs[1] = BitVec.ofNat 64 (number v)
  regs : KeepsRegs [1] x.regs y.regs
  ram : y.ram = x.ram

theorem lookup (pc : x.pc = 0x20865c) (index : x.regs[0] = BitVec.ofNat 64 d.val)
    (src : x.regs[6] = proc lm p) :
    Cert 3 x (LookedUp x (entry x.ram p d)) := by
  have read : Inside Inputs (fdAddr lm p d) 2 := by
    have sub := (slot p d).sub 0 2 (by decide)
    rw [show fdAddr lm p d + BitVec.ofNat 64 0 = fdAddr lm p d from BitVec.add_zero _] at sub
    exact sub.mono fun _ => .inl
  apply Cert.atPc pc
  reg_step Form16.ip20865c with [Form16.read16,Form16.halfword,src,index,slot_addr,load_number]
  · exact read
  refine Cert.issue ip208664 rfl trivial (fun _ => ?_)
  simp [Form.test64,Form.flagOp,Effect.apply,Write.ram,View.reg,rmReg,srcReg,gprNumber,modrmRm,modrmReg,rexB,rexR]
  direct_jcc ip208667 to 0x20863b else 0x208669
  apply Cert.done
  refine ⟨number_branch _ _, ?_, ?_, rfl⟩
  · simp
  · intro j hj free
    have ne : 1 ≠ j := fun h => free (by simp [h])
    simp [ne]

theorem ref_addr (j : Nat) :
    (BitVec.ofNat 64 (3*j) <<< 3) + 0x211d60#64 = openFileAddr lm j := by
  rw [show BitVec.ofNat 64 (3*j) <<< 3 = BitVec.ofNat 64 (8*(3*j)) from scaled _,
    show 8 * (3*j) = 24*j by omega, BitVec.add_comm]
  change BitVec.ofNat 64 0x211d60 + BitVec.ofNat 64 (24*j) = _
  rw [← BitVec.ofNat_add]
  rfl

theorem ref_slot (j : Nat) (hj : j < 128) : Inside Workspace (openFileAddr lm j) 4 := by
  unfold Inside
  rw [reference_nat hj]
  exact ⟨by omega, by omega, fun _ _ _ => .inl (by omega)⟩

theorem increment {j : Nat} (hj : j < 128) (pc : x.pc = 0x20866f)
    (rcx : x.regs[1] = BitVec.ofNat 64 (3*j)) :
    Cert 2 x (fun y => y.pc = 0x20863b ∧ y.regs = x.regs ∧ y.ram = bump x.ram (j+1)) := by
  apply Cert.atPc pc
  reg_step ip20866f with [incMem32,rcx,ref_addr]
  · exact ref_slot j hj
  direct_jump ip208676 to 0x20863b
  apply Cert.done
  refine ⟨rfl,rfl,?_⟩
  simp [bump]

end Kernel.Proofs.Direct.FsRecovery.Fork
