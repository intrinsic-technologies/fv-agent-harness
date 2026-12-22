import Kernel.Proofs.ProcessRunKillScanSites
import Kernel.Proofs.ProcessRunKillEarly
import Kernel.Proofs.FamilyWait4Body
import Kernel.Proofs.FamilyFilesFstatBad

namespace Kernel.Proofs.Direct.SlotModel.ProcessKill
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees
open Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Direct.SlotModel.SysTransition.History (stamp sameMx)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

def scanRow (k : Nat) : Addr := BitVec.ofNat 64 (912 * k)

def stateAt (m : Ram) (k : Nat) : BitVec 32 := memLoad m (scanRow k + 0x20d4c0) 32
def pidAt (m : Ram) (k : Nat) : BitVec 32 := memLoad m (scanRow k + 0x20d4c4) 32
def parentAt (m : Ram) (k : Nat) : BitVec 32 := memLoad m (scanRow k + 0x20d4c8) 32

theorem row_word (k off : Nat) :
    scanRow k + BitVec.ofNat 64 (0x20d4c0 + off) = FamilyWait4.slot k + BitVec.ofNat 64 off := by
  apply BitVec.eq_of_toNat_eq
  simp [scanRow,FamilyWait4.slot,BitVec.toNat_add] <;> omega

theorem state_input {k : Nat} (hk : k < 16) : Inside Direct.Inputs (scanRow k + 0x20d4c0) 4 := by
  have h := FamilyWait4.slot_input (off := 0) (n := 4) hk (by omega)
  rw [← row_word k 0] at h
  exact h

theorem pid_input {k : Nat} (hk : k < 16) : Inside Direct.Inputs (scanRow k + 0x20d4c4) 4 := by
  have h := FamilyWait4.slot_input (off := 4) (n := 4) hk (by omega)
  rw [← row_word k 4] at h
  exact h

theorem parent_input {k : Nat} (hk : k < 16) : Inside Direct.Inputs (scanRow k + 0x20d4c8) 4 := by
  have h := FamilyWait4.slot_input (off := 8) (n := 4) hk (by omega)
  rw [← row_word k 8] at h
  exact h

theorem testZ {n : Nat} (af : Bool) (v : BitVec n) : condHolds 4#4 (testSpec af v v) = (v == 0) := by
  change (v &&& v == 0) = _
  rw [BitVec.and_self]

theorem cmpZ {n : Nat} (v w : BitVec n) : condHolds 4#4 (cmpSpec v w) = (v == w) := by
  change (v - w == 0) = _
  by_cases e : v = w
  · subst e
    simp
  · rw [beq_eq_false_iff_ne.mpr e]
    apply beq_eq_false_iff_ne.mpr
    intro sub
    apply e
    simpa using BitVec.sub_eq_iff_eq_add.mp sub

theorem cmpNZ {n : Nat} (v w : BitVec n) : condHolds 5#4 (cmpSpec v w) = !(v == w) := by
  change (!(v - w == 0)) = _
  rw [← cmpZ v w]
  rfl

theorem ite_test {α : Type} {n : Nat} (af : Bool) (v : BitVec n) (a b : α) :
    (if condHolds 4#4 (testSpec af v v) = true then a else b) = if v = 0 then a else b := by
  rw [testZ]
  by_cases e : v = 0 <;> simp [e]

theorem ite_eq {α : Type} {n : Nat} (v w : BitVec n) (a b : α) :
    (if condHolds 4#4 (cmpSpec v w) = true then a else b) = if v = w then a else b := by
  rw [cmpZ]
  by_cases e : v = w <;> simp [e]

theorem ite_ne {α : Type} {n : Nat} (v w : BitVec n) (a b : α) :
    (if condHolds 5#4 (cmpSpec v w) = true then a else b) = if v = w then b else a := by
  rw [cmpNZ]
  by_cases e : v = w <;> simp [e]

variable {y : View} {k : Nat}

theorem stateTest (hk : k < 16) (pc : y.pc = 0x201dc0) (r13 : y.regs[13] = scanRow k) :
    SysTransition.History.Safe.Proof 4 y (fun z =>
      z.pc = (if stateAt y.ram k = 0 then 0x201e20 else 0x201dcd) ∧
      z.regs[1].setWidth 8 = 1 ∧ z.regs[2] = (stateAt y.ram k).setWidth 64 ∧
      KeepsRegs [1,2] y.regs z.regs ∧ z.ram = y.ram) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (stamp _ _ SlotModel.ProcessKill.ip201dc0 rfl sameMx) with
    [r13,Direct.Form.load32X,Direct.Form.zeroLoad]
  · first
      | exact state_input hk
      | simpa [r13] using state_input hk
  slot_avoid_step (stamp _ _ SlotModel.ProcessKill.ip201dc7 rfl sameMx) with
    [PrepCert.Form.immByte,PrepParams.byteWrite]
  slot_avoid_step (stamp _ _ SlotModel.ProcessKill.ip201dc9 rfl sameMx) with
    [Direct.PrepMap.test32]
  refine AvoidCert.jcc (stamp _ _ SlotModel.ProcessKill.ip201dcb rfl sameMx) 0x201e20 0x201dcd
    (by decide +kernel) rfl (by decide) rfl ?_
  apply AvoidCert.done
  refine ⟨?_,?_,?_,?_,rfl⟩
  · try simp only [StatusFlags.ofRFLAGS_store]
    exact ite_test _ _ _ _
  · first | (simp; done) | (simp [PrepParams.low_byte]; done)
  · unfold stateAt
    first | (simp; done) | (simp [FamilyWait4.narrow]; done)
  · intro t ht keep
    simp at keep
    simp [Ne.symm keep.1,Ne.symm keep.2]

theorem pidTest (hk : k < 16) (pc : y.pc = 0x201dcd) (r13 : y.regs[13] = scanRow k) :
    SysTransition.History.Safe.Proof 2 y (fun z =>
      z.pc = (if pidAt y.ram k = y.regs[15].setWidth 32 then 0x201dd6 else 0x201e20) ∧
      z.regs = y.regs ∧ z.ram = y.ram) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (stamp _ _ SlotModel.DwordCompare.ip201dcd rfl sameMx) with
    [r13,Direct.DwordCompare.memRegX,Direct.DwordCompare.loadFlags]
  · first
      | exact pid_input hk
      | simpa [r13] using pid_input hk
  refine AvoidCert.jcc (stamp _ _ SlotModel.ProcessKill.ip201dd4 rfl sameMx) 0x201e20 0x201dd6
    (by decide +kernel) rfl (by decide) rfl ?_
  apply AvoidCert.done
  refine ⟨?_,rfl,rfl⟩
  try simp only [StatusFlags.ofRFLAGS_store]
  exact ite_ne _ _ _ _

theorem scanAdvance (hk : k < 16) (pc : y.pc = 0x201e20) (cl : y.regs[1].setWidth 8 = 1)
    (r13 : y.regs[13] = scanRow k) :
    SysTransition.History.Safe.Proof 5 y (fun z =>
      z.pc = (if k = 15 then 0x201e34 else 0x201dc0) ∧ z.regs[13] = scanRow (k+1) ∧
      KeepsRegs [13] y.regs z.regs ∧ z.ram = y.ram) := by
  have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨
      k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
  · apply AvoidCert.atPc pc
    slot_avoid_step (stamp _ _ SlotModel.ProcessKill.ip201e20 rfl sameMx) with
      [Direct.Form.test8,Direct.Form.legacyByte,FsRun.FamilyFiles.byte_one]
    refine AvoidCert.jcc (stamp _ _ SlotModel.ProcessKill.ip201e22 rfl sameMx) 0x201e36 0x201e24
      (by decide +kernel) rfl (by decide) rfl ?_
    try simp only [StatusFlags.ofRFLAGS_store]
    split
    · next hc => exact absurd ((testZ _ _).symm.trans hc) (by simp [cl])
    slot_avoid_step (stamp _ _ SlotModel.ProcessKill.ip201e24 rfl sameMx) with [r13,scanRow]
    slot_avoid_step (stamp _ _ SlotModel.ProcessKill.ip201e2b rfl sameMx) with [r13,scanRow]
    refine AvoidCert.jcc (stamp _ _ SlotModel.ProcessKill.ip201e32 rfl sameMx) 0x201dc0 0x201e34
      (by decide +kernel) rfl (by decide) rfl ?_
    apply AvoidCert.done
    refine ⟨?_,?_,?_,rfl⟩
    all_goals first
      | (simp; done)
      | (simp; decide)
      | (unfold scanRow; simp; done)
      | (unfold scanRow; simp; decide)
      | (intro t ht keep
         simp at keep
         simp [Ne.symm keep])

theorem parentTest (hk : k < 16) {p : Addr} (pc : y.pc = 0x201dd6) (r13 : y.regs[13] = scanRow k)
    (r12 : y.regs[12] = p) (caller : Inside Direct.Inputs (p + 0x2b4) 4) :
    SysTransition.History.Safe.Proof 3 y (fun z =>
      z.pc = (if parentAt y.ram k = memLoad y.ram (p + 0x2b4) 32 then 0x201de7 else 0x201e0f) ∧
      KeepsRegs [0] y.regs z.regs ∧ z.ram = y.ram) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (stamp _ _ SlotModel.ProcessKill.ip201dd6 rfl sameMx) with
    [r13,Direct.Form.load32X,Direct.Form.zeroLoad]
  · first
      | exact parent_input hk
      | simpa [r13] using parent_input hk
  slot_avoid_step (stamp _ _ SlotModel.DwordCompare.ip201ddd rfl sameMx) with
    [r12,Direct.DwordCompare.regMemX,Direct.DwordCompare.loadFlags]
  · first
      | exact caller
      | simpa [r12] using caller
  refine AvoidCert.jcc (stamp _ _ SlotModel.ProcessKill.ip201de5 rfl sameMx) 0x201e0f 0x201de7
    (by decide +kernel) rfl (by decide) rfl ?_
  apply AvoidCert.done
  refine ⟨?_,?_,rfl⟩
  · try simp only [StatusFlags.ofRFLAGS_store]
    exact ite_ne _ _ _ _
  · intro t ht keep
    simp at keep
    simp [Ne.symm keep]

theorem signalTest (pc : y.pc = 0x201de7) :
    SysTransition.History.Safe.Proof 4 y (fun z =>
      z.pc = (if y.regs[3] = 0 then 0x201e20 else 0x201df3) ∧ z.regs[0] = 0 ∧
      z.regs[1] = 0 ∧ KeepsRegs [0,1] y.regs z.regs ∧ z.ram = y.ram) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (stamp _ _ SlotModel.ProcessKill.ip201de7 rfl sameMx) with []
  slot_avoid_step (stamp _ _ SlotModel.ProcessKill.ip201de9 rfl sameMx) with []
  slot_avoid_step (stamp _ _ SlotModel.ProcessKill.ip201dee rfl sameMx) with []
  refine AvoidCert.jcc (stamp _ _ SlotModel.ProcessKill.ip201df1 rfl sameMx) 0x201e20 0x201df3
    (by decide +kernel) rfl (by decide) rfl ?_
  apply AvoidCert.done
  refine ⟨?_,?_,?_,?_,rfl⟩
  · try simp only [StatusFlags.ofRFLAGS_store]
    exact ite_test _ _ _ _
  · simp
  · simp
  · intro t ht keep
    simp at keep
    simp [Ne.symm keep.1,Ne.symm keep.2]

theorem zombieTest (pc : y.pc = 0x201df3) :
    SysTransition.History.Safe.Proof 2 y (fun z =>
      z.pc = (if y.regs[2].setWidth 32 = 3 then 0x201e20 else 0x201df8) ∧
      z.regs = y.regs ∧ z.ram = y.ram) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (stamp _ _ SlotModel.ProcessKill.ip201df3 rfl sameMx) with
    [Direct.Form.imm83,Direct.Form.immGroup,Direct.Form.ImmMode.code,Direct.Form.ImmMode.width,
      Direct.Form.ImmMode.word,Direct.Form.ImmMode.rm]
  refine AvoidCert.jcc (stamp _ _ SlotModel.ProcessKill.ip201df6 rfl sameMx) 0x201e20 0x201df8
    (by decide +kernel) rfl (by decide) rfl ?_
  apply AvoidCert.done
  refine ⟨?_,rfl,rfl⟩
  try simp only [StatusFlags.ofRFLAGS_store]
  exact ite_eq _ _ _ _

theorem scanAnswer (pc : y.pc = 0x201e20) (cl : y.regs[1].setWidth 8 = 0) :
    SysTransition.History.Safe.Proof 3 y (fun z =>
      z.pc = 0x201e39 ∧ z.regs[14] = y.regs[0] ∧ KeepsRegs [14] y.regs z.regs ∧
      z.ram = y.ram) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (stamp _ _ SlotModel.ProcessKill.ip201e20 rfl sameMx) with
    [Direct.Form.test8,Direct.Form.legacyByte,FsRun.FamilyFiles.byte_one]
  refine AvoidCert.jcc (stamp _ _ SlotModel.ProcessKill.ip201e22 rfl sameMx) 0x201e36 0x201e24
    (by decide +kernel) rfl (by decide) rfl ?_
  try simp only [StatusFlags.ofRFLAGS_store]
  split
  case isFalse hc => exact absurd ((testZ _ _).trans (by simp [cl])) hc
  slot_avoid_step (stamp _ _ SlotModel.ProcessKill.ip201e36 rfl sameMx) with []
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,rfl⟩
  · simp
  · intro t ht keep
    simp at keep
    simp [Ne.symm keep]

theorem scanEperm (pc : y.pc = 0x201e0f) :
    SysTransition.History.Safe.Proof 3 y (fun z =>
      z.pc = 0x201e20 ∧ z.regs[0] = 0xffffffffffffffff ∧ z.regs[1] = 0 ∧
      KeepsRegs [0,1] y.regs z.regs ∧ z.ram = y.ram) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (stamp _ _ SlotModel.ProcessKill.ip201e0f rfl sameMx) with [Direct.Form.signed32]
  slot_avoid_step (stamp _ _ SlotModel.ProcessKill.ip201e16 rfl sameMx) with []
  slot_avoid_step (stamp _ _ SlotModel.ProcessKill.ip201e18 rfl sameMx) with [Direct.Form.nop]
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_,rfl⟩
  · first | (simp; done) | (simp; decide)
  · simp
  · intro t ht keep
    simp at keep
    simp [Ne.symm keep.1,Ne.symm keep.2]

theorem victimCall (pc : y.pc = 0x201df8) (sp : y.regs[4] = 0x123fee0)
    (r13 : y.regs[13] = scanRow k) :
    SysTransition.History.Safe.Proof 3 y (fun z =>
      z.pc = 0x200f70 ∧ z.regs[4] = 0x123fed8 ∧ z.regs[7] = scanRow k + 0x20d210 ∧
      z.regs[6] = 9 ∧ KeepsRegs [4,6,7] y.regs z.regs ∧
      z.ram = memStore y.ram 0x123fed8 (0x201e09 : Addr)) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (stamp _ _ SlotModel.ProcessKill.ip201df8 rfl sameMx) with [r13,Direct.Form.lea]
  slot_avoid_step (stamp _ _ SlotModel.ProcessKill.ip201dff rfl sameMx) with []
  refine AvoidCert.call (stamp _ _ SlotModel.ProcessKill.ip201e04 rfl sameMx) 0x200f70 0x201e09
    (by decide +kernel) (by decide) (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · slot_guard [sp]
  · simp only [sp]
    exact SysTransition.History.LoaderBoundary.protectedConst (by decide) (by decide) (by decide)
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_⟩
  · simp [sp]
  · first | (simp; done) | (simp [r13]; done)
  · simp
  · intro t ht keep
    simp at keep
    simp [Ne.symm keep.1,Ne.symm keep.2.1,Ne.symm keep.2.2]
  · first | rfl | (simp [sp]; done)

end Kernel.Proofs.Direct.SlotModel.ProcessKill
