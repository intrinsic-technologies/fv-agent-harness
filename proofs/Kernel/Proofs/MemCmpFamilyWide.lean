import Kernel.Proofs.MemCmpFamilyBase
import X86Proofs.Instructions.Cmp.Generated.R8M8.Step

namespace Kernel.Proofs.Direct.Form
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000

irq_rule X86Proofs.cmp_r8_m8_step_data

def memCmpRegByte (pre : List UInt8) (r : BitVec 3) (am : AddrMode)
    (dst : BitVec 5) : PrepMap.Compare :=
  ⟨pre ++ 0x3a :: am.modrm r :: am.tail,am,8,
    fun regs byte => cmpSpec (regs[gprIndex dst].setWidth 8) byte⟩

def memCmpImm32Rex (n : Nat) (rex : UInt8) (am : AddrMode) (v : BitVec 32) :
    PrepMap.Compare :=
  ⟨rex :: 0x81 :: am.modrm 7 :: (am.tail ++ immBytes 32 v),am,n,
    fun _ val => cmpSpec val (v.signExtend n)⟩

def cmpRegMem8 (r : BitVec 3) (am : AddrMode) : Form :=
  memCmp (memCmpRegByte [] r am (gprNumber 0 0 r))

theorem cmpRegMem8_run (r : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) (hl : (gprNumber 0 0 r).toNat < 4) :
    MemCmpRun (memCmpRegByte [] r am (gprNumber 0 0 r)) := by
  intro _ _ _ s h code low rd
  have len : (memCmpRegByte [] r am (gprNumber 0 0 r)).bytes.length = 2 + am.tail.length := by
    simp [memCmpRegByte]; omega
  rw [len] at low rd ⊢
  simp only [memCmpRegByte,show (8 : Nat) / 8 = 1 by decide] at rd
  exact IRQ.Library.X86Proofs.cmp_r8_m8_step_data s h [] (by simp) (by simp)
    rfl rfl rfl r (.inr hl) am hv (AddrContext.legacy _ am hx hb).toSeg code low rd

theorem cmpRegMem8_ok (r : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) (hl : (gprNumber 0 0 r).toNat < 4) :
    Verified (cmpRegMem8 r am) :=
  MemCmpRun.verified (c := memCmpRegByte [] r am (gprNumber 0 0 r))
    (cmpRegMem8_run r am hv hx hb hl)

theorem cmpRegMem8_local (r am) : Local (cmpRegMem8 r am) := memCmp_local _

def cmpRegMem8X (rex : UInt8) (r : BitVec 3) (am : AddrMode) : Form :=
  memCmp (memCmpRegByte [rex] r am (operandReg rex r))

def cmpMem32Imm32X (rex : UInt8) (am : AddrMode) (v : BitVec 32) : Form :=
  memCmp (memCmpImm32Rex 32 rex am v)

def cmpMem64Imm32 (rex : UInt8) (am : AddrMode) (v : BitVec 32) : Form :=
  memCmp (memCmpImm32Rex 64 rex am v)

theorem cmpMem64Imm32_run (rex : UInt8) (am : AddrMode) (v : BitVec 32)
    (hr : RexWPrefix rex.toBitVec) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    MemCmpRun (memCmpImm32Rex 64 rex am v) := by
  intro _ _ _ s h code low rd
  have len : (memCmpImm32Rex 64 rex am v).bytes.length = 7 + am.tail.length := by
    simp [memCmpImm32Rex]; omega
  rw [len] at low rd ⊢
  have sc := scanContext_rex s.DS (PrefixSegments.ofState s) hr.rexPrefix
  have step := IRQ.Library.X86Proofs.cmp_m_imm32_step s h [rex]
    (by simpa using hr.rexPrefix.scanPrefix) (by simp)
    64 (.inl rfl) (by rw [sc]; exact hr.operand_size s.DS)
    (by rw [sc]; rfl) (by rw [sc]; rfl) (by rw [sc]; rfl) am hv
    (by rw [sc]; exact (AddrContext.rex _ _ am hx hb).toSeg) v code low
    (by rw [sc]; exact rd)
  simp only [sc] at step
  exact step

theorem cmpMem64Imm32_ok (rex : UInt8) (am : AddrMode) (v : BitVec 32)
    (hr : RexWPrefix rex.toBitVec) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    Verified (cmpMem64Imm32 rex am v) :=
  MemCmpRun.verified (c := memCmpImm32Rex 64 rex am v)
    (cmpMem64Imm32_run rex am v hr hv hx hb)

theorem cmpMem64Imm32_local (rex am v) : Local (cmpMem64Imm32 rex am v) := memCmp_local _

def cmpRegMem64 (rex : UInt8) (r : BitVec 3) (am : AddrMode) : Form :=
  memCmp (PrepMap.Compare.regMem64 rex r am)

theorem cmpRegMem64_run (rex : UInt8) (r : BitVec 3) (am : AddrMode)
    (hr : RexWPrefix rex.toBitVec) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    MemCmpRun (PrepMap.Compare.regMem64 rex r am) := by
  intro _ _ _ s h code low rd
  have len : (PrepMap.Compare.regMem64 rex r am).bytes.length = 3 + am.tail.length := by
    simp [PrepMap.Compare.regMem64]; omega
  rw [len] at low rd ⊢
  have sc := scanContext_rex s.DS (PrefixSegments.ofState s) hr.rexPrefix
  have step := IRQ.Library.X86Proofs.cmp_r_m_step_data s h [rex]
    (by simpa using hr.rexPrefix.scanPrefix) (by simp)
    64 (.inl rfl) (by rw [sc]; exact hr.operand_size s.DS)
    (by rw [sc]; rfl) (by rw [sc]; rfl) (by rw [sc]; rfl) r am hv
    (by rw [sc]; exact (AddrContext.rex _ _ am hx hb).toSeg) code low
    (by rw [sc]; exact rd)
  simp only [sc,Operand.read_reg64] at step
  exact step

theorem cmpRegMem64_ok (rex : UInt8) (r : BitVec 3) (am : AddrMode)
    (hr : RexWPrefix rex.toBitVec) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    Verified (cmpRegMem64 rex r am) :=
  MemCmpRun.verified (c := PrepMap.Compare.regMem64 rex r am)
    (cmpRegMem64_run rex r am hr hv hx hb)

theorem cmpRegMem64_local (rex r am) : Local (cmpRegMem64 rex r am) := memCmp_local _

def cmpMem64Reg (rex : UInt8) (r : BitVec 3) (am : AddrMode) : Form :=
  memCmp (PrepMap.Compare.memReg64 rex r am)

theorem cmpMem64Reg_run (rex : UInt8) (r : BitVec 3) (am : AddrMode)
    (hr : RexWPrefix rex.toBitVec) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    MemCmpRun (PrepMap.Compare.memReg64 rex r am) := by
  intro _ _ _ s h code low rd
  have len : (PrepMap.Compare.memReg64 rex r am).bytes.length = 3 + am.tail.length := by
    simp [PrepMap.Compare.memReg64]; omega
  rw [len] at low rd ⊢
  have sc := scanContext_rex s.DS (PrefixSegments.ofState s) hr.rexPrefix
  have step := IRQ.Library.X86Proofs.cmp_m_r_step s h [rex]
    (by simpa using hr.rexPrefix.scanPrefix) (by simp)
    64 (.inl rfl) (by rw [sc]; exact hr.operand_size s.DS)
    (by rw [sc]; rfl) (by rw [sc]; rfl) (by rw [sc]; rfl) r am hv
    (by rw [sc]; exact (AddrContext.rex _ _ am hx hb).toSeg) code low
    (by rw [sc]; exact rd)
  simp only [sc,Operand.read_reg64] at step
  exact step

theorem cmpMem64Reg_ok (rex : UInt8) (r : BitVec 3) (am : AddrMode)
    (hr : RexWPrefix rex.toBitVec) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    Verified (cmpMem64Reg rex r am) :=
  MemCmpRun.verified (c := PrepMap.Compare.memReg64 rex r am)
    (cmpMem64Reg_run rex r am hr hv hx hb)

theorem cmpMem64Reg_local (rex r am) : Local (cmpMem64Reg rex r am) := memCmp_local _

end Kernel.Proofs.Direct.Form
