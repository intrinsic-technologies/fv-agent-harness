import Kernel.Proofs.MemoryExtra
import X86Proofs.Instructions.Cmp.Generated.MImm32.Step
import X86Proofs.Instructions.Cmp.Generated.MR.Step
import X86Proofs.Instructions.Cmp.Generated.RM.Step

namespace Kernel.Proofs.Direct.PrepMap
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 8400000

irq_rule X86Proofs.cmp_m_imm32_step
irq_rule X86Proofs.cmp_m_r_step
irq_rule X86Proofs.cmp_r_m_step_data

structure Compare where
  bytes : List UInt8
  am : AddrMode
  width : Nat
  flags : Runtime.Array 32 Addr → BitVec width → StatusFlags

namespace Compare

def Raw (c : Compare) : Prop :=
  ∀ [Bindings] [mm : MemoryModel Ram] [DataModel Ram] (s : X86.State Ram),
    IRQ.Armed s → BytesAt s s.RIP c.bytes →
    s.RIP.toNat + c.bytes.length ≤ mm.limit →
    DataReadable s (c.am.addrAt s c.bytes.length) (c.width / 8) →
    X86.Machine.step s = some (.next (afterStep s c.bytes.length fun t =>
      writeFlagsOutputs (dataAccess t "load")
        (c.flags t.GPR (memLoad t.external (c.am.addrAt s c.bytes.length) c.width)) 0
        (BitVec.add s.RIP (BitVec.ofNat 64 c.bytes.length))))

def imm8 (am : AddrMode) (v : BitVec 8) : Compare :=
  ⟨0x83 :: am.modrm 7 :: (am.tail ++ immBytes 8 v),am,32,
    fun _ val => cmpSpec val (v.signExtend 32)⟩

theorem imm8_raw (am : AddrMode) (v : BitVec 8) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) : Raw (imm8 am v) := by
  intro _ _ _ s h bytes lo rd
  have len : (imm8 am v).bytes.length = 3 + am.tail.length := by
    simp [imm8]; omega
  rw [len] at lo rd ⊢
  exact IRQ.Library.X86Proofs.cmp_m_imm8_step s h [] (by simp) (by simp)
    32 (.inr rfl) rfl rfl rfl rfl am hv (AddrContext.legacy _ am hx hb).toSeg v bytes lo rd

def imm32 (am : AddrMode) (v : BitVec 32) : Compare :=
  ⟨0x81 :: am.modrm 7 :: (am.tail ++ immBytes 32 v),am,32,
    fun _ val => cmpSpec val (v.signExtend 32)⟩

theorem imm32_raw (am : AddrMode) (v : BitVec 32) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) : Raw (imm32 am v) := by
  intro _ _ _ s h bytes lo rd
  have len : (imm32 am v).bytes.length = 6 + am.tail.length := by
    simp [imm32]; omega
  rw [len] at lo rd ⊢
  exact IRQ.Library.X86Proofs.cmp_m_imm32_step s h [] (by simp) (by simp)
    32 (.inr rfl) rfl rfl rfl rfl am hv (AddrContext.legacy _ am hx hb).toSeg v bytes lo rd

def imm8X (rex : UInt8) (am : AddrMode) (v : BitVec 8) : Compare :=
  ⟨rex :: 0x83 :: am.modrm 7 :: (am.tail ++ immBytes 8 v),am,32,
    fun _ val => cmpSpec val (v.signExtend 32)⟩

theorem imm8X_raw (rex : UInt8) (am : AddrMode) (v : BitVec 8)
    (hr : RexNoWPrefix rex.toBitVec) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    Raw (imm8X rex am v) := by
  intro _ _ _ s h bytes lo rd
  have len : (imm8X rex am v).bytes.length = 4 + am.tail.length := by
    simp [imm8X]; omega
  rw [len] at lo rd ⊢
  have sc := scanContext_rex s.DS (PrefixSegments.ofState s) hr.rexPrefix
  have step := IRQ.Library.X86Proofs.cmp_m_imm8_step s h [rex]
    (by simpa using hr.rexPrefix.scanPrefix) (by simp)
    32 (.inr rfl) (by rw [sc]; exact hr.operand_size s.DS)
    (by rw [sc]; rfl) (by rw [sc]; rfl) (by rw [sc]; rfl) am hv
    (by rw [sc]; exact (AddrContext.rex _ _ am hx hb).toSeg) v bytes lo
    (by rw [sc]; exact rd)
  simp only [sc] at step
  exact step

def memReg64 (rex : UInt8) (r : BitVec 3) (am : AddrMode) : Compare :=
  ⟨rex :: 0x39 :: am.modrm r :: am.tail,am,64,
    fun regs val => cmpSpec val regs[gprIndex (Form.operandReg rex r)]⟩

theorem memReg64_raw (rex : UInt8) (r : BitVec 3) (am : AddrMode)
    (hr : RexWPrefix rex.toBitVec) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    Raw (memReg64 rex r am) := by
  intro _ _ _ s h bytes lo rd
  have len : (memReg64 rex r am).bytes.length = 3 + am.tail.length := by
    simp [memReg64]; omega
  rw [len] at lo rd ⊢
  have sc := scanContext_rex s.DS (PrefixSegments.ofState s) hr.rexPrefix
  have step := IRQ.Library.X86Proofs.cmp_m_r_step s h [rex]
    (by simpa using hr.rexPrefix.scanPrefix) (by simp)
    64 (.inl rfl) (by rw [sc]; exact hr.operand_size s.DS)
    (by rw [sc]; rfl) (by rw [sc]; rfl) (by rw [sc]; rfl) r am hv
    (by rw [sc]; exact (AddrContext.rex _ _ am hx hb).toSeg) bytes lo
    (by rw [sc]; exact rd)
  simp only [sc,Operand.read_reg64] at step
  exact step

def regMem64 (rex : UInt8) (r : BitVec 3) (am : AddrMode) : Compare :=
  ⟨rex :: 0x3b :: am.modrm r :: am.tail,am,64,
    fun regs val => cmpSpec regs[gprIndex (Form.operandReg rex r)] val⟩

theorem regMem64_raw (rex : UInt8) (r : BitVec 3) (am : AddrMode)
    (hr : RexWPrefix rex.toBitVec) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    Raw (regMem64 rex r am) := by
  intro _ _ _ s h bytes lo rd
  have len : (regMem64 rex r am).bytes.length = 3 + am.tail.length := by
    simp [regMem64]; omega
  rw [len] at lo rd ⊢
  have sc := scanContext_rex s.DS (PrefixSegments.ofState s) hr.rexPrefix
  have step := IRQ.Library.X86Proofs.cmp_r_m_step_data s h [rex]
    (by simpa using hr.rexPrefix.scanPrefix) (by simp)
    64 (.inl rfl) (by rw [sc]; exact hr.operand_size s.DS)
    (by rw [sc]; rfl) (by rw [sc]; rfl) (by rw [sc]; rfl) r am hv
    (by rw [sc]; exact (AddrContext.rex _ _ am hx hb).toSeg) bytes lo
    (by rw [sc]; exact rd)
  simp only [sc,Operand.read_reg64] at step
  exact step

end Compare

end Kernel.Proofs.Direct.PrepMap
