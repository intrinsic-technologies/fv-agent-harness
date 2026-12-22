import Kernel.Proofs.DirectRegs
import X86Proofs.Instructions.And.Generated.Imm32.Step
import X86Proofs.Instructions.And.Generated.AccImm32.Step
import X86Proofs.Instructions.And.Generated.Imm8.Step

namespace Kernel.Proofs.Direct.UserAlloc
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 7000000

irq_rule X86Proofs.and_r64_imm32_step
irq_rule X86Proofs.and_rax_imm32_step
irq_rule X86Proofs.and_r32_imm8_rex_step
irq_rule X86Proofs.shr_r32_imm8_rex_step

def and64Imm32 (rex m : UInt8) (v : BitVec 32) : Form :=
  Form.alu (rex :: 0x81 :: m :: immBytes 32 v) (rmReg rex m) 1 fun x q =>
    andSpec (oracleBit q) (x.reg (rmReg rex m)) (v.signExtend 64)

theorem and64Imm32_ok (rex m : UInt8) (v : BitVec 32) (hr : RexWPrefix rex.toBitVec)
    (hm : modrmMod m = 3) (hu : modrmReg m = 4) : Verified (and64Imm32 rex m v) := by
  apply Form.alu_ok (.inl rfl)
  intro _ s h hc lo
  have step := IRQ.Library.X86Proofs.and_r64_imm32_step s h rex m v hr hm hu hc lo
  simp only [Operand.read_reg64] at step
  exact step

def andRaxImm32 (v : BitVec 32) : Form :=
  Form.alu (0x48 :: 0x25 :: immBytes 32 v) 0 1 fun x q =>
    andSpec (oracleBit q) (x.reg 0) (v.signExtend 64)

theorem andRaxImm32_ok (v : BitVec 32) : Verified (andRaxImm32 v) := by
  apply Form.alu_ok (.inl rfl)
  intro _ s h hc lo
  have step := IRQ.Library.X86Proofs.and_rax_imm32_step s h 0x48 v
    (by unfold RexWPrefix; decide) hc lo
  simp only [Operand.read_reg64] at step
  exact step

def and32Imm8X (rex m : UInt8) (v : BitVec 8) : Form :=
  Form.alu (rex :: 0x83 :: m :: immBytes 8 v) (rmReg rex m) 1 fun x q =>
    andSpec (oracleBit q) ((x.reg (rmReg rex m)).setWidth 32) (v.signExtend 32)

theorem and32Imm8X_ok (rex m : UInt8) (v : BitVec 8) (hr : RexNoWPrefix rex.toBitVec)
    (hm : modrmMod m = 3) (hu : modrmReg m = 4) : Verified (and32Imm8X rex m v) := by
  apply Form.alu_ok (.inr rfl)
  intro _ s h hc lo
  exact IRQ.Library.X86Proofs.and_r32_imm8_rex_step s h rex m v hr hm hu hc lo

def shr32X (rex m v : UInt8) : Form :=
  Form.alu [rex,0xc1,m,v] (rmReg rex m) (shrOracleBits (shiftCount 32 v.toBitVec)) fun x q =>
    let c := shiftCount 32 v.toBitVec
    shrSpec (StatusFlags.ofRFLAGS x.flags) (oracleBit q) (shrOracleAF q c) c
      ((x.reg (rmReg rex m)).setWidth 32)

theorem shr32X_ok (rex m v : UInt8) (hr : RexNoWPrefix rex.toBitVec)
    (hm : modrmMod m = 3) (hu : modrmReg m = 5) : Verified (shr32X rex m v) := by
  apply Form.alu_ok (.inr rfl)
  intro _ s h hc lo
  exact IRQ.Library.X86Proofs.shr_r32_imm8_rex_step s h rex m v hr hm hu hc lo

theorem and_value {n} (af : Bool) (x y : BitVec n) : (andSpec af x y).1 = x &&& y := rfl

theorem shr32_value (old : StatusFlags) (of af : Bool) (c : Nat) (x : BitVec 32) :
    (shrSpec old of af c x).1 = x >>> c := rfl

theorem ip20bac0 : Site 0x20bac0 (and64Imm32 0x48 0xe2 0xfffff000) :=
  ⟨and64Imm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,
   Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20bb20 : Site 0x20bb20 (and64Imm32 0x48 0xe2 0xffe00000) :=
  ⟨and64Imm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,
   Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip205554 : Site 0x205554 (andRaxImm32 0xfffff000) :=
  ⟨andRaxImm32_ok _,Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel,by intro s t; rfl⟩

theorem ip207b16 : Site 0x207b16 (andRaxImm32 0xffe00000) :=
  ⟨andRaxImm32_ok _,Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel,by intro s t; rfl⟩

end Kernel.Proofs.Direct.UserAlloc
