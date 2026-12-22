import Kernel.Proofs.PrepParamsByteRegs
import X86Proofs.Instructions.Or.Generated.R8.Step

namespace Kernel.Proofs.Direct.PrepCert.Form
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.PrepParams
open scoped X86.Runtime.Syntax

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

irq_rule X86Proofs.test_r8_imm8_low_step
irq_rule X86Proofs.or_r8_r8_rex_step
irq_rule X86Proofs.or_r8_r8_step

def testByte (m : UInt8) (v : BitVec 8) : Form :=
  Direct.Form.flagOp (0xf6 :: m :: immBytes 8 v) 1 fun x q =>
    testSpec (oracleBit q) ((x.reg (gprNumber 0 0 (modrmRm m))).setWidth 8) (v.signExtend 8)

def orBytesX (rex m : UInt8) : Form :=
  byteAlu [rex,0x08,m] (rmReg rex m) 1 fun x q => orSpec (oracleBit q)
    ((x.reg (rmReg rex m)).setWidth 8) ((x.reg (srcReg rex m)).setWidth 8)

def orBytes (m : UInt8) : Form :=
  byteAlu [0x08,m] (gprNumber 0 0 (modrmRm m)) 1 fun x q => orSpec (oracleBit q)
    ((x.reg (gprNumber 0 0 (modrmRm m))).setWidth 8)
    ((x.reg (gprNumber 0 0 (modrmReg m))).setWidth 8)

theorem testByte_raw (m : UInt8) (v : BitVec 8) (hm : modrmMod m = 3)
    (hu : modrmReg m = 0) (hl : (modrmRm m).toNat < 4) : RegStep (testByte m v) := by
  apply flagRaw
  intro _ _ _ _ _ _ s _ h hc lo
  exact IRQ.Library.X86Proofs.test_r8_imm8_low_step s h m v hm hu hl hc lo

theorem orBytesX_raw (rex m : UInt8) (hr : RexPrefix rex.toBitVec)
    (hm : modrmMod m = 3) : RegStep (orBytesX rex m) := by
  apply aluRaw
  intro _ _ _ _ _ _ s _ h hc lo
  exact IRQ.Library.X86Proofs.or_r8_r8_rex_step s h rex m hr hm hc lo

theorem orBytes_raw (m : UInt8) (hm : modrmMod m = 3)
    (hs : (modrmReg m).toNat < 4) (hd : (modrmRm m).toNat < 4) : RegStep (orBytes m) := by
  apply aluRaw
  intro _ _ _ _ _ _ s _ h hc lo
  exact IRQ.Library.X86Proofs.or_r8_r8_step s h m hm hs hd hc lo

end Kernel.Proofs.Direct.PrepCert.Form
