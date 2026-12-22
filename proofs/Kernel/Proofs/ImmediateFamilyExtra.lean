import Kernel.Proofs.ImmediateFamilyCore
import Kernel.Proofs.PrepParamsRules
import Kernel.Proofs.UserMapRunMasks
import Kernel.Proofs.PrepMapExtra
import X86Proofs.Instructions.Imul.Operation

namespace Kernel.Proofs.Direct.Form
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

irq_rule X86Proofs.test_r8_imm8_norex_step
irq_rule X86Proofs.test_r64_imm32_step

def ImmMode.byte (mode : ImmMode) (m : UInt8) (x : View) : BitVec 8 :=
  match mode with
  | .legacy =>
    let r := modrmRm m
    let w := x.reg (byteRegGpr r)
    if r.toNat < 4 then w.setWidth 8 else w.extractLsb' 8 8
  | .rex r | .wide r => (x.reg (rmReg r m)).setWidth 8

def testF6 (mode : ImmMode) (m : UInt8) (v : BitVec 8) : Form :=
  flagOp (mode.code (0xf6 :: m :: immBytes 8 v)) 1 fun x q =>
    testSpec (oracleBit q) (mode.byte m x) (v.signExtend 8)

theorem testF6_ok (mode : ImmMode) (m : UInt8) (v : BitVec 8)
    (hr : mode.Valid) (hm : modrmMod m = 3) (hu : modrmReg m = 0) :
    Verified (testF6 mode m v) := by
  refine flagOp_ok ?_
  intro _ s h code low
  cases mode with
  | legacy =>
    have step := IRQ.Library.X86Proofs.test_r8_imm8_norex_step s h m v hm hu code low
    simp only [Operand.read_byteReg] at step
    exact step
  | rex r =>
    exact IRQ.Library.X86Proofs.test_r8_imm8_step s h r m v (RexNoWPrefix.rexPrefix hr)
      hm hu code low
  | wide r =>
    exact IRQ.Library.X86Proofs.test_r8_imm8_step s h r m v (RexWPrefix.rexPrefix hr)
      hm hu code low

theorem testF6_local (mode m v) : Local (testF6 mode m v) :=
  local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩)

def testF7 (mode : ImmMode) (m : UInt8) (v : BitVec 32) : Form :=
  flagOp (mode.code (0xf7 :: m :: immBytes 32 v)) 1 fun x q =>
    testSpec (oracleBit q) (mode.word (x.reg (mode.rm m))) (v.signExtend mode.width)

theorem testF7_local (mode m v) : Local (testF7 mode m v) :=
  local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩)

def cmp3D (v : BitVec 32) : Form := PrepPci.cmpEax v

theorem cmp3D_ok (v : BitVec 32) : Verified (cmp3D v) := PrepPci.cmpEax_ok v

theorem cmp3D_local (v) : Local (cmp3D v) :=
  local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩)

def imul69 (mode : ImmMode) (m : UInt8) (v : BitVec 32) : Form :=
  alu (mode.code (0x69 :: m :: immBytes 32 v)) (mode.reg m) 4 fun x q =>
    imulSpec (fun i => oracleBit (oracleSkip q i)) (mode.word (x.reg (mode.rm m)))
      (v.signExtend mode.width)

end Kernel.Proofs.Direct.Form
