import Kernel.Proofs.PrepMapRegs
import Kernel.Proofs.PrepPciLatch
import Kernel.Proofs.PrepParamsByteRegs
import Kernel.Proofs.UserMapRunRegs
import X86Proofs.Instructions.And.Generated.RR.Step
import X86Proofs.Instructions.Or.Generated.R8.Step
import X86Proofs.Instructions.Movzx.Generated.RR16.Step

namespace Kernel.Proofs.Direct.Form
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

irq_rule X86Proofs.xor_r32_r32_rex_step
irq_rule X86Proofs.mov_r32_r32_rex_step
irq_rule X86Proofs.test_r8_r8_norex_step

def xor32X (rex m : UInt8) : Form :=
  alu [rex,0x31,m] (rmReg rex m) 1 fun x q =>
    xorSpec (oracleBit q) ((x.reg (rmReg rex m)).setWidth 32)
      ((x.reg (srcReg rex m)).setWidth 32)

theorem xor32X_ok (rex m : UInt8) (hr : RexNoWPrefix rex.toBitVec)
    (hm : modrmMod m = 3) : Verified (xor32X rex m) := by
  apply alu_ok (.inr rfl)
  intro _ s h hc lo
  exact IRQ.Library.X86Proofs.xor_r32_r32_rex_step s h rex m hr hm hc lo

def move32X (rex m : UInt8) : Form :=
  assign [rex,0x89,m] (rmReg rex m) fun x => (x.reg (srcReg rex m)).setWidth 32

theorem move32X_ok (rex m : UInt8) (hr : RexNoWPrefix rex.toBitVec)
    (hm : modrmMod m = 3) : Verified (move32X rex m) := by
  apply assign_ok (.inr rfl)
  intro _ s h hc lo
  exact IRQ.Library.X86Proofs.mov_r32_r32_rex_step s h rex m hr hm hc lo

def legacyByte (x : View) (r : BitVec 3) : BitVec 8 :=
  let g := x.reg (byteRegGpr r)
  if r.toNat < 4 then g.setWidth 8 else g.extractLsb' 8 8

def test8 (m : UInt8) : Form :=
  flagOp [0x84,m] 1 fun x q =>
    testSpec (oracleBit q) (legacyByte x (modrmRm m)) (legacyByte x (modrmReg m))

theorem test8_ok (m : UInt8) (hm : modrmMod m = 3) : Verified (test8 m) := by
  apply flagOp_ok
  intro _ s h hc lo
  have step := IRQ.Library.X86Proofs.test_r8_r8_norex_step s h m hm hc lo
  simp only [Operand.read_byteReg] at step
  exact step

abbrev test32 := PrepMap.test32

theorem test32_ok (m : UInt8) (hm : modrmMod m = 3) : Verified (test32 m) :=
  PrepMap.test32_ok m hm

abbrev test32X := PrepMap.test32X

theorem test32X_ok (rex m : UInt8) (hr : RexNoWPrefix rex.toBitVec)
    (hm : modrmMod m = 3) : Verified (test32X rex m) :=
  PrepMap.test32X_ok rex m hr hm

abbrev add32 := PrepMap.add32

theorem add32_ok (m : UInt8) (hm : modrmMod m = 3) : Verified (add32 m) :=
  PrepMap.add32_ok m hm

abbrev add32X := PrepMap.add32X

theorem add32X_ok (rex m : UInt8) (hr : RexNoWPrefix rex.toBitVec)
    (hm : modrmMod m = 3) : Verified (add32X rex m) :=
  PrepMap.add32X_ok rex m hr hm

abbrev sub32 := PrepMap.sub32

theorem sub32_ok (m : UInt8) (hm : modrmMod m = 3) : Verified (sub32 m) :=
  PrepMap.sub32_ok m hm

abbrev sub32X := PrepMap.sub32X

theorem sub32X_ok (rex m : UInt8) (hr : RexNoWPrefix rex.toBitVec)
    (hm : modrmMod m = 3) : Verified (sub32X rex m) :=
  PrepMap.sub32X_ok rex m hr hm

abbrev or32 := PrepPci.or32

theorem or32_ok (m : UInt8) (hm : modrmMod m = 3) : Verified (or32 m) :=
  PrepPci.or32_ok m hm

abbrev or32X := PrepPci.or32X

theorem or32X_ok (rex m : UInt8) (hr : RexNoWPrefix rex.toBitVec)
    (hm : modrmMod m = 3) : Verified (or32X rex m) :=
  PrepPci.or32X_ok rex m hr hm

abbrev cmpReg32 := PrepMap.cmpReg32

theorem cmpReg32_ok (m : UInt8) (hm : modrmMod m = 3) : Verified (cmpReg32 m) :=
  PrepMap.cmpReg32_ok m hm

abbrev cmpReg32X := PrepMap.cmpReg32X

theorem cmpReg32X_ok (rex m : UInt8) (hr : RexNoWPrefix rex.toBitVec)
    (hm : modrmMod m = 3) : Verified (cmpReg32X rex m) :=
  PrepMap.cmpReg32X_ok rex m hr hm

abbrev sub64 := UserMap.sub64

theorem sub64_ok (rex m : UInt8) (hr : RexWPrefix rex.toBitVec)
    (hm : modrmMod m = 3) : Verified (sub64 rex m) :=
  UserMap.sub64_ok rex m hr hm

abbrev imul64 := UserMap.imul64

abbrev test8X := PrepCert.Form.testBytesX

theorem test8X_ok (rex m : UInt8) (hr : RexPrefix rex.toBitVec)
    (hm : modrmMod m = 3) : Verified (test8X rex m) :=
  PrepParams.RegStep.direct (PrepCert.Form.testBytesX_raw rex m hr hm)

abbrev cmpReg8X := PrepCert.Form.cmpBytesX

theorem cmpReg8X_ok (rex m : UInt8) (hr : RexPrefix rex.toBitVec)
    (hm : modrmMod m = 3) : Verified (cmpReg8X rex m) :=
  PrepParams.RegStep.direct (PrepCert.Form.cmpBytesX_raw rex m hr hm)

abbrev and8X := PrepCert.Form.andBytesX

abbrev cmov32 := PrepMap.cmov32

theorem cmov32_ok (cc : BitVec 4) (m : UInt8) (hm : modrmMod m = 3) : Verified (cmov32 cc m) :=
  PrepMap.cmov32_ok cc m hm

abbrev cmov32X := PrepMap.cmov32X

theorem cmov32X_ok (rex : UInt8) (cc : BitVec 4) (m : UInt8) (hr : RexNoWPrefix rex.toBitVec)
    (hm : modrmMod m = 3) : Verified (cmov32X rex cc m) :=
  PrepMap.cmov32X_ok rex cc m hr hm

abbrev setByte := PrepCert.Form.setByte

theorem setByte_ok (cc : BitVec 4) (m : UInt8) (hm : modrmMod m = 3)
    (hl : (gprNumber 0 0 (modrmRm m)).toNat < 4) : Verified (setByte cc m) :=
  PrepParams.RegStep.direct (PrepCert.Form.setByte_raw cc m hm hl)

abbrev setByteX := PrepCert.Form.setByteX

theorem setByteX_ok (rex : UInt8) (cc : BitVec 4) (m : UInt8) (hr : RexPrefix rex.toBitVec)
    (hm : modrmMod m = 3) : Verified (setByteX rex cc m) :=
  PrepParams.RegStep.direct (PrepCert.Form.setByteX_raw rex cc m hr hm)

abbrev extendByte := PrepCert.Form.extendByte

theorem extendByte_ok (m : UInt8) (hm : modrmMod m = 3)
    (hl : (gprNumber 0 0 (modrmRm m)).toNat < 4) : Verified (extendByte m) :=
  PrepParams.RegStep.direct (PrepCert.Form.extendByte_raw m hm hl)

abbrev lea32 := PrepMap.lea32

theorem lea32_ok (r : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) : Verified (lea32 r am) :=
  PrepMap.lea32_ok r am hv hx hb

abbrev lea32X := PrepMap.lea32X

irq_rule X86Proofs.movzx_r_r16_step

def extendWord (m : UInt8) : Form :=
  assign [0x0f,0xb7,m] (gprNumber 0 0 (modrmReg m)) fun x =>
    ((x.reg (gprNumber 0 0 (modrmRm m))).setWidth 16).setWidth 32

def extendRegX (width : Nat) (opcode rex m : UInt8) : Form :=
  assign [rex,0x0f,opcode,m] (srcReg rex m) fun x =>
    ((x.reg (rmReg rex m)).setWidth width).setWidth 32

abbrev extendWordX := extendRegX 16 0xb7
abbrev extendByteX := extendRegX 8 0xb6

irq_rule X86Proofs.and_r32_r32_step
irq_rule X86Proofs.and_r32_r32_rex_step
irq_rule X86Proofs.and_r64_r64_step
irq_rule X86Proofs.xor_r64_r64_step
irq_rule X86Proofs.or_r8_r8_step
irq_rule X86Proofs.or_r8_r8_rex_step

def regLogic (n : Nat) (op : Bool → BitVec n → BitVec n → BitVec n × StatusFlags)
    (bs : List UInt8) (dst src : BitVec 5) : Form :=
  alu bs dst 1 fun x q =>
    op (oracleBit q) ((x.reg dst).setWidth n) ((x.reg src).setWidth n)

def and32 (m : UInt8) : Form :=
  regLogic 32 andSpec [0x21,m] (gprNumber 0 0 (modrmRm m)) (gprNumber 0 0 (modrmReg m))

def and32X (rex m : UInt8) : Form :=
  regLogic 32 andSpec [rex,0x21,m] (rmReg rex m) (srcReg rex m)

def and64 (rex m : UInt8) : Form :=
  regLogic 64 andSpec [rex,0x21,m] (rmReg rex m) (srcReg rex m)

def xor64 (rex m : UInt8) : Form :=
  regLogic 64 xorSpec [rex,0x31,m] (rmReg rex m) (srcReg rex m)

theorem and32_ok (m : UInt8) (hm : modrmMod m = 3) : Verified (and32 m) := by
  apply alu_ok (.inr rfl)
  intro _ s h hc lo
  exact IRQ.Library.X86Proofs.and_r32_r32_step s h m hm hc lo

theorem and32X_ok (rex m : UInt8) (hr : RexNoWPrefix rex.toBitVec)
    (hm : modrmMod m = 3) : Verified (and32X rex m) := by
  apply alu_ok (.inr rfl)
  intro _ s h hc lo
  exact IRQ.Library.X86Proofs.and_r32_r32_rex_step s h rex m hr hm hc lo

theorem and64_ok (rex m : UInt8) (hr : RexWPrefix rex.toBitVec)
    (hm : modrmMod m = 3) : Verified (and64 rex m) := by
  apply alu_ok (.inl rfl)
  intro _ s h hc lo
  exact IRQ.Library.X86Proofs.and_r64_r64_step s h rex m hr hm hc lo

theorem xor64_ok (rex m : UInt8) (hr : RexWPrefix rex.toBitVec)
    (hm : modrmMod m = 3) : Verified (xor64 rex m) := by
  apply alu_ok (.inl rfl)
  intro _ s h hc lo
  exact IRQ.Library.X86Proofs.xor_r64_r64_step s h rex m hr hm hc lo

def byteOr (bs : List UInt8) (dst src : BitVec 5) : Form :=
  PrepParams.byteAlu bs dst 1 fun x q =>
    orSpec (oracleBit q) ((x.reg dst).setWidth 8) ((x.reg src).setWidth 8)

private theorem byteOr_ok {bs : List UInt8} {dst src : BitVec 5}
    (step : ∀ [Bindings] (s : BusCpu), IRQ.Armed s → BytesAt s s.RIP bs →
      s.RIP.toNat + bs.length ≤ memoryLimit Uart.Bus →
      X86.Machine.step s = some (.next (afterStep s bs.length fun t =>
        writeOutputs t (.reg dst) (orSpec (oracleBit t.oracle)
          ((Operand.reg dst : Operand 8).read t) ((Operand.reg src : Operand 8).read t)) 1
          (BitVec.add s.RIP (BitVec.ofNat 64 bs.length))))) :
    Verified (byteOr bs dst src) := by
  intro inst _ _ s h _ hc _
  let out := fun t : BusCpu => orSpec (oracleBit t.oracle)
    ((Operand.reg dst : Operand 8).read t) ((Operand.reg src : Operand 8).read t)
  exact ⟨trivial,_,step s h.armed (encodedAt h hc) hc.low,rfl,
    fixedPart_afterStep_writeOutputs s bs.length dst out 1 _,advancePC h.armed.ready _,
    rfl,rfl,rfl,.same⟩

def or8 (m : UInt8) : Form :=
  byteOr [0x08,m] (gprNumber 0 0 (modrmRm m)) (gprNumber 0 0 (modrmReg m))

def or8X (rex m : UInt8) : Form :=
  byteOr [rex,0x08,m] (rmReg rex m) (srcReg rex m)

theorem or8_ok (m : UInt8) (hm : modrmMod m = 3)
    (hs : (modrmReg m).toNat < 4) (hd : (modrmRm m).toNat < 4) : Verified (or8 m) := by
  apply byteOr_ok
  intro _ s h hc lo
  exact IRQ.Library.X86Proofs.or_r8_r8_step s h m hm hs hd hc lo

theorem or8X_ok (rex m : UInt8) (hr : RexPrefix rex.toBitVec)
    (hm : modrmMod m = 3) : Verified (or8X rex m) := by
  apply byteOr_ok
  intro _ s h hc lo
  exact IRQ.Library.X86Proofs.or_r8_r8_rex_step s h rex m hr hm hc lo

theorem xor32X_local (rex m) : Local (xor32X rex m) :=
  local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩)

theorem move32X_local (rex m) : Local (move32X rex m) :=
  local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩)

theorem test8_local (m) : Local (test8 m) :=
  local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩)

theorem test32_local (m) : Local (test32 m) :=
  local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩)

theorem test32X_local (rex m) : Local (test32X rex m) :=
  local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩)

theorem add32_local (m) : Local (add32 m) :=
  local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩)

theorem cmpReg32_local (m) : Local (cmpReg32 m) :=
  local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩)

theorem sub64_local (rex m) : Local (sub64 rex m) :=
  local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩)

theorem test8X_local (rex m) : Local (test8X rex m) :=
  local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩)

theorem cmpReg8X_local (rex m) : Local (cmpReg8X rex m) :=
  local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩)

theorem cmov32_local (cc m) : Local (cmov32 cc m) :=
  local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩)

theorem cmov32X_local (rex cc m) : Local (cmov32X rex cc m) :=
  local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩)

theorem setByte_local (cc m) : Local (setByte cc m) :=
  local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩)

theorem setByteX_local (rex cc m) : Local (setByteX rex cc m) :=
  local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩)

theorem extendByte_local (m) : Local (extendByte m) :=
  local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩)

theorem lea32_local (r am) : Local (lea32 r am) :=
  local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩)

theorem and64_local (rex m) : Local (and64 rex m) :=
  local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩)

theorem xor64_local (rex m) : Local (xor64 rex m) :=
  local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩)

theorem or8_local (m) : Local (or8 m) :=
  local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩)

theorem or8X_local (rex m) : Local (or8X rex m) :=
  local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩)

theorem and_bits {n} (af : Bool) (x y : BitVec n) :
    (andSpec af x y).1 = x &&& y := rfl

theorem xor_bits {n} (af : Bool) (x y : BitVec n) :
    (xorSpec af x y).1 = x ^^^ y := rfl

theorem test_zero {n} (af : Bool) (x y : BitVec n) :
    condHolds 4 (testSpec af x y) = (x &&& y == 0) := rfl

end Kernel.Proofs.Direct.Form

namespace Kernel.Proofs.Direct
open X86 X86.Helpers X86.Machine X86Proofs

macro "family_step " site:term:max " with " "[" facts:term,* "]" : tactic => `(tactic|
  (reg_step $site with [
    Form.xor32X,Form.move32X,Form.test8,Form.legacyByte,byteRegGpr,
    Form.test32,Form.test32X,PrepMap.test32,PrepMap.test32X,
    Form.add32,Form.add32X,PrepMap.add32,PrepMap.add32X,
    Form.sub32,Form.sub32X,PrepMap.sub32,PrepMap.sub32X,
    Form.or32,Form.or32X,PrepPci.or32,PrepPci.or32X,
    Form.cmpReg32,Form.cmpReg32X,PrepMap.cmpReg32,PrepMap.cmpReg32X,
    Form.sub64,Form.imul64,UserMap.sub64,UserMap.imul64,UserMap.sub_value,UserMap.imul_value,
    Form.test8X,Form.cmpReg8X,Form.and8X,PrepCert.Form.testBytesX,
    PrepCert.Form.cmpBytesX,PrepCert.Form.andBytesX,
    Form.cmov32,Form.cmov32X,PrepMap.cmov32,PrepMap.cmov32X,
    Form.setByte,Form.setByteX,PrepCert.Form.setByte,PrepCert.Form.setByteX,
    Form.extendByte,PrepCert.Form.extendByte,PrepParams.byteWrite,PrepParams.byteAlu,
    Form.lea32,Form.lea32X,PrepMap.lea32,PrepMap.lea32X,leaSpec,
    Form.extendWord,Form.extendWordX,Form.extendByteX,Form.extendRegX,
    Form.and32,Form.and32X,Form.and64,Form.xor64,Form.regLogic,
    Form.or8,Form.or8X,Form.byteOr,Form.and_bits,Form.xor_bits,Form.test_zero,$facts,*]))

end Kernel.Proofs.Direct
