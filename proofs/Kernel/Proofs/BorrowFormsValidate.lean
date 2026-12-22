import X86Proofs.Instructions.Sub.Generated.Imm8.Step
import Kernel.Proofs.PrepMapRegs
import Kernel.Proofs.PrepParamsByteRegs

namespace Kernel.Proofs.Direct.Borrow
open X86 X86.Helpers X86.Machine X86Proofs
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

irq_rule X86Proofs.or_r32_imm8_step
irq_rule X86Proofs.sub_r32_imm8_step
irq_rule X86Proofs.and_r8_r8_step

def or32Imm8 (m : UInt8) (v : BitVec 8) : Form :=
  Form.alu (0x83 :: m :: immBytes 8 v) (gprNumber 0 0 (modrmRm m)) 1 fun x q =>
    orSpec (oracleBit q) ((x.reg (gprNumber 0 0 (modrmRm m))).setWidth 32) (v.signExtend 32)

theorem or32Imm8_ok (m : UInt8) (v : BitVec 8) (hm : modrmMod m = 3) (hu : modrmReg m = 1) :
    Verified (or32Imm8 m v) := by
  apply Form.alu_ok (.inr rfl)
  intro _ s h hc lo
  exact IRQ.Library.X86Proofs.or_r32_imm8_step s h m v hm hu hc lo

def sub32Imm8 (m : UInt8) (v : BitVec 8) : Form :=
  Form.alu (0x83 :: m :: immBytes 8 v) (gprNumber 0 0 (modrmRm m)) 0 fun x _ =>
    subSpec ((x.reg (gprNumber 0 0 (modrmRm m))).setWidth 32) (v.signExtend 32)

theorem sub32Imm8_ok (m : UInt8) (v : BitVec 8) (hm : modrmMod m = 3) (hu : modrmReg m = 5) :
    Verified (sub32Imm8 m v) := by
  apply Form.alu_ok (.inr rfl)
  intro _ s h hc lo
  exact IRQ.Library.X86Proofs.sub_r32_imm8_step s h m v hm hu hc lo

def andBytes (m : UInt8) : Form :=
  PrepParams.byteAlu [0x20,m] (gprNumber 0 0 (modrmRm m)) 1 fun x q =>
    andSpec (oracleBit q) ((x.reg (gprNumber 0 0 (modrmRm m))).setWidth 8)
      ((x.reg (gprNumber 0 0 (modrmReg m))).setWidth 8)

theorem andBytes_ok (m : UInt8) (hm : modrmMod m = 3)
    (hs : (modrmReg m).toNat < 4) (hd : (modrmRm m).toNat < 4) : Verified (andBytes m) := by
  apply PrepParams.RegStep.direct
  apply PrepParams.aluRaw
  intro _ _ _ _ _ _ s _ h hc lo
  exact IRQ.Library.X86Proofs.and_r8_r8_step s h m hm hs hd hc lo

theorem ip208c14 : Site 0x208c14 (andBytes 0xc2) :=
  ⟨andBytes_ok _ rfl (by decide) (by decide),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip208c1d : Site 0x208c1d (Form.inc32 0xc1) :=
  ⟨Form.inc32_ok _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip208c1f : Site 0x208c1f (Form.cmp32 0xf9 6) :=
  ⟨Form.cmp32_ok _ _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip208c22 : Site 0x208c22 (Form.jcc 5 0xed) :=
  ⟨Form.jcc_ok _ _,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

end Kernel.Proofs.Direct.Borrow
