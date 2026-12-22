import Kernel.Proofs.Registers
import X86Proofs.Instructions.Rol.Generated.R.Step
import X86Proofs.Instructions.Shr.Generated.Cl.Step

namespace Kernel.Proofs.Direct.RandomRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

irq_rule X86Proofs.rol_r32_imm8_step
irq_rule X86Proofs.rol_r32_imm8_rex_step
irq_rule X86Proofs.shr_r32_cl_step

def rol32 (m imm : UInt8) : Form :=
  let r := gprNumber 0 0 (modrmRm m)
  let c := shiftCount 32 imm.toBitVec
  Form.alu [0xc1,m,imm] r (rolOracleBits c) fun x q =>
    rolSpec (StatusFlags.ofRFLAGS x.flags) (oracleBit q) c ((x.reg r).setWidth 32)

theorem rol32_ok (m imm : UInt8) (hm : modrmMod m = 3) (hr : modrmReg m = 0) :
    Verified (rol32 m imm) := by
  apply Form.alu_ok (.inr rfl)
  intro _ s h hc lo
  exact IRQ.Library.X86Proofs.rol_r32_imm8_step s h m imm hm hr hc lo

def rol32X (rex m imm : UInt8) : Form :=
  let r := rmReg rex m
  let c := shiftCount 32 imm.toBitVec
  Form.alu [rex,0xc1,m,imm] r (rolOracleBits c) fun x q =>
    rolSpec (StatusFlags.ofRFLAGS x.flags) (oracleBit q) c ((x.reg r).setWidth 32)

theorem rol32X_ok (rex m imm : UInt8) (hx : RexNoWPrefix rex.toBitVec)
    (hm : modrmMod m = 3) (hr : modrmReg m = 0) : Verified (rol32X rex m imm) := by
  apply Form.alu_ok (.inr rfl)
  intro _ s h hc lo
  exact IRQ.Library.X86Proofs.rol_r32_imm8_rex_step s h rex m imm hx hm hr hc lo

def shrCL32 (m : UInt8) : Form where
  bytes := [0xd3,m]
  book := record 2 (.variableBits (fun rs =>
    shrOracleBits (shiftCount 32 (rs[1].setWidth 8)))) (fun _ => false)
  guard := noGuard
  eval x q :=
    let r := gprNumber 0 0 (modrmRm m)
    let c := shiftCount 32 (x.regs[1].setWidth 8)
    let out := shrSpec (StatusFlags.ofRFLAGS x.flags) (oracleBit q.oracle)
      (shrOracleAF q.oracle c) c ((x.reg r).setWidth 32)
    ⟨x.pc + 2,x.put r (out.1.setWidth 64),out.2.store x.flags,.none⟩

theorem shrCL32_ok (m : UInt8) (hm : modrmMod m = 3) (hr : modrmReg m = 5) :
    Verified (shrCL32 m) := by
  intro inst _ _ s h _ hc _
  have step := IRQ.Library.X86Proofs.shr_r32_cl_step s h.armed m hm hr (encodedAt h hc) hc.low
  let r := gprNumber 0 0 (modrmRm m)
  let c := shiftCount 32 ((Operand.reg 1 : Operand 8).read s)
  let out := fun t : BusCpu => shrSpec (StatusFlags.ofRFLAGS t.RFLAGS)
    (oracleBit t.oracle) (shrOracleAF t.oracle c) c ((Operand.reg r : Operand 32).read t)
  exact ⟨trivial,_,step,rfl,fixedPart_afterStep_writeOutputs s 2 r out (shrOracleBits c)
    (BitVec.add s.RIP 2#64),advancePC h.armed.ready _,rfl,rfl,rfl,.same⟩

theorem ip206c5e : Site 0x206c5e (shrCL32 0xee) :=
  ⟨shrCL32_ok _ rfl rfl,Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

end Kernel.Proofs.Direct.RandomRun
