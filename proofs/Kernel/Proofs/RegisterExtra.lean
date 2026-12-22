import Kernel.Proofs.DirectBytes
import X86Proofs.Instructions.Sub.Generated.Imm8.Step
import X86Proofs.Instructions.Imul.Generated.RRImm32.Step
import X86Proofs.Instructions.Shl.Generated.Cl.Step

namespace Kernel.Proofs.Direct.Form
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 9000000

irq_rule X86Proofs.mov_r32_imm32_rex_step
irq_rule X86Proofs.sub_r64_imm8_step
irq_rule X86Proofs.imul_r_r_imm32_step
irq_rule X86Proofs.shl_r64_cl_step

def imm32X (rex op : UInt8) (v : BitVec 32) : Form :=
  assign (rex :: op :: immBytes 32 v) (extendedReg rex op) fun _ => v

theorem imm32X_ok (rex op : UInt8) (v : BitVec 32)
    (hr : RexNoWPrefix rex.toBitVec) (hop : MovImmOpcode op) : Verified (imm32X rex op v) := by
  apply assign_ok (.inr rfl)
  intro _ s h hc lo
  exact IRQ.Library.X86Proofs.mov_r32_imm32_rex_step s h rex op hr hop v hc lo

def subImm8 (rex m : UInt8) (v : BitVec 8) : Form :=
  alu (rex :: 0x83 :: m :: immBytes 8 v) (rmReg rex m) 0 fun x _ =>
    subSpec (x.reg (rmReg rex m)) (v.signExtend 64)

theorem subImm8_ok (rex m : UInt8) (v : BitVec 8) (hr : RexWPrefix rex.toBitVec)
    (hm : modrmMod m = 3) (hu : modrmReg m = 5) : Verified (subImm8 rex m v) := by
  apply alu_ok (.inl rfl)
  intro _ s h hc lo
  have step := IRQ.Library.X86Proofs.sub_r64_imm8_step s h rex m v hr hm hu hc lo
  simp only [Operand.read_reg64] at step
  exact step

def mulImm32 (rex m : UInt8) (v : BitVec 32) : Form :=
  alu (rex :: 0x69 :: m :: immBytes 32 v) (srcReg rex m) 4 fun x q =>
    imulSpec (fun i => oracleBit (oracleSkip q i)) (x.reg (rmReg rex m)) (v.signExtend 64)

theorem mulImm32_ok (rex m : UInt8) (v : BitVec 32) (hr : RexWPrefix rex.toBitVec)
    (hm : modrmMod m = 3) : Verified (mulImm32 rex m v) := by
  apply aluInput_ok (.inl rfl)
  intro _ s h hc lo
  have sc := scanContext_rex s.DS (PrefixSegments.ofState s) hr.rexPrefix
  have step := IRQ.Library.X86Proofs.imul_r_r_imm32_step s h [rex]
    (by simpa using hr.rexPrefix.scanPrefix) (by simp) 64 (.inl rfl)
    (by rw [sc]; exact hr.operand_size s.DS)
    (by rw [sc]; rfl) (by rw [sc]; rfl) m hm v hc lo
  simp only [sc,Operand.read_reg64] at step
  exact step

def shiftCL (rex m : UInt8) : Form where
  bytes := [rex,0xd3,m]
  book := record 3 (.variableBits fun regs =>
    shlOracleBits (shiftCount 64 (regs[1].setWidth 8))) (fun _ => false)
  guard := noGuard
  eval x sample :=
    let r := rmReg rex m
    let c := shiftCount 64 (x.regs[1].setWidth 8)
    let out := shlSpec (StatusFlags.ofRFLAGS x.flags) (oracleBit sample.oracle)
      (shlOracleAF sample.oracle c) c (x.reg r)
    ⟨x.pc+3,x.put r out.1,out.2.store x.flags,.none⟩

theorem shiftCL_ok (rex m : UInt8) (hr : RexWPrefix rex.toBitVec)
    (hm : modrmMod m = 3) (hu : modrmReg m = 4) : Verified (shiftCL rex m) := by
  intro inst _ _ s h _ hc _
  have a := h.armed
  have step := IRQ.Library.X86Proofs.shl_r64_cl_step s a rex m hr hm hu
    (encodedAt h hc) hc.low
  let r := rmReg rex m
  let c := shiftCount 64 ((Operand.reg 1 : Operand 8).read s)
  let out := fun t : BusCpu => shlSpec (StatusFlags.ofRFLAGS t.RFLAGS)
    (oracleBit t.oracle) (shlOracleAF t.oracle c) c ((Operand.reg r : Operand 64).read t)
  refine ⟨trivial,_,step,rfl,fixedPart_afterStep_writeOutputs s 3 r out (shlOracleBits c)
    (BitVec.add s.RIP 3#64),advancePC a.ready _,?_,?_,rfl,.same⟩
  · change Vector.set s.GPR (gprIndex r)
      (mergeGPR 64 (out (afterFetches (beforeFetch s) 4)).1 s.GPR[gprIndex r]) = _
    unfold out; rw [mergeGPR_64,Operand.read_reg64]; rfl
  · change (out (afterFetches (beforeFetch s) 4)).2.store s.RFLAGS = _
    unfold out; rw [Operand.read_reg64]; rfl

theorem sub_value {n} (x y : BitVec n) : (subSpec x y).1 = x-y := rfl
theorem mul_value {n} (f : Nat → Bool) (x y : BitVec n) :
    (imulSpec f x y).1 = x*y := by simp [imulSpec,BitVec.ofInt_mul]

end Kernel.Proofs.Direct.Form
