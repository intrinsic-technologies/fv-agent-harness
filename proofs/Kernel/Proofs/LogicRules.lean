import Kernel.Proofs.LocalForms
import X86Proofs.Instructions.Or.Generated.RR.Step
import X86Proofs.Instructions.Shl.Generated.R.Step

namespace Kernel.Proofs.Direct.Form
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 7000000

irq_rule X86Proofs.or_r64_r64_step
irq_rule X86Proofs.shl_r64_imm8_step

def or64 (rex m : UInt8) : Form where
  bytes := [rex,0x09,m]
  book := record 3 (.bits 1) (fun _ => false)
  guard := noGuard
  eval x sample :=
    let r := rmReg rex m
    let out := orSpec (oracleBit sample.oracle) (x.reg r) (x.reg (srcReg rex m))
    ⟨x.pc+3,x.put r out.1,out.2.store x.flags,.none⟩

theorem or64_ok (rex m : UInt8) (hr : RexWPrefix rex.toBitVec)
    (hm : modrmMod m = 3) : Verified (or64 rex m) := by
  intro inst _ _ s h _ hc _
  have a := h.armed
  have step := IRQ.Library.X86Proofs.or_r64_r64_step s a rex m hr hm
    (encodedAt h hc) hc.low
  let r := rmReg rex m
  let out := fun t : BusCpu => orSpec (oracleBit t.oracle) ((Operand.reg r : Operand 64).read t)
    ((Operand.reg (srcReg rex m)).read t)
  refine ⟨trivial,_,step,rfl,fixedPart_afterStep_writeOutputs s 3 r out 1 (BitVec.add s.RIP 3#64),
    advancePC a.ready _,?_,?_,rfl,.same⟩
  · change Vector.set s.GPR (gprIndex r)
      (mergeGPR 64 (out (afterFetches (beforeFetch s) 4)).1 s.GPR[gprIndex r]) = _
    unfold out; rw [mergeGPR_64,Operand.read_reg64,Operand.read_reg64]; rfl
  · change (out (afterFetches (beforeFetch s) 4)).2.store s.RFLAGS = _
    unfold out; rw [Operand.read_reg64,Operand.read_reg64]; rfl

def shl64 (rex m v : UInt8) : Form where
  bytes := [rex,0xc1,m,v]
  book := record 4 (.bits (shlOracleBits (shiftCount 64 v.toBitVec))) (fun _ => false)
  guard := noGuard
  eval x sample :=
    let r := rmReg rex m
    let c := shiftCount 64 v.toBitVec
    let out := shlSpec (StatusFlags.ofRFLAGS x.flags) (oracleBit sample.oracle)
      (shlOracleAF sample.oracle c) c (x.reg r)
    ⟨x.pc+4,x.put r out.1,out.2.store x.flags,.none⟩

theorem shl64_ok (rex m v : UInt8) (hr : RexWPrefix rex.toBitVec)
    (hm : modrmMod m = 3) (hu : modrmReg m = 4) : Verified (shl64 rex m v) := by
  intro inst _ _ s h _ hc _
  have a := h.armed
  have step := IRQ.Library.X86Proofs.shl_r64_imm8_step s a rex m v hr hm hu
    (encodedAt h hc) hc.low
  let r := rmReg rex m
  let c := shiftCount 64 v.toBitVec
  let out := fun t : BusCpu => shlSpec (StatusFlags.ofRFLAGS t.RFLAGS)
    (oracleBit t.oracle) (shlOracleAF t.oracle c) c ((Operand.reg r : Operand 64).read t)
  refine ⟨trivial,_,step,rfl,fixedPart_afterStep_writeOutputs s 4 r out (shlOracleBits c)
    (BitVec.add s.RIP 4#64),advancePC a.ready _,?_,?_,rfl,.same⟩
  · change Vector.set s.GPR (gprIndex r)
      (mergeGPR 64 (out (afterFetches (beforeFetch s) 5)).1 s.GPR[gprIndex r]) = _
    unfold out; rw [mergeGPR_64,Operand.read_reg64]; rfl
  · change (out (afterFetches (beforeFetch s) 5)).2.store s.RFLAGS = _
    unfold out; rw [Operand.read_reg64]; rfl

theorem or64_local (rex m) : Local (or64 rex m) :=
  local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩)

theorem shl64_local (rex m v) : Local (shl64 rex m v) :=
  local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩)

end Kernel.Proofs.Direct.Form
