import Kernel.Proofs.RegisterExtra
import X86Proofs.Instructions.Div.Generated.R.Step

namespace Kernel.Proofs.Direct.Form
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 7000000

irq_rule X86Proofs.div_r64_step

def div64 (rex m : UInt8) : Form where
  bytes := [rex,0xf7,m]
  book := record 3 (.bits 6) (fun _ => false)
  guard x := DivDefined (x.reg 2 ++ x.reg 0) (x.reg (rmReg rex m))
  eval x q :=
    let out := divSpec (fun i => oracleBit (oracleSkip q.oracle i))
      (x.reg 2 ++ x.reg 0) (x.reg (rmReg rex m))
    ⟨x.pc+3,Vector.set (x.put 2 out.2.1) (gprIndex 0) out.1,out.2.2.store x.flags,.none⟩

theorem div64_ok (rex m : UInt8) (hr : RexWPrefix rex.toBitVec)
    (hm : modrmMod m = 3) (hu : modrmReg m = 6) : Verified (div64 rex m) := by
  intro inst _ _ s h _ hc g
  have a := h.armed
  have step := IRQ.Library.X86Proofs.div_r64_step s a rex m hr hm hu
    (encodedAt h hc) hc.low (by simp only [Operand.read_reg64]; exact g)
  simp only [Operand.read_reg64] at step
  let out := fun t : BusCpu => divSpec (fun i => oracleBit (oracleSkip t.oracle i))
    ((project t).reg 2 ++ (project t).reg 0) ((project t).reg (rmReg rex m))
  refine ⟨trivial,_,step,rfl,fixedPart_afterStep_writePairOutputs s 3 2 0
    (fun t => (out t).2.1) (fun t => (out t).1) (fun t => (out t).2.2) 6 (BitVec.add s.RIP 3#64),
    advancePC a.ready _,?_,rfl,rfl,.same⟩
  let r := out (afterFetches (beforeFetch s) 4)
  let mid := Vector.set s.GPR (gprIndex 2) (mergeGPR 64 r.2.1 s.GPR[gprIndex 2])
  change Vector.set mid (gprIndex 0) (mergeGPR 64 r.1 mid[gprIndex 0]) = _
  rw [mergeGPR_64]
  unfold mid
  rw [mergeGPR_64]
  rfl

theorem div64_local (rex m) : Local (div64 rex m) :=
  local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩)

theorem div64_zero_high (x d : Addr) (hd : d ≠ 0) : DivDefined (0#64 ++ x) d := by
  refine ⟨hd,?_⟩
  rw [toNat_append_eq]
  simpa using Nat.lt_of_le_of_lt (Nat.div_le_self x.toNat d.toNat) x.isLt

theorem div64_quot (u : Nat → Bool) (x d : Addr) :
    (divSpec u (0#64 ++ x) d).1 = x / d := by
  change BitVec.ofNat 64 ((0#64 ++ x).toNat / d.toNat) = _
  rw [toNat_append_eq,show (0#64).toNat = 0 from rfl,Nat.zero_mul,Nat.zero_add]
  rw [← BitVec.toNat_udiv,BitVec.ofNat_toNat]
  simp

theorem div64_rem (u : Nat → Bool) (x d : Addr) :
    (divSpec u (0#64 ++ x) d).2.1 = x % d := by
  change BitVec.ofNat 64 ((0#64 ++ x).toNat % d.toNat) = _
  rw [toNat_append_eq,show (0#64).toNat = 0 from rfl,Nat.zero_mul,Nat.zero_add]
  rw [← BitVec.toNat_umod,BitVec.ofNat_toNat]
  simp

abbrev imul64Imm32 (rex m : UInt8) (v : BitVec 32) := mulImm32 rex m v

theorem imul64Imm32_ok (rex m : UInt8) (v : BitVec 32) (hr : RexWPrefix rex.toBitVec)
    (hm : modrmMod m = 3) : Verified (imul64Imm32 rex m v) :=
  mulImm32_ok rex m v hr hm

theorem imul64Imm32_local (rex m v) : Local (imul64Imm32 rex m v) :=
  local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩)

theorem imul64_value (u : Nat → Bool) (x y : Addr) :
    (imulSpec u x y).1 = x * y := mul_value u x y

end Kernel.Proofs.Direct.Form
