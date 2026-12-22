import Kernel.Proofs.RegisterMoves
import Kernel.Proofs.RegisterLogic
import Kernel.Proofs.RegisterArith
import Kernel.Proofs.DirectWide
import Kernel.Proofs.ExtendedStack

namespace Kernel.Proofs.Direct
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2800000

theorem Cert.load64Rip {n : Nat} {Q : View → Prop} {x : View} {pc : Addr} {d : BitVec 32}
    {rex : UInt8} {r : BitVec 3} (site : Site pc (Form.load64 rex r (.rip d))) (a next : Addr)
    (hd : pc+7+d.signExtend 64 = a) (hf : pc+7 = next)
    (ip : x.pc = pc) (safe : Inside Inputs a 8)
    (cont : Cert n ⟨next,x.put (Form.operandReg rex r) (memLoad x.ram a 64),x.flags,x.ram⟩ Q) :
    Cert (n+1) x Q := by
  refine .issue site ip ?_ fun _ => ?_
  · change Inside Inputs (x.pc+7+d.signExtend 64) 8
    rw [ip,hd]; exact safe
  · change Cert n ⟨x.pc+7,x.put (Form.operandReg rex r)
        (memLoad x.ram (x.pc+7+d.signExtend 64) 64),x.flags,x.ram⟩ Q
    rw [ip,hd,hf]; exact cont

namespace Form

theorem shr_value (old : StatusFlags) (of af : Bool) (c : Nat) (x : Addr) :
    (shrSpec old of af c x).1 = x >>> c := rfl

theorem shr_equal (old : StatusFlags) (of af : Bool) (c : Nat) (x : Addr) :
    condHolds 4 (shrSpec old of af c x).2 =
      if c = 0 then old.ZF else ((x >>> c) == 0) := by
  by_cases z : c = 0
  · simp only [z,shrSpec,ite_true]; rfl
  · simp only [shrSpec,z,ite_false]; rfl

theorem test_equal (af : Bool) (x : Addr) :
    condHolds 4 (testSpec af x x) = (x == 0) := by
  change (x &&& x == 0) = _
  rw [BitVec.and_self]

theorem inc_value {n} (f : StatusFlags) (x : BitVec n) : (incSpec f x).1 = x + 1 := rfl
theorem add_value {n} (x y : BitVec n) : (addSpec x y).1 = x + y := rfl
theorem or_value {n} (af : Bool) (x y : BitVec n) : (orSpec af x y).1 = x ||| y := rfl
theorem xor_self {n} (af : Bool) (x : BitVec n) : (xorSpec af x x).1 = 0 := by
  change x ^^^ x = (0 : BitVec n)
  exact BitVec.xor_self

theorem high_zero (x : Addr) (h : x.toNat < 2^32) : x >>> 32 = 0 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
  exact Nat.div_eq_of_lt h

end Form

macro "direct_regs " "[" facts:term,* "]" : tactic => `(tactic|
  simp (disch := first | decide +kernel | assumption)
    [$[$facts:term],*,Form.assign,Form.alu,Form.flagOp,Form.operandReg,
     Form.move32,Form.imm64,Form.signed32,Form.lea,Form.cmov64,
     Form.test64,Form.shr64,Form.orImm8,Form.orImm32,Form.add64,
     Form.addImm32,Form.cmpImm32,Form.cmp32,Form.inc64,Form.inc32,
     Form.pushX,Form.popX,Form.nop1,Form.extendedReg,
     noGuard,Effect.apply,Write.ram,View.sp,View.put,View.ea,View.reg,rmReg,srcReg,
     gprNumber,opcodeReg,modrmRm,modrmReg,rexB,rexR,AddrMode.tail,Disp.value,Disp.bytes,
     immBytes_length,Vector.getElem_set,Form.overwrite,Form.shr_value,Form.shr_equal,
     Form.test_equal,Form.inc_value,Form.add_value,Form.or_value,Form.xor_self,
     shiftCount,cmovSpec,Form.high_zero,read_back,read_past])

macro "reg_step " site:term:max " with " "[" facts:term,* "]" : tactic => `(tactic|
  (refine Cert.issue $site ?_ ?_ (fun _ => ?_)
   case refine_1 => first | rfl | (direct_regs [$facts,*]; done)
   all_goals try direct_regs [$facts,*]))

end Kernel.Proofs.Direct
