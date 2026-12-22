import Kernel.Proofs.UserInstrMemory
import Kernel.Proofs.UserInstrBswap
import X86Proofs.Instructions.Bsr.Operation
import X86Proofs.Instructions.Lzcnt.Operation
import X86Proofs.Instructions.Imul.Operation

namespace Kernel.Proofs.Direct.UserInstr.Multiply
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

inductive Kind where
  | forward
  | reverse
  | count
  | product
  | immediate

def finish (kind : Kind) (size : Int) (dst : BitVec 5)
    (x y : BitVec size.toNat) : Prefix.SM Unit :=
  match kind with
  | .forward => do
    let (out, write) ← Instructions.Operations.BSF size x
    if write then Write_GPR (size := size) dst out
  | .reverse => do
    let (out, write) ← Instructions.Operations.BSR size x
    if write then Write_GPR (size := size) dst out
  | .count => do
    let out ← Instructions.Operations.LZCNT size x
    Write_GPR (size := size) dst out
  | .product => do
    let out ← Instructions.Operations.IMUL_SINGLE size y x
    Write_GPR (size := size) dst out
  | .immediate => do
    let out ← Instructions.Operations.IMUL_SINGLE size x y
    Write_GPR (size := size) dst out

structure Value (n : Nat) where
  out : BitVec n
  write : Bool
  flags : StatusFlags
  oracle : Runtime.Oracle

def value {n : Nat} (kind : Kind) (x y : BitVec n) (o : Runtime.Oracle) : Value n :=
  let u := fun i => oracleBit (oracleSkip o i)
  match kind with
  | .forward => ⟨(bsfSpec x).1,x != 0,(bsfSpec x).2,oracleSkip o (if x = 0 then n else 0)⟩
  | .reverse => ⟨(bsrSpec x).1,x != 0,(bsrSpec x).2,oracleSkip o (if x = 0 then n else 0)⟩
  | .count => ⟨(lzcntSpec u x).1,true,(lzcntSpec u x).2,oracleSkip o 4⟩
  | .product => ⟨(imulSpec u y x).1,true,(imulSpec u y x).2,oracleSkip o 4⟩
  | .immediate => ⟨(imulSpec u x y).1,true,(imulSpec u x y).2,oracleSkip o 4⟩

def Value.regs {n : Nat} (v : Value n) (dst : BitVec 5) (z : BusCpu) : Runtime.Array 32 Addr :=
  if v.write then Vector.set z.GPR (gprIndex dst) (mergeGPR n v.out z.GPR[gprIndex dst])
  else z.GPR

def Value.apply {n : Nat} (v : Value n) (dst : BitVec 5) (z : BusCpu) : BusCpu :=
  { z with oracle := v.oracle, RFLAGS := v.flags.store z.RFLAGS, GPR := v.regs dst z }

private theorem finishNat (kind : Kind) (z : BusCpu) (mode : In64BitMode z)
    (dst : BitVec 5) (n : Nat) (hn : n = 16 ∨ n = 32 ∨ n = 64) (x y : BitVec n) :
    (finish kind n dst x y).run z = (.ok (),(value kind x y z.oracle).apply dst z) := by
  have width : (n : Int) = 8 ∨ (n : Int) = 16 ∨ (n : Int) = 32 ∨ (n : Int) = 64 := by omega
  cases kind <;> unfold finish
  · spec_bind_with (bsf_operation z n hn x)
    by_cases hx : x = 0
    · subst x
      simp only [value,Value.apply,Value.regs,bne_self_eq_false,Bool.false_eq_true,↓reduceIte]
      rfl
    · simp only [value,Value.apply,Value.regs,bne_iff_ne.mpr hx,hx,↓reduceIte]
      exact writeGPR_run _ _ _ width _ (mode.of_cs_lma_eq rfl rfl)
  · spec_bind_with (bsr_operation z n hn x)
    by_cases hx : x = 0
    · subst x
      simp only [value,Value.apply,Value.regs,bne_self_eq_false,Bool.false_eq_true,↓reduceIte]
      rfl
    · simp only [value,Value.apply,Value.regs,bne_iff_ne.mpr hx,hx,↓reduceIte]
      exact writeGPR_run _ _ _ width _ (mode.of_cs_lma_eq rfl rfl)
  · spec_bind_with (lzcnt_operation z n hn x)
    exact writeGPR_run _ _ _ width _ (mode.of_cs_lma_eq rfl rfl)
  · spec_bind_with (imul_operation z n hn y x)
    exact writeGPR_run _ _ _ width _ (mode.of_cs_lma_eq rfl rfl)
  · spec_bind_with (imul_operation z n hn x y)
    exact writeGPR_run _ _ _ width _ (mode.of_cs_lma_eq rfl rfl)

theorem finishRun (kind : Kind) (z : BusCpu) (mode : In64BitMode z)
    (dst : BitVec 5) (N : Int) (width : N = 16 ∨ N = 32 ∨ N = 64)
    (x y : BitVec N.toNat) :
    (finish kind N dst x y).run z = (.ok (),(value kind x y z.oracle).apply dst z) := by
  obtain ⟨n,rfl⟩ : ∃ n : Nat, N = n := ⟨N.toNat,by omega⟩
  exact finishNat kind z mode dst n (by omega) x y

variable [inst : Bindings] {i : Fin 16} {s : BusCpu} {n j : Nat} {ip : Addr}
  {c : Instruction_Context} {keep esc : Bool} {byte : BitVec 8}

theorem completed (op : Opcode i s esc c ip byte n j keep) (d : DecoderState inst i s)
    (kind : Kind) (dst : BitVec 5) (x y : BitVec c.operand_size.toNat)
    (a : Addr) (can : Canonical a) (o : Runtime.Oracle) (events : List String)
    (run : ∀ z, Prefix.Variant i s z → (decoder esc ip c).run (afterFetches z n) =
      some ((finish kind c.operand_size dst x y).run
        {(MemEffect.mk o events []).apply z with Next_IP := a})) : PathReplay i s := by
  let v := value kind x y o
  let u := {Regs.linear s a (v.flags.store s.RFLAGS) with regs := v.regs dst s}
  let eff := MemEffect.mk v.oracle events []
  have hc : UserAccess.Confined i eff.stores := by
    intro _ hit
    contradiction
  refine (op.memory d u (.status _ v.flags) eff hc (.straight rfl can) ?_).path
  intro z hz
  have mode : In64BitMode {(MemEffect.mk o events []).apply z with Next_IP := a} :=
    (d.mode.after hz j).of_cs_lma_eq rfl rfl
  rw [run z hz,finishRun kind _ mode _ _ op.legacy.operand]
  obtain ⟨_,_,_,_,rfl⟩ := hz
  rfl

end Kernel.Proofs.Direct.UserInstr.Multiply
