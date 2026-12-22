import Kernel.Proofs.UserRunAluForm
import Kernel.Proofs.UserAccessChain
import Kernel.Proofs.UserInstrHint
import Kernel.Proofs.UserInstrBswap

namespace Kernel.Proofs.Direct.UserInstr.AluSource
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open AluImm (Kind)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

def Width (w : Int) : Prop := w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64

structure Registers where
  size : Int
  operand : BitVec 5 → Operand size.toNat
  read : BitVec 5 → Prefix.SM (BitVec size.toNat)
  write : BitVec 5 → BitVec size.toNat → Prefix.SM Unit

def bytes (c : Instruction_Context) : Registers :=
  ⟨8,fun r => .gpr8 r (byteRex c),fun r => Read_GPR8 r (byteRex c),
    fun r => Write_GPR8 r (byteRex c)⟩

def wide (c : Instruction_Context) : Registers :=
  ⟨c.operand_size,.reg,fun r => Read_GPR r c.operand_size,Write_GPR (size := c.operand_size)⟩

structure Valid (f : Registers) : Prop where
  width : Width f.size
  reg : ∀ r, ∃ idx, f.operand r = .reg idx ∨ f.operand r = .regHigh idx
  read : ∀ (z : BusCpu) r, In64BitMode z →
    (f.read r).run z = (.ok ((f.operand r).read z),z)
  write : ∀ (z : BusCpu) r v, In64BitMode z →
    (f.write r v).run z = (.ok (),(f.operand r).write z v)

theorem Valid.bytes (c : Instruction_Context) : Valid (bytes c) := by
  refine ⟨.inl rfl,?_,fun z r m => readGPR8_run_gpr8 z r _ m,
    fun z r v m => writeGPR8_run_gpr8 z r _ v m⟩
  intro r
  simp only [AluSource.bytes,Operand.gpr8]
  split
  · exact ⟨_,.inr rfl⟩
  · exact ⟨_,.inl rfl⟩

theorem Valid.wide {s : BusCpu} {c : Instruction_Context} (h : Prefix.Legacy s c) :
    Valid (wide c) := by
  have sz := h.operand
  exact ⟨.inr sz,fun r => ⟨r,.inl rfl⟩,
    fun z r m => readGPR_run z r c.operand_size (by omega) (by omega) m,
    fun z r v m => writeGPR_run z r c.operand_size (.inr sz) v m⟩

theorem Valid.same {f : Registers} (valid : Valid f) (r : BitVec 5) {s t : BusCpu}
    (h : s.GPR = t.GPR) : (f.operand r).read s = (f.operand r).read t := by
  obtain ⟨idx,reg | reg⟩ := valid.reg r <;> simp only [reg,Operand.read,h]

def execute (kind : Kind) (w : Int) (write : BitVec w.toNat → Prefix.SM Unit)
    (x y : BitVec w.toNat) : Prefix.SM Unit :=
  match kind with
  | .add => do write (← Instructions.Operations.ADD w x y)
  | .bitOr => do write (← Instructions.Operations.OR w x y)
  | .adc => do write (← Instructions.Operations.ADC w x y)
  | .sbb => do write (← Instructions.Operations.SBB w x y)
  | .bitAnd => do write (← Instructions.Operations.AND w x y)
  | .sub => do write (← Instructions.Operations.SUB w x y)
  | .bitXor => do write (← Instructions.Operations.XOR w x y)
  | .cmp => Instructions.Operations.CMP w x y
  | .test => Instructions.Operations.TEST w x y

def gprWrite {w : Nat} (dst : Operand w) (g : Runtime.Array 32 Addr) (v : BitVec w) :
    Runtime.Array 32 Addr :=
  match dst with
  | .reg r => Vector.set g (gprIndex r) (mergeGPR w v g[gprIndex r])
  | .regHigh r => Vector.set g (gprIndex r) (X86.Runtime.setSlice g[gprIndex r] 8 w v)
  | _ => g

def applyResult {w : Nat} (dst : Operand w) (out : AluImm.Result w) (s : BusCpu) : BusCpu :=
  match out with
  | .write val bits => dst.write (setFlags {s with oracle := oracleSkip s.oracle bits} val.2) val.1
  | .flags val bits => setFlags {s with oracle := oracleSkip s.oracle bits} val

private theorem executeNat (kind : Kind) (w : Nat) (size : w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64)
    (dst : Operand w) (write : BitVec w → Prefix.SM Unit)
    (wr : ∀ z v, In64BitMode z → (write v).run z = (.ok (),dst.write z v))
    (x y : BitVec w) (s : BusCpu) (m : In64BitMode s) :
    (execute kind w write x y).run s = (.ok (),applyResult dst
      (kind.eval x y (StatusFlags.ofRFLAGS s.RFLAGS).CF (oracleBit s.oracle)) s) := by
  cases kind <;> simp only [execute,Kind.eval,applyResult]
  · spec_bind_with (add_operation s w size x y)
    exact wr _ _ (m.of_cs_lma_eq rfl rfl)
  · spec_bind_with (or_operation s w size x y)
    exact wr _ _ (m.of_cs_lma_eq rfl rfl)
  · spec_bind_with (adc_operation s w size x y)
    exact wr _ _ (m.of_cs_lma_eq rfl rfl)
  · spec_bind_with (sbb_operation s w size x y)
    exact wr _ _ (m.of_cs_lma_eq rfl rfl)
  · spec_bind_with (and_operation s w size x y)
    exact wr _ _ (m.of_cs_lma_eq rfl rfl)
  · spec_bind_with (sub_operation s w size x y)
    exact wr _ _ (m.of_cs_lma_eq rfl rfl)
  · spec_bind_with (xor_operation s w size x y)
    exact wr _ _ (m.of_cs_lma_eq rfl rfl)
  · exact cmp_operation s w size x y
  · exact test_operation s w size x y

theorem executeRun (kind : Kind) (w : Int) (size : Width w) (dst : Operand w.toNat)
    (write : BitVec w.toNat → Prefix.SM Unit)
    (wr : ∀ z v, In64BitMode z → (write v).run z = (.ok (),dst.write z v))
    (x y : BitVec w.toNat) (s : BusCpu) (m : In64BitMode s) :
    (execute kind w write x y).run s = (.ok (),applyResult dst
      (kind.eval x y (StatusFlags.ofRFLAGS s.RFLAGS).CF (oracleBit s.oracle)) s) := by
  unfold Width at size
  obtain ⟨n,rfl⟩ : ∃ n : Nat, w = n := ⟨w.toNat,by omega⟩
  exact executeNat kind n (by omega) dst write wr x y s m

end Kernel.Proofs.Direct.UserInstr.AluSource
