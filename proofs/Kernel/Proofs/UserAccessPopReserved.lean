import Kernel.Proofs.UserAccessLinear
import Kernel.Proofs.UserInstrVex

namespace Kernel.Proofs.Direct.UserAccess
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option pp.structureInstances false
set_option pp.maxSteps 360

variable {s t : BusCpu} {ip : Addr} {x : BitVec 8}

private theorem reserved (c : Instruction_Context) (reg : x.extractLsb' 3 3 ≠ 0#3) :
    Select_Legacy_0_Opcode_8F c true x = .ok 0 := by
  simp [Select_Legacy_0_Opcode_8F,x86_runtime,pure,Except.pure,reg,HAnd.hAnd,AndOp.and,strictAnd]

variable [inst : Bindings]

theorem popReserved (c : Instruction_Context) (mode : In64BitMode t)
    (read : (Mem_Fetch (ip + 1#64) 8).run s = (.ok x,t))
    (reg : x.extractLsb' 3 3 ≠ 0#3) :
    (Decode_Legacy_0_Opcode_8F ip c).run s = (.error UserInstr.Prefix.ud,t) := by
  have cases3 : ∀ r : BitVec 3, r ≠ 0 → r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨
      r = 5 ∨ r = 6 ∨ r = 7 := by decide
  unfold Decode_Legacy_0_Opcode_8F
  spec_bind_rfl
  spec_bind_with read
  spec_bind_with mode
  spec_bind_with (liftM_run_of_ok (reserved c reg) t)
  simp only [Int.reduceBEq,Bool.false_eq_true,↓reduceIte,x86_runtime]
  rcases cases3 _ reg with eq|eq|eq|eq|eq|eq|eq <;>
    simp only [eq] <;> spec_run [In_64Bit_Mode => mode]

theorem popModFault (c : Instruction_Context) {e : Fault}
    (read : (Mem_Fetch (ip + 1#64) 8).run s = (.error e,t)) :
    (Decode_Legacy_0_Opcode_8F ip c).run s = (.error e,t) := by
  unfold Decode_Legacy_0_Opcode_8F
  spec_bind_rfl
  exact specM_bind_run_error _ _ read

end Kernel.Proofs.Direct.UserAccess
