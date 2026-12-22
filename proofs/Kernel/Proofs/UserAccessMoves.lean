import Kernel.Proofs.UserAccessMoveBasic
import Kernel.Proofs.UserAccessMoveSizes
import Kernel.Proofs.UserAccessMoveGroup
import Kernel.Proofs.UserAccessMoveNT

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec UserAccess
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option pp.structureInstances false
set_option pp.maxSteps 350

variable [inst : Bindings] {s : BusCpu} {i : Fin 16} {ip : Addr} {c : Instruction_Context}
  {x b : BitVec 8} {n j : Nat} {keep esc : Bool}

def movesPrimary : List (BitVec 8) := [0x86,0x87,0x88,0x89,0x8A,0x8B,0x8D,0x63,0xC6,0xC7]
def movesEscape : List (BitVec 8) := [0xB6,0xB7,0xBE,0xBF,0xC3]

theorem Opcode.moves (op : Opcode i s esc c ip x n j keep)
    (d : DecoderState inst i s) (extra : OperandState s)
    (member : x ∈ (if esc then movesEscape else movesPrimary)) : PathReplay i s := by
  cases esc
  · simp only [movesPrimary,Bool.false_eq_true,↓reduceIte,List.mem_cons,
      List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact op.move86 d extra
    · exact op.move87 d extra
    · exact op.move88 d extra
    · exact op.move89 d extra
    · exact op.move8A d extra
    · exact op.move8B d extra
    · exact op.move8D d
    · exact op.move63 d extra
    · exact op.moveC6 d extra
    · exact op.moveC7 d extra
  · simp only [movesEscape,↓reduceIte,List.mem_cons,
      List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl
    · exact op.moveB6 d extra
    · exact op.moveB7 d extra
    · exact op.moveBE d extra
    · exact op.moveBF d extra
    · exact op.moveC3 d extra

end Kernel.Proofs.Direct.UserInstr
