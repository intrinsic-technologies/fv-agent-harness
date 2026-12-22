import Kernel.Proofs.UserAccessEnterDecode
import Kernel.Proofs.UserAccessPopDecode

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxHeartbeats 300000

def stackPrimary : List (BitVec 8) :=
  stackPushRegs ++ stackPopRegs ++ [0x68,0x6a,0x8f,0xc8,0xc9]

theorem Opcode.stack [inst : Bindings] {i : Fin 16} {s : BusCpu} {c : Instruction_Context}
    {ip : Addr} {x : BitVec 8} {n j : Nat} {keep : Bool}
    (op : Opcode i s false c ip x n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (member : x ∈ stackPrimary) : PathReplay i s := by
  simp only [stackPrimary,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with (push | pop) | wide | byte | rfl | rfl | leave
  · exact (op.stackRegisters d extra (.inl push)).path
  · exact (op.stackRegisters d extra (.inr (.inl pop))).path
  · exact (op.stackImmediate d extra (.inl wide)).path
  · exact (op.stackImmediate d extra (.inr byte)).path
  · exact (op.popGroup d extra).path
  · exact (op.enter d extra).path
  · exact (op.stackRegisters d extra (.inr (.inr leave))).path

end Kernel.Proofs.Direct.UserInstr
