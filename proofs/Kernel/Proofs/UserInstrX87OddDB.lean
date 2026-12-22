import Kernel.Proofs.UserInstrX87OddDBMemory
import Kernel.Proofs.FxStateUserInstrDBReserved
import Kernel.Proofs.UserInstrGroupTwoCore

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem Opcode.x87OddDB [inst : Bindings] {s : BusCpu} {i : Fin 16}
    {c : Instruction_Context} {ip : Addr} {n j : Nat} {keep : Bool}
    (op : Opcode i s false c ip 0xdb n j keep)
    (d : DecoderState inst i s) (extra : OperandState s) : PathReplay i s := by
  rcases op.x87Mod d (by decide) with done | ⟨_,b,k,read⟩
  · exact done
  by_cases md : b.extractLsb' 6 2 = 3#2
  · exact read.dbRegister op d md
  rcases GroupTwo.regCases (b.extractLsb' 3 3) with h|h|h|h|h|h|h|h
  · exact X87Odd.dbFild read op d extra md h
  · exact read.dbReservedMemory op d md (.inl h)
  · exact X87Odd.dbFistAny read op d extra md (.inl h)
  · exact X87Odd.dbFistAny read op d extra md (.inr h)
  · exact read.dbReservedMemory op d md (.inr (.inl h))
  · exact X87Odd.dbFld80 read op d extra md h
  · exact read.dbReservedMemory op d md (.inr (.inr h))
  · exact X87Odd.dbFstp80 read op d extra md h

end Kernel.Proofs.Direct.UserInstr
