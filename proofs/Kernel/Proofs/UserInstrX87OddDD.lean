import Kernel.Proofs.UserInstrX87OddDDSave
import Kernel.Proofs.UserInstrX87OddCatch
import Kernel.Proofs.FxStateUserInstrComDecode
import Kernel.Proofs.FxStateUserInstrControl
import Kernel.Proofs.UserInstrGroupTwoCore

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem Opcode.x87OddDD [inst : Bindings] {s : BusCpu} {i : Fin 16}
    {c : Instruction_Context} {ip : Addr} {n j : Nat} {keep : Bool}
    (op : Opcode i s false c ip 0xdd n j keep)
    (d : DecoderState inst i s) (extra : OperandState s) : PathReplay i s := by
  rcases op.x87Mod d (by decide) with done | ⟨_,b,k,read⟩
  · exact done
  by_cases md : b.extractLsb' 6 2 = 3#2
  · rcases GroupTwo.regCases (b.extractLsb' 3 3) with h|h|h|h|h|h|h|h
    · exact read.free op d (Or.inl rfl) md h
    · exact X87Odd.ddFxch read op d md h
    · exact X87Odd.ddFst read op d md h
    · exact X87Odd.ddFstp read op d md h
    · exact read.com op d md (Or.inr (Or.inl ⟨rfl,Or.inl h⟩))
    · exact read.com op d md (Or.inr (Or.inl ⟨rfl,Or.inr h⟩))
    · exact X87Odd.ddReserved read op d (Or.inl (Or.inl ⟨md,Or.inl h⟩))
    · exact X87Odd.ddReserved read op d (Or.inl (Or.inl ⟨md,Or.inr h⟩))
  · rcases GroupTwo.regCases (b.extractLsb' 3 3) with h|h|h|h|h|h|h|h
    · exact X87Odd.ddFld64 read op d extra md h
    · exact X87Odd.ddReserved read op d (Or.inr ⟨md,h⟩)
    · exact X87Odd.ddFstAny read op d extra md (Or.inl h)
    · exact X87Odd.ddFstAny read op d extra md (Or.inr h)
    · exact X87Odd.ddFrstor read op d extra md h
    · exact X87Odd.ddReserved read op d (Or.inl (Or.inr ⟨md,h⟩))
    · exact X87Odd.ddFnsave read op d extra md h
    · exact X87Odd.ddFnstsw read op d extra md h

end Kernel.Proofs.Direct.UserInstr
