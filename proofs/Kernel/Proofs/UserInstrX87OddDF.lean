import Kernel.Proofs.UserInstrX87OddBcd
import Kernel.Proofs.UserInstrX87OddDFRegister
import Kernel.Proofs.FxStateUserInstrComiDecode
import Kernel.Proofs.FxStateUserInstrControl
import Kernel.Proofs.UserInstrGroupTwoCore

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem Opcode.x87OddDF [inst : Bindings] {s : BusCpu} {i : Fin 16}
    {c : Instruction_Context} {ip : Addr} {n j : Nat} {keep : Bool}
    (op : Opcode i s false c ip 0xdf n j keep)
    (d : DecoderState inst i s) (extra : OperandState s) : PathReplay i s := by
  rcases op.x87Mod d (by decide) with done | ⟨_,b,k,read⟩
  · exact done
  by_cases md : b.extractLsb' 6 2 = 3#2
  · rcases GroupTwo.regCases (b.extractLsb' 3 3) with h|h|h|h|h|h|h|h
    · exact read.free op d (Or.inr rfl) md h
    · exact X87Odd.dfFxch read op d md h
    · exact X87Odd.dfFstp read op d md (Or.inl h)
    · exact X87Odd.dfFstp read op d md (Or.inr h)
    · by_cases rm : b.extractLsb' 0 3 = 0#3
      · exact X87Odd.dfFnstswAx read op d md h rm
      · exact X87Odd.dfReserved read op d (Or.inl ⟨md,Or.inr ⟨h,rm⟩⟩)
    · exact read.comi op d (Or.inr rfl) md (Or.inl h)
    · exact read.comi op d (Or.inr rfl) md (Or.inr h)
    · exact X87Odd.dfReserved read op d (Or.inl ⟨md,Or.inl h⟩)
  · rcases GroupTwo.regCases (b.extractLsb' 3 3) with h|h|h|h|h|h|h|h
    · exact X87Odd.dfFild16 read op d extra md h
    · exact X87Odd.dfReserved read op d (Or.inr ⟨md,h⟩)
    · exact X87Odd.dfFist16 read op d extra md (Or.inl h)
    · exact X87Odd.dfFist16 read op d extra md (Or.inr h)
    · exact X87Odd.dfFbld read op d extra md h
    · exact X87Odd.dfFild64 read op d extra md h
    · exact X87Odd.dfFbstp read op d extra md h
    · exact X87Odd.dfFistp64 read op d extra md h

end Kernel.Proofs.Direct.UserInstr
