import Kernel.Proofs.UserInstrX87OddD9Rem
import Kernel.Proofs.UserInstrX87OddDB
import Kernel.Proofs.UserInstrX87OddDD
import Kernel.Proofs.UserInstrX87OddDF
import Kernel.Proofs.UserInstrFamilies

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem Opcode.x87OddD9 [inst : Bindings] {s : BusCpu} {i : Fin 16}
    {c : Instruction_Context} {ip : Addr} {n j : Nat} {keep : Bool}
    (op : Opcode i s false c ip 0xd9 n j keep)
    (d : DecoderState inst i s) (extra : OperandState s) : PathReplay i s := by
  rcases op.x87Mod d (by decide) with done | ⟨_,b,k,read⟩
  · exact done
  exact X87Odd.d9ByteAll read op d extra

theorem Opcode.x87Odd [inst : Bindings] {s : BusCpu} {i : Fin 16}
    {c : Instruction_Context} {ip : Addr} {x : BitVec 8} {n j : Nat} {keep : Bool}
    (op : Opcode i s false c ip x n j keep)
    (d : DecoderState inst i s) (extra : OperandState s)
    (_gdt : WordAt s.external.ram 0x1200018 0x00cf13000000ffff)
    (_ports : PortBitmap s.external.ram) (_mx : FxState.ValidMXCSR s.MXCSR)
    (hit : x ∈ [0xd9,0xdb,0xdd,0xdf]) : PathReplay i s := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl|rfl
  · exact op.x87OddD9 d extra
  · exact op.x87OddDB d extra
  · exact op.x87OddDD d extra
  · exact op.x87OddDF d extra

end Kernel.Proofs.Direct.UserInstr
