import Kernel.Proofs.UserAccessMoves
import Kernel.Proofs.UserInstrOperandState
import Kernel.Proofs.UserInstrPackedMoveLoad
import Kernel.Proofs.UserInstrPackedMoveShuffle
import Kernel.Proofs.UserInstrPackedMoveEmms

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
set_option autoImplicit false

theorem Opcode.packedMove [inst : Bindings] {s : BusCpu} {i : Fin 16}
    {c : Instruction_Context} {ip : Addr} {x : BitVec 8} {n j : Nat} {keep : Bool}
    (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (extra : OperandState s)
    (hit : x ∈ [0x6f,0x70,0x77]) :
    PathReplay i s := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl
  · exact FxMove.move6F op d extra
  · exact FxMove.move70 op d extra
  · exact FxMove.move77 op d

end Kernel.Proofs.Direct.UserInstr
