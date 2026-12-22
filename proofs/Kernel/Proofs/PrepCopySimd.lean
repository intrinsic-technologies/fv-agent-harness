import Kernel.Proofs.UserAccessMoves
import Kernel.Proofs.UserInstrOperandState
import Kernel.Proofs.PrepCopySimd10
import Kernel.Proofs.PrepCopySimd11
import Kernel.Proofs.PrepCopySimd12
import Kernel.Proofs.PrepCopySimd14
import Kernel.Proofs.PrepCopySimd15
import Kernel.Proofs.PrepCopySimd16
import Kernel.Proofs.PrepCopySimd28
import Kernel.Proofs.PrepCopySimd29
import Kernel.Proofs.PrepCopySimd2A
import Kernel.Proofs.PrepCopySimd7F

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
set_option autoImplicit false

theorem Opcode.vectorMoves [inst : Bindings] {s : BusCpu} {i : Fin 16}
    {c : Instruction_Context} {ip : Addr} {x : BitVec 8} {n j : Nat} {keep : Bool}
    (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (extra : OperandState s)
    (hit : x ∈ [0x10,0x11,0x12,0x14,0x15,0x16,0x28,0x29,0x2a,0x7f]) :
    PathReplay i s := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    rcases op.fxMoveMod d (by unfold fxMove; decide) with done|⟨b,k,read⟩
    · exact done
  · exact FxMove.move10 op d extra read
  · exact FxMove.move11 op d extra read
  · exact FxMove.move12 op d extra read
  · exact FxMove.move14 op d extra read
  · exact FxMove.move15 op d extra read
  · exact FxMove.move16 op d extra read
  · exact FxMove.move28 op d extra read
  · exact FxMove.move29 op d extra read
  · exact FxMove.move2A op d extra read
  · exact FxMove.move7F op d extra read

end Kernel.Proofs.Direct.UserInstr
