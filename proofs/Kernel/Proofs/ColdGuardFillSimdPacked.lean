import Kernel.Proofs.ColdGuardFillSimdBinary
import Kernel.Proofs.UserAccessMoves
import Kernel.Proofs.UserInstrOperandState
import Kernel.Proofs.ColdGuardFillSimdClassify
import Kernel.Proofs.ColdGuardFillSimdRead
import Kernel.Proofs.ColdGuardFillSimdMask
import Kernel.Proofs.ColdGuardFillSimdMov
import Kernel.Proofs.ColdGuardFillSimdStore

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
set_option autoImplicit false

theorem Opcode.packedSubset [inst : Bindings] {s : BusCpu} {i : Fin 16}
    {c : Instruction_Context} {ip : Addr} {x : BitVec 8} {n j : Nat} {keep : Bool}
    (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (extra : OperandState s)
    (hit : x ∈ fxPacked ∧ x ≠ 0xe6 ∧ x ≠ 0xf7) :
    PathReplay i s := by
  obtain ⟨member, notE6, notF7⟩ := hit
  rcases Packed.classify (inst := inst) member with ⟨f, both, dispatch⟩ | special
  · exact Packed.Binary.replay f both dispatch op d extra
  · rcases special with rfl | rfl | rfl | rfl | rfl
    · exact Packed.replayD6 op d extra
    · exact Packed.replayD7 op d
    · exact absurd rfl notE6
    · exact Packed.replayE7 op d extra
    · exact absurd rfl notF7

end Kernel.Proofs.Direct.UserInstr
