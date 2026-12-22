import Kernel.Proofs.UserAccessMoves
import Kernel.Proofs.UserInstrOperandState
import Kernel.Proofs.UserInstrGroupFiveByte
import Kernel.Proofs.UserInstrGroupFiveCall
import Kernel.Proofs.PrepNmiUserInstrMemJump
import Kernel.Proofs.PrepNmiUserInstrPushRM

namespace Kernel.Proofs.Direct.UserInstr.GroupFive
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
open Branch
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable [inst : Bindings] {i : Fin 16} {s : BusCpu} {c : Instruction_Context} {ip : Addr}
  {n j : Nat} {keep : Bool}

theorem groupFive (op : Opcode i s false c ip 0xff n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (gap : WordAt s.external.ram 0x1200018 0x00cf13000000ffff) :
    PathReplay i s := by
  obtain ⟨r,k,f,read⟩ := d.bytes.fetch (n := j) (BitVec.add ip 1#64)
  cases r with
  | error e => exact ffFetchFault (k := k) op d (f e rfl) read
  | ok mr =>
    have byte : ModRM i s ip j k mr := read
    have reg : ∀ r : BitVec 3,
        r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by decide
    rcases reg (mr.extractLsb' 3 3) with h | h | h | h | h | h | h | h
    · exact adjustRM op d extra byte false h
    · exact adjustRM op d extra byte true h
    · exact nearIndirect op d extra byte true h
    · by_cases md : mr.extractLsb' 6 2 = 3
      · exact reservedFF op d byte (.inl ⟨md,h⟩)
      · exact farCallRM op d extra gap byte md h
    · exact nearIndirect op d extra byte false h
    · by_cases md : mr.extractLsb' 6 2 = 3
      · exact reservedFF op d byte (.inr (.inl ⟨md,h⟩))
      · exact farJumpRM op d extra gap byte md h
    · exact pushRM op d extra byte h
    · exact reservedFF op d byte (.inr (.inr h))

end Kernel.Proofs.Direct.UserInstr.GroupFive

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.PageTable
open scoped X86.Machine.Hardware
set_option autoImplicit false

theorem Opcode.groupFourFive [inst : Bindings] {s : BusCpu} {i : Fin 16}
    {c : Instruction_Context} {ip : Addr} {x : BitVec 8} {n j : Nat} {keep : Bool}
    (op : Opcode i s false c ip x n j keep)
    (d : DecoderState inst i s) (extra : OperandState s)
    (gap : WordAt s.external.ram 0x1200018 0x00cf13000000ffff)
    (hit : x ∈ [0xfe,0xff]) :
    PathReplay i s := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl | rfl
  · exact GroupFive.groupFour op d extra
  · exact GroupFive.groupFive op d extra gap

end Kernel.Proofs.Direct.UserInstr
