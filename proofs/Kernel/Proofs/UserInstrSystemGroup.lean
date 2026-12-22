import Kernel.Proofs.UserInstrFamilies
import Kernel.Proofs.UserInstrSystemGroupEndbr
import Kernel.Proofs.UserInstrSystemGroupLarDecode
import Kernel.Proofs.UserInstrSystemGroupLslDecode
import Kernel.Proofs.UserInstrSystemGroupSixDecode
import Kernel.Proofs.UserInstrSystemGroupSevenDecode

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.PageTable
open scoped X86.Machine.Hardware
set_option autoImplicit false

theorem Opcode.systemGroup [inst : Bindings] {s : BusCpu} {i : Fin 16}
    {c : Instruction_Context} {ip : Addr} {x : BitVec 8} {n j : Nat} {keep : Bool}
    (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (extra : OperandState s)
    (gdt : WordAt s.external.ram 0x1200018 0x00cf13000000ffff)
    (_ports : PortBitmap s.external.ram) (_mx : FxState.ValidMXCSR s.MXCSR)
    (hit : x ∈ [0x00,0x01,0x02,0x03,0x1e]) : PathReplay i s := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl | rfl | rfl | rfl | rfl
  · exact op.groupSix d extra gdt
  · exact op.groupSeven d extra
  · exact op.larGroup d extra gdt
  · exact op.lslGroup d extra gdt
  · exact op.endbrGroup d

end Kernel.Proofs.Direct.UserInstr
