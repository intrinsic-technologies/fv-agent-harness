import Kernel.Proofs.UserInstrSegmentFormsPush
import Kernel.Proofs.UserInstrSegmentFormsPop

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.PageTable
open scoped X86.Machine.Hardware
set_option autoImplicit false

theorem Opcode.segmentStack [inst : Bindings] {s : BusCpu} {i : Fin 16}
    {c : Instruction_Context} {ip : Addr} {x : BitVec 8} {n j : Nat} {keep : Bool}
    (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (extra : OperandState s)
    (gdt : WordAt s.external.ram 0x1200018 0x00cf13000000ffff)
    (hit : x ∈ [0xa0,0xa1,0xa8,0xa9]) : PathReplay i s := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl|rfl
  · exact (op.pushFs d extra).path
  · exact (op.popFs d extra gdt).path
  · exact (op.pushGs d extra).path
  · exact (op.popGs d extra gdt).path

end Kernel.Proofs.Direct.UserInstr
