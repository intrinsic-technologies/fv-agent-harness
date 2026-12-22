import Kernel.Proofs.UserInstrSegmentFormsStack
import Kernel.Proofs.UserInstrSegmentFormsLss
import Kernel.Proofs.UserInstrSegmentFormsLfs
import Kernel.Proofs.UserInstrSegmentFormsLgs

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.PageTable
open scoped X86.Machine.Hardware
set_option autoImplicit false

theorem Opcode.segmentForms [inst : Bindings] {s : BusCpu} {i : Fin 16}
    {c : Instruction_Context} {ip : Addr} {x : BitVec 8} {n j : Nat} {keep : Bool}
    (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (extra : OperandState s)
    (gdt : WordAt s.external.ram 0x1200018 0x00cf13000000ffff)
    (_ports : PortBitmap s.external.ram) (_mx : FxState.ValidMXCSR s.MXCSR)
    (hit : x ∈ [0xa0,0xa1,0xa8,0xa9,0xb2,0xb4,0xb5]) : PathReplay i s := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (op.pushFs d extra).path
  · exact (op.popFs d extra gdt).path
  · exact (op.pushGs d extra).path
  · exact (op.popGs d extra gdt).path
  · exact op.loadSs d extra gdt
  · exact op.loadFs d extra gdt
  · exact op.loadGs d extra gdt

end Kernel.Proofs.Direct.UserInstr
