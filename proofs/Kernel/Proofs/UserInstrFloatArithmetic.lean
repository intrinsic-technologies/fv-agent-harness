import Kernel.Proofs.UserInstrFamilies
import Kernel.Proofs.UserInstrFloatArithmeticBasic
import Kernel.Proofs.UserInstrFloatArithmeticApprox

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.PageTable
open scoped X86.Machine.Hardware
set_option autoImplicit false

theorem Opcode.floatArithmetic [inst : Bindings] {s : BusCpu} {i : Fin 16}
    {c : Instruction_Context} {ip : Addr} {x : BitVec 8} {n j : Nat} {keep : Bool}
    (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (extra : OperandState s)
    (_gdt : WordAt s.external.ram 0x1200018 0x00cf13000000ffff)
    (_ports : PortBitmap s.external.ram) (_mx : FxState.ValidMXCSR s.MXCSR)
    (hit : x ∈ [0x51,0x52,0x53,0x58,0x59,0x5c,0x5e]) : PathReplay i s := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact op.floatArithmeticBasic d extra (by decide)
  · rcases op.floatMod d (by decide) with done | ⟨_,_,read⟩
    · exact done
    · exact FxMove.faDecode52 op d extra read
  · rcases op.floatMod d (by decide) with done | ⟨_,_,read⟩
    · exact done
    · exact FxMove.faDecode53 op d extra read
  · exact op.floatArithmeticBasic d extra (by decide)
  · exact op.floatArithmeticBasic d extra (by decide)
  · exact op.floatArithmeticBasic d extra (by decide)
  · exact op.floatArithmeticBasic d extra (by decide)

end Kernel.Proofs.Direct.UserInstr
