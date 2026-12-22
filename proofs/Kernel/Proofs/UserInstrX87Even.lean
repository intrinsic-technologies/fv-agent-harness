import Kernel.Proofs.UserInstrFamilies
import Kernel.Proofs.FxStateUserInstrMod
import Kernel.Proofs.FxStateUserInstrDA
import Kernel.Proofs.UserInstrX87EvenReg
import Kernel.Proofs.UserInstrX87EvenD8Mem
import Kernel.Proofs.UserInstrX87EvenDCMem
import Kernel.Proofs.UserInstrX87EvenDAMem
import Kernel.Proofs.UserInstrX87EvenDEMem

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.PageTable
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 8192

theorem Opcode.x87Even [inst : Bindings] {s : BusCpu} {i : Fin 16}
    {c : Instruction_Context} {ip : Addr} {x : BitVec 8} {n j : Nat} {keep : Bool}
    (op : Opcode i s false c ip x n j keep)
    (d : DecoderState inst i s) (extra : OperandState s)
    (_gdt : WordAt s.external.ram 0x1200018 0x00cf13000000ffff)
    (_ports : PortBitmap s.external.ram) (_mx : FxState.ValidMXCSR s.MXCSR)
    (hit : x ∈ [0xd8,0xda,0xdc,0xde]) : PathReplay i s := by
  have member : x ∈ fxPrimary := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl|rfl|rfl|rfl <;> decide
  rcases op.x87Mod d member with done | ⟨_,b,k,read⟩
  · exact done
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl|rfl
  · by_cases md : b.extractLsb' 6 2 = 3
    · exact read.x87EvenD8Register op d md
    · exact Fx.X87Even.ModByte.x87EvenD8Memory read op d extra md
  · by_cases md : b.extractLsb' 6 2 = 3
    · exact read.daRegister op d md
    · exact Fx.X87Even.ModByte.x87EvenDAMemory read op d extra md
  · by_cases md : b.extractLsb' 6 2 = 3
    · exact read.x87EvenDCRegister op d md
    · exact Fx.X87Even.ModByte.x87EvenDCMemory read op d extra md
  · by_cases md : b.extractLsb' 6 2 = 3
    · exact read.x87EvenDERegister op d md
    · exact Fx.X87Even.ModByte.x87EvenDEMemory read op d extra md

end Kernel.Proofs.Direct.UserInstr
