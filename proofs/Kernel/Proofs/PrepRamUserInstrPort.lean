import Kernel.Proofs.PrepRamUserInstrPortForms
import Kernel.Proofs.PrepRamUserInstrPortCheck

namespace Kernel.Proofs.Direct.UserInstr.Strings
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxHeartbeats 200000

variable [inst : Bindings] {i : Fin 16} {s : BusCpu} {ip : Addr} {c : Instruction_Context}
  {x : BitVec 8} {n j : Nat} {keep : Bool}

theorem portString (op : Opcode i s false c ip x n j keep) (d : DecoderState inst i s)
    (ports : PortBitmap s.external.ram) (member : x ∈ [0x6c,0x6d,0x6e,0x6f]) :
    PathReplay i s := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact (insbPlan op d).replay op d ports
  · exact (insWidePlan op d).replay op d ports
  · exact (outsbPlan op d).replay op d ports
  · exact (outsWidePlan op d).replay op d ports

end Kernel.Proofs.Direct.UserInstr.Strings
