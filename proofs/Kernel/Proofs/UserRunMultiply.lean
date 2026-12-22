import Kernel.Proofs.UserRunMathEscape
import Kernel.Proofs.UserRunMathImm
import X86Proofs.Step.Decode.Legacy0Opcode69
import X86Proofs.Step.Decode.Legacy0Opcode6B

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

def multiplyPrimary : List (BitVec 8) := [0x69,0x6b]
def multiplyEscape : List (BitVec 8) := [0xaf,0xbc,0xbd]

variable [inst : Bindings] {i : Fin 16} {s : BusCpu} {n j : Nat} {ip : Addr}
  {c : Instruction_Context} {keep esc : Bool} {byte : BitVec 8}

namespace Multiply

theorem wide (op : Opcode i s false c ip 0x69 n j keep)
    (d : DecoderState inst i s) (extra : OperandState s) : PathReplay i s := by
  let w := Std.Integer.Min c.operand_size 32
  have dispatch : op.RunsForm j (Decode_Legacy_0_Opcode_69 ip c) := fun z v =>
    decodeLegacy0_run_of_opcode69 _ _ _ _ op.legacy.1.1.2.1 (op.read z v) (d.mode.after v j)
  have fail (z t : BusCpu) (err : Prefix.Error)
      (rd : (Mem_Fetch (BitVec.add ip 1#64) 8).run z = (.error err,t)) :
      (Decode_Legacy_0_Opcode_69 ip c).run z = (.error err,t) := by
    unfold Decode_Legacy_0_Opcode_69
    spec_bind_rfl
    exact specM_bind_run_error _ _ rd
  have ok (z t : BusCpu) (b : BitVec 8)
      (rd : (Mem_Fetch (BitVec.add ip 1#64) 8).run z = (.ok b,t))
      (m : In64BitMode t) (f : DecoderFeatures t) :
      (Decode_Legacy_0_Opcode_69 ip c).run z = (immBody w ip c b).run t := by
    unfold immBody
    split
    · exact decodeLegacy0Opcode69_run_of_register z t ip c b (by assumption) m f rd
    · exact decodeLegacy0Opcode69_run_of_memory z t ip c b (by assumption) m f rd
  rcases op.modRM d _ dispatch fail (immBody w ip c) ok with done | ⟨b,k,form⟩
  · exact done
  have size : (w = 8 ∨ w = 16 ∨ w = 32) ∧ w ≤ c.operand_size := by
    unfold w
    rcases op.legacy.operand with h | h | h <;> rw [h] <;> decide
  exact immediate op d extra k b w size.1 size.2 form

theorem short (op : Opcode i s false c ip 0x6b n j keep)
    (d : DecoderState inst i s) (extra : OperandState s) : PathReplay i s := by
  have dispatch : op.RunsForm j (Decode_Legacy_0_Opcode_6B ip c) := fun z v =>
    decodeLegacy0_run_of_opcode6B _ _ _ _ op.legacy.1.1.2.1 (op.read z v) (d.mode.after v j)
  have fail (z t : BusCpu) (err : Prefix.Error)
      (rd : (Mem_Fetch (BitVec.add ip 1#64) 8).run z = (.error err,t)) :
      (Decode_Legacy_0_Opcode_6B ip c).run z = (.error err,t) := by
    unfold Decode_Legacy_0_Opcode_6B
    spec_bind_rfl
    exact specM_bind_run_error _ _ rd
  have ok (z t : BusCpu) (b : BitVec 8)
      (rd : (Mem_Fetch (BitVec.add ip 1#64) 8).run z = (.ok b,t))
      (m : In64BitMode t) (f : DecoderFeatures t) :
      (Decode_Legacy_0_Opcode_6B ip c).run z = (immBody 8 ip c b).run t := by
    unfold immBody
    split
    · exact decodeLegacy0Opcode6B_run_of_register z t ip c b (by assumption) m f rd
    · exact decodeLegacy0Opcode6B_run_of_memory z t ip c b (by assumption) m f rd
  rcases op.modRM d _ dispatch fail (immBody 8 ip c) ok with done | ⟨b,k,form⟩
  · exact done
  have width := op.legacy.operand
  exact immediate op d extra k b 8 (.inl rfl) (by omega) form

end Multiply

theorem Opcode.multiply (op : Opcode i s esc c ip byte n j keep)
    (d : DecoderState inst i s) (extra : OperandState s)
    (member : byte ∈ (if esc then multiplyEscape else multiplyPrimary)) : PathReplay i s := by
  cases esc
  · change byte ∈ multiplyPrimary at member
    simp only [multiplyPrimary,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl
    · exact Multiply.wide op d extra
    · exact Multiply.short op d extra
  · change byte ∈ multiplyEscape at member
    simp only [multiplyEscape,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl
    · exact Multiply.product op d extra
    · exact Multiply.forward op d extra
    · exact Multiply.reverse op d extra

end Kernel.Proofs.Direct.UserInstr
