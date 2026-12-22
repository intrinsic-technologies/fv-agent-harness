import Kernel.Proofs.UserRunAluReplay
import X86Proofs.Instructions.Add.Generated.AccImm8.Decode
import X86Proofs.Instructions.Add.Generated.AccImm32.Decode
import X86Proofs.Instructions.Or.Generated.AccImm8.Decode
import X86Proofs.Instructions.Or.Generated.AccImm32.Decode
import X86Proofs.Instructions.Adc.Generated.AccImm8.Decode
import X86Proofs.Instructions.Adc.Generated.AccImm32.Decode
import X86Proofs.Instructions.Sbb.Generated.AccImm8.Decode
import X86Proofs.Instructions.Sbb.Generated.AccImm32.Decode
import X86Proofs.Instructions.And.Generated.AccImm8.Decode
import X86Proofs.Instructions.And.Generated.AccImm32.Decode
import X86Proofs.Instructions.Sub.Generated.AccImm8.Decode
import X86Proofs.Instructions.Sub.Generated.AccImm32.Decode
import X86Proofs.Instructions.Xor.Generated.AccImm8.Decode
import X86Proofs.Instructions.Xor.Generated.AccImm32.Decode
import X86Proofs.Instructions.Cmp.Generated.AccImm8.Decode
import X86Proofs.Instructions.Cmp.Generated.AccImm32.Decode
import X86Proofs.Instructions.Test.Generated.AccImm8.Decode
import X86Proofs.Instructions.Test.Generated.AccImm32.Decode

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

def aluImmPrimary : List (BitVec 8) :=
  [0x04,0x05,0x0c,0x0d,0x14,0x15,0x1c,0x1d,0x24,0x25,0x2c,0x2d,0x34,0x35,0x3c,0x3d,0xa8,0xa9]

variable [inst : Bindings] {i : Fin 16} {s : BusCpu} {c : Instruction_Context}
  {ip : Addr} {x : BitVec 8} {n j : Nat} {keep : Bool}

private theorem selectAcc (op : Opcode i s false c ip x n j keep) (d : DecoderState inst i s)
    (code : Prefix.SM Unit) {body : Prefix.SM Unit}
    (dispatch : ∀ z t : BusCpu, c.rex2_prefix_present = false →
      (Mem_Fetch ip 8).run z = (.ok x,t) → In64BitMode t →
      (Decode_Legacy_0 ip c).run z = some (code.run t))
    (select : ∀ t : BusCpu, In64BitMode t → DecoderFeatures t → code.run t = body.run t) :
    op.RunsForm j body := by
  intro z v
  have m := d.mode.after v j
  exact (dispatch _ _ op.legacy.1.1.2.1 (op.read z v) m).trans
    (congrArg some (select _ m (features d.hardware.machine.env _)))

theorem Opcode.aluImmediate (op : Opcode i s false c ip x n j keep) (d : DecoderState inst i s)
    (member : x ∈ aluImmPrimary) : PathReplay i s := by
  simp only [aluImmPrimary,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact AluImm.byte op d .add (selectAcc op d (Decode_Legacy_0_Opcode_04 ip c)
      (fun z t => decodeLegacy0_run_of_opcode04 z t ip c)
      (fun t => decodeLegacy0Opcode04_run_of_acc t ip c))
  · exact AluImm.wide op d .add (selectAcc op d (Decode_Legacy_0_Opcode_05 ip c)
      (fun z t => decodeLegacy0_run_of_opcode05 z t ip c)
      (fun t => decodeLegacy0Opcode05_run_of_acc t ip c))
  · exact AluImm.byte op d .bitOr (selectAcc op d (Decode_Legacy_0_Opcode_0C ip c)
      (fun z t => decodeLegacy0_run_of_opcode0C z t ip c)
      (fun t => decodeLegacy0Opcode0C_run_of_acc t ip c))
  · exact AluImm.wide op d .bitOr (selectAcc op d (Decode_Legacy_0_Opcode_0D ip c)
      (fun z t => decodeLegacy0_run_of_opcode0D z t ip c)
      (fun t => decodeLegacy0Opcode0D_run_of_acc t ip c))
  · exact AluImm.byte op d .adc (selectAcc op d (Decode_Legacy_0_Opcode_14 ip c)
      (fun z t => decodeLegacy0_run_of_opcode14 z t ip c)
      (fun t => decodeLegacy0Opcode14_run_of_acc t ip c))
  · exact AluImm.wide op d .adc (selectAcc op d (Decode_Legacy_0_Opcode_15 ip c)
      (fun z t => decodeLegacy0_run_of_opcode15 z t ip c)
      (fun t => decodeLegacy0Opcode15_run_of_acc t ip c))
  · exact AluImm.byte op d .sbb (selectAcc op d (Decode_Legacy_0_Opcode_1C ip c)
      (fun z t => decodeLegacy0_run_of_opcode1C z t ip c)
      (fun t => decodeLegacy0Opcode1C_run_of_acc t ip c))
  · exact AluImm.wide op d .sbb (selectAcc op d (Decode_Legacy_0_Opcode_1D ip c)
      (fun z t => decodeLegacy0_run_of_opcode1D z t ip c)
      (fun t => decodeLegacy0Opcode1D_run_of_acc t ip c))
  · exact AluImm.byte op d .bitAnd (selectAcc op d (Decode_Legacy_0_Opcode_24 ip c)
      (fun z t => decodeLegacy0_run_of_opcode24 z t ip c)
      (fun t => decodeLegacy0Opcode24_run_of_acc t ip c))
  · exact AluImm.wide op d .bitAnd (selectAcc op d (Decode_Legacy_0_Opcode_25 ip c)
      (fun z t => decodeLegacy0_run_of_opcode25 z t ip c)
      (fun t => decodeLegacy0Opcode25_run_of_acc t ip c))
  · exact AluImm.byte op d .sub (selectAcc op d (Decode_Legacy_0_Opcode_2C ip c)
      (fun z t => decodeLegacy0_run_of_opcode2C z t ip c)
      (fun t => decodeLegacy0Opcode2C_run_of_acc t ip c))
  · exact AluImm.wide op d .sub (selectAcc op d (Decode_Legacy_0_Opcode_2D ip c)
      (fun z t => decodeLegacy0_run_of_opcode2D z t ip c)
      (fun t => decodeLegacy0Opcode2D_run_of_acc t ip c))
  · exact AluImm.byte op d .bitXor (selectAcc op d (Decode_Legacy_0_Opcode_34 ip c)
      (fun z t => decodeLegacy0_run_of_opcode34 z t ip c)
      (fun t => decodeLegacy0Opcode34_run_of_acc t ip c))
  · exact AluImm.wide op d .bitXor (selectAcc op d (Decode_Legacy_0_Opcode_35 ip c)
      (fun z t => decodeLegacy0_run_of_opcode35 z t ip c)
      (fun t => decodeLegacy0Opcode35_run_of_acc t ip c))
  · exact AluImm.byte op d .cmp (selectAcc op d (Decode_Legacy_0_Opcode_3C ip c)
      (fun z t => decodeLegacy0_run_of_opcode3C z t ip c)
      (fun t => decodeLegacy0Opcode3C_run_of_acc t ip c))
  · exact AluImm.wide op d .cmp (selectAcc op d (Decode_Legacy_0_Opcode_3D ip c)
      (fun z t => decodeLegacy0_run_of_opcode3D z t ip c)
      (fun t => decodeLegacy0Opcode3D_run_of_acc t ip c))
  · exact AluImm.byte op d .test (selectAcc op d (Decode_Legacy_0_Opcode_A8 ip c)
      (fun z t => decodeLegacy0_run_of_opcodeA8 z t ip c)
      (fun t => decodeLegacy0OpcodeA8_run_of_acc t ip c))
  · exact AluImm.wide op d .test (selectAcc op d (Decode_Legacy_0_Opcode_A9 ip c)
      (fun z t => decodeLegacy0_run_of_opcodeA9 z t ip c)
      (fun t => decodeLegacy0OpcodeA9_run_of_acc t ip c))

end Kernel.Proofs.Direct.UserInstr
