import Kernel.Proofs.UserRunAluPair
import X86Proofs.Step.Decode.Legacy0Opcode02
import X86Proofs.Step.Decode.Legacy0Opcode03
import X86Proofs.Step.Decode.Legacy0Opcode0A
import X86Proofs.Step.Decode.Legacy0Opcode0B
import X86Proofs.Step.Decode.Legacy0Opcode12
import X86Proofs.Step.Decode.Legacy0Opcode13
import X86Proofs.Step.Decode.Legacy0Opcode1A
import X86Proofs.Step.Decode.Legacy0Opcode1B
import X86Proofs.Step.Decode.Legacy0Opcode22
import X86Proofs.Step.Decode.Legacy0Opcode23
import X86Proofs.Step.Decode.Legacy0Opcode2A
import X86Proofs.Step.Decode.Legacy0Opcode2B
import X86Proofs.Step.Decode.Legacy0Opcode32
import X86Proofs.Step.Decode.Legacy0Opcode33
import X86Proofs.Step.Decode.Legacy0Opcode38
import X86Proofs.Step.Decode.Legacy0Opcode39
import X86Proofs.Step.Decode.Legacy0Opcode3A
import X86Proofs.Step.Decode.Legacy0Opcode3B
import X86Proofs.Step.Decode.Legacy0Opcode84
import X86Proofs.Step.Decode.Legacy0Opcode85

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open AluImm (Kind)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

def aluSourcePrimary : List (BitVec 8) :=
  [0x02,0x03,0x0a,0x0b] ++
  [0x12,0x13,0x1a,0x1b] ++
  [0x22,0x23,0x2a,0x2b] ++
  [0x32,0x33,0x38,0x39] ++
  [0x3a,0x3b,0x84,0x85]

namespace AluSource
variable [inst : Bindings] {i : Fin 16} {s : BusCpu} {ip : Addr} {c : Instruction_Context}
  {x : BitVec 8} {n j : Nat} {keep : Bool} {f : Registers}

private theorem dispatch (op : Opcode i s false c ip x n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (h : Valid f) (kind : Kind) (rev : Bool)
    (code : Prefix.SM Unit) (start : op.RunsForm j code)
    (bad : ∀ (z t : BusCpu) (e : Prefix.Error),
      (Mem_Fetch (BitVec.add ip 1#64) 8).run z = (.error e,t) → code.run z = (.error e,t))
    (reg : ∀ (z t : BusCpu) (b : BitVec 8), b.extractLsb' 6 2 = 3 →
      In64BitMode t → DecoderFeatures t →
      (Mem_Fetch (BitVec.add ip 1#64) 8).run z = (.ok b,t) →
      code.run z = (rr f kind rev (BitVec.add ip 2#64) c
        (b.extractLsb' 3 3) (b.extractLsb' 0 3)).run t)
    (addr : ∀ (z t : BusCpu) (b : BitVec 8), b.extractLsb' 6 2 ≠ 3 →
      In64BitMode t → DecoderFeatures t →
      (Mem_Fetch (BitVec.add ip 1#64) 8).run z = (.ok b,t) →
      code.run z = (mem f kind rev (BitVec.add ip 2#64) c
        (b.extractLsb' 6 2) (b.extractLsb' 3 3) (b.extractLsb' 0 3)).run t) :
    PathReplay i s := by
  have ok (z t : BusCpu) (b : BitVec 8)
      (rd : (Mem_Fetch (BitVec.add ip 1#64) 8).run z = (.ok b,t))
      (m : In64BitMode t) (feat : DecoderFeatures t) :
      code.run z = (body f kind rev ip c b).run t := by
    unfold body
    split
    · exact reg z t b (by assumption) m feat rd
    · exact addr z t b (by assumption) m feat rd
  rcases op.modRM d code start bad (body f kind rev ip c) ok with done | ⟨b,k,form⟩
  · exact done
  exact replay op d extra h kind rev k b form

private theorem group02 (op : Opcode i s false c ip x n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (member : x ∈ [0x02,0x03,0x0a,0x0b]) : PathReplay i s := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · refine dispatch op d extra (.bytes c) .add false
      (Decode_Legacy_0_Opcode_02 ip c)
      (fun z v => decodeLegacy0_run_of_opcode02 _ _ _ _ op.legacy.1.1.2.1 (op.read z v)
        (d.mode.after v j)) ?_
      (fun z t b => decodeLegacy0Opcode02_run_of_register z t ip c b)
      (fun z t b => decodeLegacy0Opcode02_run_of_memory z t ip c b)
    intro z t e rd
    unfold Decode_Legacy_0_Opcode_02
    spec_bind_rfl
    exact specM_bind_run_error _ _ rd
  · refine dispatch op d extra (.wide op.legacy) .add false
      (Decode_Legacy_0_Opcode_03 ip c)
      (fun z v => decodeLegacy0_run_of_opcode03 _ _ _ _ op.legacy.1.1.2.1 (op.read z v)
        (d.mode.after v j)) ?_
      (fun z t b => decodeLegacy0Opcode03_run_of_register z t ip c b)
      (fun z t b => decodeLegacy0Opcode03_run_of_memory z t ip c b)
    intro z t e rd
    unfold Decode_Legacy_0_Opcode_03
    spec_bind_rfl
    exact specM_bind_run_error _ _ rd
  · refine dispatch op d extra (.bytes c) .bitOr false
      (Decode_Legacy_0_Opcode_0A ip c)
      (fun z v => decodeLegacy0_run_of_opcode0A _ _ _ _ op.legacy.1.1.2.1 (op.read z v)
        (d.mode.after v j)) ?_
      (fun z t b => decodeLegacy0Opcode0A_run_of_register z t ip c b)
      (fun z t b => decodeLegacy0Opcode0A_run_of_memory z t ip c b)
    intro z t e rd
    unfold Decode_Legacy_0_Opcode_0A
    spec_bind_rfl
    exact specM_bind_run_error _ _ rd
  · refine dispatch op d extra (.wide op.legacy) .bitOr false
      (Decode_Legacy_0_Opcode_0B ip c)
      (fun z v => decodeLegacy0_run_of_opcode0B _ _ _ _ op.legacy.1.1.2.1 (op.read z v)
        (d.mode.after v j)) ?_
      (fun z t b => decodeLegacy0Opcode0B_run_of_register z t ip c b)
      (fun z t b => decodeLegacy0Opcode0B_run_of_memory z t ip c b)
    intro z t e rd
    unfold Decode_Legacy_0_Opcode_0B
    spec_bind_rfl
    exact specM_bind_run_error _ _ rd

private theorem group12 (op : Opcode i s false c ip x n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (member : x ∈ [0x12,0x13,0x1a,0x1b]) : PathReplay i s := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · refine dispatch op d extra (.bytes c) .adc false
      (Decode_Legacy_0_Opcode_12 ip c)
      (fun z v => decodeLegacy0_run_of_opcode12 _ _ _ _ op.legacy.1.1.2.1 (op.read z v)
        (d.mode.after v j)) ?_
      (fun z t b => decodeLegacy0Opcode12_run_of_register z t ip c b)
      (fun z t b => decodeLegacy0Opcode12_run_of_memory z t ip c b)
    intro z t e rd
    unfold Decode_Legacy_0_Opcode_12
    spec_bind_rfl
    exact specM_bind_run_error _ _ rd
  · refine dispatch op d extra (.wide op.legacy) .adc false
      (Decode_Legacy_0_Opcode_13 ip c)
      (fun z v => decodeLegacy0_run_of_opcode13 _ _ _ _ op.legacy.1.1.2.1 (op.read z v)
        (d.mode.after v j)) ?_
      (fun z t b => decodeLegacy0Opcode13_run_of_register z t ip c b)
      (fun z t b => decodeLegacy0Opcode13_run_of_memory z t ip c b)
    intro z t e rd
    unfold Decode_Legacy_0_Opcode_13
    spec_bind_rfl
    exact specM_bind_run_error _ _ rd
  · refine dispatch op d extra (.bytes c) .sbb false
      (Decode_Legacy_0_Opcode_1A ip c)
      (fun z v => decodeLegacy0_run_of_opcode1A _ _ _ _ op.legacy.1.1.2.1 (op.read z v)
        (d.mode.after v j)) ?_
      (fun z t b => decodeLegacy0Opcode1A_run_of_register z t ip c b)
      (fun z t b => decodeLegacy0Opcode1A_run_of_memory z t ip c b)
    intro z t e rd
    unfold Decode_Legacy_0_Opcode_1A
    spec_bind_rfl
    exact specM_bind_run_error _ _ rd
  · refine dispatch op d extra (.wide op.legacy) .sbb false
      (Decode_Legacy_0_Opcode_1B ip c)
      (fun z v => decodeLegacy0_run_of_opcode1B _ _ _ _ op.legacy.1.1.2.1 (op.read z v)
        (d.mode.after v j)) ?_
      (fun z t b => decodeLegacy0Opcode1B_run_of_register z t ip c b)
      (fun z t b => decodeLegacy0Opcode1B_run_of_memory z t ip c b)
    intro z t e rd
    unfold Decode_Legacy_0_Opcode_1B
    spec_bind_rfl
    exact specM_bind_run_error _ _ rd

private theorem group22 (op : Opcode i s false c ip x n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (member : x ∈ [0x22,0x23,0x2a,0x2b]) : PathReplay i s := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · refine dispatch op d extra (.bytes c) .bitAnd false
      (Decode_Legacy_0_Opcode_22 ip c)
      (fun z v => decodeLegacy0_run_of_opcode22 _ _ _ _ op.legacy.1.1.2.1 (op.read z v)
        (d.mode.after v j)) ?_
      (fun z t b => decodeLegacy0Opcode22_run_of_register z t ip c b)
      (fun z t b => decodeLegacy0Opcode22_run_of_memory z t ip c b)
    intro z t e rd
    unfold Decode_Legacy_0_Opcode_22
    spec_bind_rfl
    exact specM_bind_run_error _ _ rd
  · refine dispatch op d extra (.wide op.legacy) .bitAnd false
      (Decode_Legacy_0_Opcode_23 ip c)
      (fun z v => decodeLegacy0_run_of_opcode23 _ _ _ _ op.legacy.1.1.2.1 (op.read z v)
        (d.mode.after v j)) ?_
      (fun z t b => decodeLegacy0Opcode23_run_of_register z t ip c b)
      (fun z t b => decodeLegacy0Opcode23_run_of_memory z t ip c b)
    intro z t e rd
    unfold Decode_Legacy_0_Opcode_23
    spec_bind_rfl
    exact specM_bind_run_error _ _ rd
  · refine dispatch op d extra (.bytes c) .sub false
      (Decode_Legacy_0_Opcode_2A ip c)
      (fun z v => decodeLegacy0_run_of_opcode2A _ _ _ _ op.legacy.1.1.2.1 (op.read z v)
        (d.mode.after v j)) ?_
      (fun z t b => decodeLegacy0Opcode2A_run_of_register z t ip c b)
      (fun z t b => decodeLegacy0Opcode2A_run_of_memory z t ip c b)
    intro z t e rd
    unfold Decode_Legacy_0_Opcode_2A
    spec_bind_rfl
    exact specM_bind_run_error _ _ rd
  · refine dispatch op d extra (.wide op.legacy) .sub false
      (Decode_Legacy_0_Opcode_2B ip c)
      (fun z v => decodeLegacy0_run_of_opcode2B _ _ _ _ op.legacy.1.1.2.1 (op.read z v)
        (d.mode.after v j)) ?_
      (fun z t b => decodeLegacy0Opcode2B_run_of_register z t ip c b)
      (fun z t b => decodeLegacy0Opcode2B_run_of_memory z t ip c b)
    intro z t e rd
    unfold Decode_Legacy_0_Opcode_2B
    spec_bind_rfl
    exact specM_bind_run_error _ _ rd

private theorem group32 (op : Opcode i s false c ip x n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (member : x ∈ [0x32,0x33,0x38,0x39]) : PathReplay i s := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · refine dispatch op d extra (.bytes c) .bitXor false
      (Decode_Legacy_0_Opcode_32 ip c)
      (fun z v => decodeLegacy0_run_of_opcode32 _ _ _ _ op.legacy.1.1.2.1 (op.read z v)
        (d.mode.after v j)) ?_
      (fun z t b => decodeLegacy0Opcode32_run_of_register z t ip c b)
      (fun z t b => decodeLegacy0Opcode32_run_of_memory z t ip c b)
    intro z t e rd
    unfold Decode_Legacy_0_Opcode_32
    spec_bind_rfl
    exact specM_bind_run_error _ _ rd
  · refine dispatch op d extra (.wide op.legacy) .bitXor false
      (Decode_Legacy_0_Opcode_33 ip c)
      (fun z v => decodeLegacy0_run_of_opcode33 _ _ _ _ op.legacy.1.1.2.1 (op.read z v)
        (d.mode.after v j)) ?_
      (fun z t b => decodeLegacy0Opcode33_run_of_register z t ip c b)
      (fun z t b => decodeLegacy0Opcode33_run_of_memory z t ip c b)
    intro z t e rd
    unfold Decode_Legacy_0_Opcode_33
    spec_bind_rfl
    exact specM_bind_run_error _ _ rd
  · refine dispatch op d extra (.bytes c) .cmp true
      (Decode_Legacy_0_Opcode_38 ip c)
      (fun z v => decodeLegacy0_run_of_opcode38 _ _ _ _ op.legacy.1.1.2.1 (op.read z v)
        (d.mode.after v j)) ?_
      (fun z t b => decodeLegacy0Opcode38_run_of_register z t ip c b)
      (fun z t b => decodeLegacy0Opcode38_run_of_memory z t ip c b)
    intro z t e rd
    unfold Decode_Legacy_0_Opcode_38
    spec_bind_rfl
    exact specM_bind_run_error _ _ rd
  · refine dispatch op d extra (.wide op.legacy) .cmp true
      (Decode_Legacy_0_Opcode_39 ip c)
      (fun z v => decodeLegacy0_run_of_opcode39 _ _ _ _ op.legacy.1.1.2.1 (op.read z v)
        (d.mode.after v j)) ?_
      (fun z t b => decodeLegacy0Opcode39_run_of_register z t ip c b)
      (fun z t b => decodeLegacy0Opcode39_run_of_memory z t ip c b)
    intro z t e rd
    unfold Decode_Legacy_0_Opcode_39
    spec_bind_rfl
    exact specM_bind_run_error _ _ rd

private theorem group3A (op : Opcode i s false c ip x n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (member : x ∈ [0x3a,0x3b,0x84,0x85]) : PathReplay i s := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · refine dispatch op d extra (.bytes c) .cmp false
      (Decode_Legacy_0_Opcode_3A ip c)
      (fun z v => decodeLegacy0_run_of_opcode3A _ _ _ _ op.legacy.1.1.2.1 (op.read z v)
        (d.mode.after v j)) ?_
      (fun z t b => decodeLegacy0Opcode3A_run_of_register z t ip c b)
      (fun z t b => decodeLegacy0Opcode3A_run_of_memory z t ip c b)
    intro z t e rd
    unfold Decode_Legacy_0_Opcode_3A
    spec_bind_rfl
    exact specM_bind_run_error _ _ rd
  · refine dispatch op d extra (.wide op.legacy) .cmp false
      (Decode_Legacy_0_Opcode_3B ip c)
      (fun z v => decodeLegacy0_run_of_opcode3B _ _ _ _ op.legacy.1.1.2.1 (op.read z v)
        (d.mode.after v j)) ?_
      (fun z t b => decodeLegacy0Opcode3B_run_of_register z t ip c b)
      (fun z t b => decodeLegacy0Opcode3B_run_of_memory z t ip c b)
    intro z t e rd
    unfold Decode_Legacy_0_Opcode_3B
    spec_bind_rfl
    exact specM_bind_run_error _ _ rd
  · refine dispatch op d extra (.bytes c) .test true
      (Decode_Legacy_0_Opcode_84 ip c)
      (fun z v => decodeLegacy0_run_of_opcode84 _ _ _ _ op.legacy.1.1.2.1 (op.read z v)
        (d.mode.after v j)) ?_
      (fun z t b => decodeLegacy0Opcode84_run_of_register z t ip c b)
      (fun z t b => decodeLegacy0Opcode84_run_of_memory z t ip c b)
    intro z t e rd
    unfold Decode_Legacy_0_Opcode_84
    spec_bind_rfl
    exact specM_bind_run_error _ _ rd
  · refine dispatch op d extra (.wide op.legacy) .test true
      (Decode_Legacy_0_Opcode_85 ip c)
      (fun z v => decodeLegacy0_run_of_opcode85 _ _ _ _ op.legacy.1.1.2.1 (op.read z v)
        (d.mode.after v j)) ?_
      (fun z t b => decodeLegacy0Opcode85_run_of_register z t ip c b)
      (fun z t b => decodeLegacy0Opcode85_run_of_memory z t ip c b)
    intro z t e rd
    unfold Decode_Legacy_0_Opcode_85
    spec_bind_rfl
    exact specM_bind_run_error _ _ rd

end AluSource

theorem Opcode.aluSource [inst : Bindings] {i : Fin 16} {s : BusCpu} {c : Instruction_Context}
    {ip : Addr} {x : BitVec 8} {n j : Nat} {keep : Bool}
    (op : Opcode i s false c ip x n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (member : x ∈ aluSourcePrimary) : PathReplay i s := by
  simp only [aluSourcePrimary,List.mem_append,or_assoc] at member
  rcases member with a | b | q | e | t
  · exact AluSource.group02 op d extra a
  · exact AluSource.group12 op d extra b
  · exact AluSource.group22 op d extra q
  · exact AluSource.group32 op d extra e
  · exact AluSource.group3A op d extra t

end Kernel.Proofs.Direct.UserInstr
