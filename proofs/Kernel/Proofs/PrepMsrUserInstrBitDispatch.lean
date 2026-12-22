import Kernel.Proofs.PrepMsrUserInstrBitIndex
import X86Proofs.Step.Escape
import X86Proofs.Step.Decode.Legacy1OpcodeA3
import X86Proofs.Step.Decode.Legacy1OpcodeAB
import X86Proofs.Step.Decode.Legacy1OpcodeB3
import X86Proofs.Step.Decode.Legacy1OpcodeBB

namespace Kernel.Proofs.Direct.UserInstr.BitForm
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option backward.isDefEq.lazyWhnfCore false
set_option pp.structureInstances false

variable [inst : Bindings] {i : Fin 16} {s : BusCpu} {n j k : Nat}
  {ip : Addr} {c : Instruction_Context} {keep : Bool} {byte : BitVec 8}

def indexed (kind : Option Edit) (ip : Addr) (c : Instruction_Context) (b : BitVec 8) :
    Prefix.SM Unit :=
  if b.extractLsb' 6 2 = 3#2 then regIndex kind (BitVec.add ip 2#64) c
    (b.extractLsb' 3 3) (b.extractLsb' 0 3)
  else memIndex kind c.lock_prefix_present (BitVec.add ip 2#64) c
    (b.extractLsb' 6 2) (b.extractLsb' 3 3) (b.extractLsb' 0 3)

theorem indexCase (op : Opcode i s true c ip byte n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (kind : Option Edit) (b : BitVec 8)
    (form : op.RunsForm k (indexed kind ip c b)) : PathReplay i s := by
  unfold indexed at form
  split at form
  · exact Accepts.regIndex (op := op) (k := k) d kind _ _ form
  · rename_i hm
    exact Accepts.memIndex (op := op) (k := k) d extra kind c.lock_prefix_present _ _ _ hm form

theorem decodeA3 (ip : Addr) (c : Instruction_Context) (s t : BusCpu) (b : BitVec 8)
    (read : (Mem_Fetch (BitVec.add ip 1#64) 8).run s = (.ok b,t))
    (m : In64BitMode t) (f : DecoderFeatures t) :
    (Decode_Legacy_1_Opcode_A3 ip c).run s = (indexed none ip c b).run t := by
  unfold indexed
  split
  · rename_i md
    exact decodeLegacy1OpcodeA3_run_of_register s t ip c b md m f read
  · rename_i md
    exact decodeLegacy1OpcodeA3_run_of_memory s t ip c b md m f read

theorem opA3 (op : Opcode i s true c ip 0xA3 n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) : PathReplay i s := by
  have dispatch : op.RunsForm j (Decode_Legacy_1_Opcode_A3 ip c) := fun z v =>
    decodeLegacy1_run_of_opcodeA3 _ _ _ _ op.legacy.1.1.2.1 (d.mode.after v j) (op.read z v)
  have fail (z u : BusCpu) (e : Prefix.Error)
      (read : (Mem_Fetch (BitVec.add ip 1#64) 8).run z = (.error e,u)) :
      (Decode_Legacy_1_Opcode_A3 ip c).run z = (.error e,u) := by
    unfold Decode_Legacy_1_Opcode_A3
    spec_bind_rfl
    exact specM_bind_run_error _ _ read
  rcases op.modRM d _ dispatch fail (indexed none ip c) (decodeA3 ip c) with
      done | ⟨b,k,form⟩
  · exact done
  · exact indexCase op d extra none b form

theorem decodeAB (ip : Addr) (c : Instruction_Context) (s t : BusCpu) (b : BitVec 8)
    (read : (Mem_Fetch (BitVec.add ip 1#64) 8).run s = (.ok b,t))
    (m : In64BitMode t) (f : DecoderFeatures t) :
    (Decode_Legacy_1_Opcode_AB ip c).run s = (indexed (some .set) ip c b).run t := by
  unfold indexed
  split
  · rename_i md
    exact decodeLegacy1OpcodeAB_run_of_register s t ip c b md m f read
  · rename_i md
    cases lock : c.lock_prefix_present
    · exact decodeLegacy1OpcodeAB_run_of_memory s t ip c b md lock m f read
    · exact decodeLegacy1OpcodeAB_run_of_memory_lock s t ip c b md lock m f read

theorem opAB (op : Opcode i s true c ip 0xAB n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) : PathReplay i s := by
  have dispatch : op.RunsForm j (Decode_Legacy_1_Opcode_AB ip c) := fun z v =>
    decodeLegacy1_run_of_opcodeAB _ _ _ _ op.legacy.1.1.2.1 (d.mode.after v j) (op.read z v)
  have fail (z u : BusCpu) (e : Prefix.Error)
      (read : (Mem_Fetch (BitVec.add ip 1#64) 8).run z = (.error e,u)) :
      (Decode_Legacy_1_Opcode_AB ip c).run z = (.error e,u) := by
    unfold Decode_Legacy_1_Opcode_AB
    spec_bind_rfl
    exact specM_bind_run_error _ _ read
  rcases op.modRM d _ dispatch fail (indexed (some .set) ip c) (decodeAB ip c) with
      done | ⟨b,k,form⟩
  · exact done
  · exact indexCase op d extra (some .set) b form

theorem decodeB3 (ip : Addr) (c : Instruction_Context) (s t : BusCpu) (b : BitVec 8)
    (read : (Mem_Fetch (BitVec.add ip 1#64) 8).run s = (.ok b,t))
    (m : In64BitMode t) (f : DecoderFeatures t) :
    (Decode_Legacy_1_Opcode_B3 ip c).run s = (indexed (some .reset) ip c b).run t := by
  unfold indexed
  split
  · rename_i md
    exact decodeLegacy1OpcodeB3_run_of_register s t ip c b md m f read
  · rename_i md
    cases lock : c.lock_prefix_present
    · exact decodeLegacy1OpcodeB3_run_of_memory s t ip c b md lock m f read
    · exact decodeLegacy1OpcodeB3_run_of_memory_lock s t ip c b md lock m f read

theorem opB3 (op : Opcode i s true c ip 0xB3 n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) : PathReplay i s := by
  have dispatch : op.RunsForm j (Decode_Legacy_1_Opcode_B3 ip c) := fun z v =>
    decodeLegacy1_run_of_opcodeB3 _ _ _ _ op.legacy.1.1.2.1 (d.mode.after v j) (op.read z v)
  have fail (z u : BusCpu) (e : Prefix.Error)
      (read : (Mem_Fetch (BitVec.add ip 1#64) 8).run z = (.error e,u)) :
      (Decode_Legacy_1_Opcode_B3 ip c).run z = (.error e,u) := by
    unfold Decode_Legacy_1_Opcode_B3
    spec_bind_rfl
    exact specM_bind_run_error _ _ read
  rcases op.modRM d _ dispatch fail (indexed (some .reset) ip c) (decodeB3 ip c) with
      done | ⟨b,k,form⟩
  · exact done
  · exact indexCase op d extra (some .reset) b form

theorem decodeBB (ip : Addr) (c : Instruction_Context) (s t : BusCpu) (b : BitVec 8)
    (read : (Mem_Fetch (BitVec.add ip 1#64) 8).run s = (.ok b,t))
    (m : In64BitMode t) (f : DecoderFeatures t) :
    (Decode_Legacy_1_Opcode_BB ip c).run s = (indexed (some .flip) ip c b).run t := by
  unfold indexed
  split
  · rename_i md
    exact decodeLegacy1OpcodeBB_run_of_register s t ip c b md m f read
  · rename_i md
    cases lock : c.lock_prefix_present
    · exact decodeLegacy1OpcodeBB_run_of_memory s t ip c b md lock m f read
    · exact decodeLegacy1OpcodeBB_run_of_memory_lock s t ip c b md lock m f read

theorem opBB (op : Opcode i s true c ip 0xBB n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) : PathReplay i s := by
  have dispatch : op.RunsForm j (Decode_Legacy_1_Opcode_BB ip c) := fun z v =>
    decodeLegacy1_run_of_opcodeBB _ _ _ _ op.legacy.1.1.2.1 (d.mode.after v j) (op.read z v)
  have fail (z u : BusCpu) (e : Prefix.Error)
      (read : (Mem_Fetch (BitVec.add ip 1#64) 8).run z = (.error e,u)) :
      (Decode_Legacy_1_Opcode_BB ip c).run z = (.error e,u) := by
    unfold Decode_Legacy_1_Opcode_BB
    spec_bind_rfl
    exact specM_bind_run_error _ _ read
  rcases op.modRM d _ dispatch fail (indexed (some .flip) ip c) (decodeBB ip c) with
      done | ⟨b,k,form⟩
  · exact done
  · exact indexCase op d extra (some .flip) b form

end Kernel.Proofs.Direct.UserInstr.BitForm
