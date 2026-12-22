import Kernel.Proofs.UserInstrModRM
import X86Proofs.Step.Decode.Legacy1Opcode19
import X86Proofs.Step.Decode.Legacy1Opcode1F

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable [inst : Bindings] {i : Fin 16} {s t : BusCpu} {n j : Nat} {ip : Addr}
  {c : Instruction_Context} {keep : Bool} {x : BitVec 8}

def nopBody (ip : Addr) (c : Instruction_Context) (b : BitVec 8) : Prefix.SM Unit :=
  if b.extractLsb' 6 2 = 3 then Instructions.NOP_90 (BitVec.add ip 2#64) c else
    Instructions.NOP_MEMv_GPRv_0F19 (BitVec.add ip 2#64) c (b.extractLsb' 6 2)
      (b.extractLsb' 0 3)

theorem Opcode.nopParsed (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (k : Nat) (mod : BitVec 2) (rm : BitVec 3) (hm : mod ≠ 3)
    (form : op.RunsForm k (Instructions.NOP_MEMv_GPRv_0F19 (BitVec.add ip 2#64) c mod rm)) :
    PathReplay i s := by
  obtain ⟨r,l,f,ok,run⟩ := d.address op.legacy k (BitVec.add ip 2#64) mod rm 1 hm
  cases r with
  | error e =>
    refine op.fetchError d l (f e rfl) ?_
    intro z v
    rw [form z v]
    unfold Instructions.NOP_MEMv_GPRv_0F19
    exact congrArg some (specM_bind_run_error _ _ (run z v))
  | ok p =>
    obtain ⟨off,seg,next,rip,rsp⟩ := p
    have adv := (ok off seg next rip rsp rfl).2
    refine op.nopAt d l next (.afterModRM (op.low d) adv) ?_
    intro z v
    rw [form z v]
    unfold Instructions.NOP_MEMv_GPRv_0F19
    apply congrArg some
    spec_bind_with (run z v)
    rfl

theorem Opcode.nopBodyRun (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (k : Nat) (b : BitVec 8) (form : op.RunsForm k (nopBody ip c b)) : PathReplay i s := by
  unfold nopBody at form
  split at form
  · exact op.nopAt d k _ (Canonical.next (op.low d) (k := 2) (by decide)) form
  · rename_i hm
    exact op.nopParsed d k _ _ hm form

private theorem nop19 (ip : Addr) (c : Instruction_Context) (s t : BusCpu) (b : BitVec 8)
    (read : (Mem_Fetch (BitVec.add ip 1#64) 8).run s = (.ok b,t))
    (m : In64BitMode t) (f : DecoderFeatures t) :
    (Decode_Legacy_1_Opcode_19 ip c).run s = (nopBody ip c b).run t := by
  unfold nopBody
  split
  · rename_i hm
    exact decodeLegacy1Opcode19_run_of_nop_register s t ip c b hm m f read
  · rename_i hm
    exact decodeLegacy1Opcode19_run_of_nop_memory s t ip c b hm m f read

def nopAliases : List (BitVec 8) := [0x19,0x1a,0x1b,0x1c,0x1d]

private theorem dispatch19 (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (member : x ∈ nopAliases) : op.RunsForm j (Decode_Legacy_1_Opcode_19 ip c) := by
  intro z v
  have rex := op.legacy.1.1.2.1
  have m := d.mode.after v j
  have read := op.read z v
  simp only [nopAliases,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · exact decodeLegacy1_run_of_opcode19 _ _ _ _ rex m read
  · exact decodeLegacy1_run_of_opcode1A _ _ _ _ rex m read
  · exact decodeLegacy1_run_of_opcode1B _ _ _ _ rex m read
  · exact decodeLegacy1_run_of_opcode1C _ _ _ _ rex m read
  · exact decodeLegacy1_run_of_opcode1D _ _ _ _ rex m read

theorem Opcode.nopAliasesRun (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (member : x ∈ nopAliases) : PathReplay i s := by
  have fail (z u : BusCpu) (e : Prefix.Error)
      (read : (Mem_Fetch (BitVec.add ip 1#64) 8).run z = (.error e,u)) :
      (Decode_Legacy_1_Opcode_19 ip c).run z = (.error e,u) := by
    unfold Decode_Legacy_1_Opcode_19
    spec_bind_rfl
    exact specM_bind_run_error _ _ read
  rcases op.modRM d _ (dispatch19 op d member) fail (nopBody ip c) (nop19 ip c) with
    done | ⟨b,k,form⟩
  · exact done
  · exact op.nopBodyRun d k b form

private def nop1FBody (ip : Addr) (c : Instruction_Context) (b : BitVec 8) : Prefix.SM Unit :=
  if b.extractLsb' 6 2 = 3 then Instructions.NOP_90 (BitVec.add ip 2#64) c else
    Instructions.NOP_MEMv_0F1F (BitVec.add ip 2#64) c (b.extractLsb' 6 2) (b.extractLsb' 0 3)

private theorem nop1F (ip : Addr) (c : Instruction_Context) (s t : BusCpu) (b : BitVec 8)
    (read : (Mem_Fetch (BitVec.add ip 1#64) 8).run s = (.ok b,t))
    (m : In64BitMode t) (f : DecoderFeatures t) :
    (Decode_Legacy_1_Opcode_1F ip c).run s = (nop1FBody ip c b).run t := by
  unfold nop1FBody
  split
  · rename_i hm
    replace hm : b.extractLsb' 6 2 = 3#2 := hm
    have sel : Select_Legacy_1_Opcode_1F c true b = .ok 1 := by
      simp [Select_Legacy_1_Opcode_1F,x86_runtime,pure,Except.pure,hm,HAnd.hAnd,AndOp.and,strictAnd]
    have run : (Decode_Legacy_1_Opcode_1F ip c).run s =
        (Instructions.NOP_GPRv_0F1F (BitVec.add ip 2#64) c).run t := by
      unfold Decode_Legacy_1_Opcode_1F
      decode_modrm_form s t ip read m f sel
    exact run
  · rename_i hm
    replace hm : b.extractLsb' 6 2 ≠ 3#2 := hm
    have sel : Select_Legacy_1_Opcode_1F c true b = .ok 2 := by
      simp [Select_Legacy_1_Opcode_1F,x86_runtime,pure,Except.pure,hm,HAnd.hAnd,AndOp.and,strictAnd]
    unfold Decode_Legacy_1_Opcode_1F
    decode_modrm_form s t ip read m f sel

theorem Opcode.nop1FRun (op : Opcode i s true c ip 0x1f n j keep)
    (d : DecoderState inst i s) : PathReplay i s := by
  have dispatch : op.RunsForm j (Decode_Legacy_1_Opcode_1F ip c) := fun z v =>
    decodeLegacy1_run_of_opcode1F _ _ _ _ op.legacy.1.1.2.1 (d.mode.after v j) (op.read z v)
  have fail (z u : BusCpu) (e : Prefix.Error)
      (read : (Mem_Fetch (BitVec.add ip 1#64) 8).run z = (.error e,u)) :
      (Decode_Legacy_1_Opcode_1F ip c).run z = (.error e,u) := by
    unfold Decode_Legacy_1_Opcode_1F
    spec_bind_rfl
    exact specM_bind_run_error _ _ read
  rcases op.modRM d _ dispatch fail (nop1FBody ip c) (nop1F ip c) with done | ⟨b,k,form⟩
  · exact done
  unfold nop1FBody at form
  split at form
  · exact op.nopAt d k _ (Canonical.next (op.low d) (k := 2) (by decide)) form
  · rename_i hm
    exact op.nopMemory d k _ _ hm form

end Kernel.Proofs.Direct.UserInstr
