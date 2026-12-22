import Kernel.Proofs.UserRunMathPair
import X86Proofs.Step.Decode.Legacy1OpcodeAF
import X86Proofs.Step.Decode.Legacy1OpcodeBC
import X86Proofs.Step.Decode.Legacy1OpcodeBD

namespace Kernel.Proofs.Direct.UserInstr.Multiply
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

variable [inst : Bindings] {i : Fin 16} {s z t : BusCpu} {n j : Nat} {ip : Addr}
  {c : Instruction_Context} {keep : Bool}

theorem product (op : Opcode i s true c ip 0xaf n j keep)
    (d : DecoderState inst i s) (extra : OperandState s) : PathReplay i s := by
  have dispatch : op.RunsForm j (Decode_Legacy_1_Opcode_AF ip c) := fun z v =>
    decodeLegacy1_run_of_opcodeAF _ _ _ _ op.legacy.1.1.2.1 (d.mode.after v j) (op.read z v)
  have fail (z t : BusCpu) (err : Prefix.Error)
      (rd : (Mem_Fetch (BitVec.add ip 1#64) 8).run z = (.error err,t)) :
      (Decode_Legacy_1_Opcode_AF ip c).run z = (.error err,t) := by
    unfold Decode_Legacy_1_Opcode_AF
    spec_bind_rfl
    exact specM_bind_run_error _ _ rd
  have ok (z t : BusCpu) (b : BitVec 8)
      (rd : (Mem_Fetch (BitVec.add ip 1#64) 8).run z = (.ok b,t))
      (m : In64BitMode t) (f : DecoderFeatures t) :
      (Decode_Legacy_1_Opcode_AF ip c).run z = (PairOp.product.body ip c b).run t := by
    unfold PairOp.body
    split
    · exact decodeLegacy1OpcodeAF_run_of_register z t ip c b (by assumption) m f rd
    · exact decodeLegacy1OpcodeAF_run_of_memory z t ip c b (by assumption) m f rd
  rcases op.modRM d _ dispatch fail (PairOp.product.body ip c) ok with done | ⟨b,k,form⟩
  · exact done
  exact PairOp.product.replay op d extra (fun eq => by contradiction) b k form

theorem forward (op : Opcode i s true c ip 0xbc n j keep)
    (d : DecoderState inst i s) (extra : OperandState s) : PathReplay i s := by
  have dispatch : op.RunsForm j (Decode_Legacy_1_Opcode_BC ip c) := fun z v =>
    decodeLegacy1_run_of_opcodeBC _ _ _ _ op.legacy.1.1.2.1 (d.mode.after v j) (op.read z v)
  have fail (z t : BusCpu) (err : Prefix.Error)
      (rd : (Mem_Fetch (BitVec.add ip 1#64) 8).run z = (.error err,t)) :
      (Decode_Legacy_1_Opcode_BC ip c).run z = (.error err,t) := by
    unfold Decode_Legacy_1_Opcode_BC
    spec_bind_rfl
    exact specM_bind_run_error _ _ rd
  have ok (z t : BusCpu) (b : BitVec 8)
      (rd : (Mem_Fetch (BitVec.add ip 1#64) 8).run z = (.ok b,t))
      (m : In64BitMode t) (f : DecoderFeatures t) :
      (Decode_Legacy_1_Opcode_BC ip c).run z = (PairOp.forward.body ip c b).run t := by
    unfold PairOp.body
    split
    · exact decodeLegacy1OpcodeBC_run_of_register z t ip c b (by assumption) m f rd
    · exact decodeLegacy1OpcodeBC_run_of_memory z t ip c b (by assumption) m f rd
  rcases op.modRM d _ dispatch fail (PairOp.forward.body ip c) ok with done | ⟨b,k,form⟩
  · exact done
  exact PairOp.forward.replay op d extra (fun eq => by contradiction) b k form

omit inst in
private theorem selectBD (c : Instruction_Context) (b : BitVec 8) (cp : Bool) :
    Select_Legacy_1_Opcode_BD c true cp b = .ok
      (if c.rep_prefix = 243 ∧ cp = true then if b.extractLsb' 6 2 = 3 then 1 else 2
       else if c.rep_prefix = 0 ∨ c.rep_prefix = 242 ∨ c.rep_prefix = 243 then
         if b.extractLsb' 6 2 = 3 then 3 else 4
       else 0) := by
  by_cases f : c.rep_prefix = 243
  · cases cp <;> by_cases md : b.extractLsb' 6 2 = 3#2 <;>
      simp [Select_Legacy_1_Opcode_BD,x86_runtime,pure,Except.pure,f,md,
        HAnd.hAnd,AndOp.and,strictAnd,HOr.hOr,OrOp.or,strictOr]
  by_cases p : c.rep_prefix = 0
  · by_cases md : b.extractLsb' 6 2 = 3#2 <;>
      simp [Select_Legacy_1_Opcode_BD,x86_runtime,pure,Except.pure,p,md,
        HAnd.hAnd,AndOp.and,strictAnd,HOr.hOr,OrOp.or,strictOr]
  by_cases q : c.rep_prefix = 242 <;> by_cases md : b.extractLsb' 6 2 = 3#2 <;>
    simp [Select_Legacy_1_Opcode_BD,x86_runtime,pure,Except.pure,q,p,f,md,
      HAnd.hAnd,AndOp.and,strictAnd,HOr.hOr,OrOp.or,strictOr]

private def bodyBD (ip : Addr) (c : Instruction_Context) (b : BitVec 8) (cp : Bool) :
    Prefix.SM Unit :=
  if c.rep_prefix = 243 ∧ cp = true then PairOp.count.body ip c b
  else if c.rep_prefix = 0 ∨ c.rep_prefix = 242 ∨ c.rep_prefix = 243 then
    PairOp.reverse.body ip c b
  else Unimplemented_Feature "unselected instruction form" false true

private theorem decodeBD (c : Instruction_Context) (b : BitVec 8) (cp : Bool)
    (rd : (Mem_Fetch (BitVec.add ip 1#64) 8).run z = (.ok b,t)) (m : In64BitMode t)
    (feat : Prelude.ReportsCPUFeature inst.processor t CPUID_LZCNT_Encoding cp) :
    (Decode_Legacy_1_Opcode_BD ip c).run z = (bodyBD ip c b cp).run t := by
  unfold Decode_Legacy_1_Opcode_BD
  spec_bind_rfl
  spec_bind_with rd
  spec_bind_with m
  spec_bind_with (readCPUIDFeature_run feat)
  rw [selectBD]
  unfold bodyBD PairOp.body
  repeat' first | split | rfl
  all_goals
    spec_bind_rfl
    spec_bind_rfl
    exact specM_bind_pure_unit_run _ t

theorem reverse (op : Opcode i s true c ip 0xbd n j keep)
    (d : DecoderState inst i s) (extra : OperandState s) : PathReplay i s := by
  have dispatch : op.RunsForm j (Decode_Legacy_1_Opcode_BD ip c) := fun z v =>
    decodeLegacy1_run_of_opcodeBD _ _ _ _ op.legacy.1.1.2.1 (d.mode.after v j) (op.read z v)
  obtain ⟨out,k,f,read⟩ := d.bytes.fetch (n := j) (BitVec.add ip 1#64)
  cases out with
  | error e =>
    refine op.fetchError d k (f e rfl) ?_
    intro z v
    rw [dispatch z v]
    unfold Decode_Legacy_1_Opcode_BD
    apply congrArg some
    spec_bind_rfl
    exact specM_bind_run_error _ _ (read z v)
  | ok b =>
    obtain ⟨cp,feat⟩ := d.hardware.machine.env.features s CPUID_LZCNT_Encoding
    have form : op.RunsForm k (bodyBD ip c b cp) := by
      intro z v
      exact (dispatch z v).trans (congrArg some (decodeBD c b cp (read z v)
        (d.mode.after v k) (reportsCPUFeature_of_sameControls (v.same k) feat)))
    unfold bodyBD at form
    split at form
    · rename_i yes
      exact PairOp.count.replay op d extra (fun _ => yes.2 ▸ feat) b k form
    · split at form
      · exact PairOp.reverse.replay op d extra (fun eq => by contradiction) b k form
      · exact op.unselected k form

end Kernel.Proofs.Direct.UserInstr.Multiply
