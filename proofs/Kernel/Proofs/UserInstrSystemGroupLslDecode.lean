import Kernel.Proofs.UserInstrSystemGroupLslMem

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Statement
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

namespace LslDecode
variable [inst : Bindings]

theorem dispatch (s u : BusCpu) (ip : Addr) (c : Instruction_Context)
    (hrex2 : c.rex2_prefix_present = false) (hmode : In64BitMode u)
    (hfetch : (Mem_Fetch ip 8).run s = (.ok 0x03,u)) :
    (Decode_Legacy_1 ip c).run s = some ((Decode_Legacy_1_Opcode_03 ip c).run u) := by
  unfold Decode_Legacy_1
  rw [ite_eq_right (fun h => Bool.false_ne_true (hrex2.symm.trans h))]
  rw [partialSpecM_liftTotal_bind_run _ _ hfetch]
  rw [partialSpecM_liftTotal_bind_run _ _ hmode]
  rfl

omit inst in
theorem selectRegister (c : Instruction_Context) (b : BitVec 8) (hm : b.extractLsb' 6 2 = 3#2) :
    Select_Legacy_1_Opcode_03 c true b = .ok 1 := by
  simp [Select_Legacy_1_Opcode_03,x86_runtime,pure,Except.pure,hm,HAnd.hAnd,AndOp.and,strictAnd]

omit inst in
theorem selectMemory (c : Instruction_Context) (b : BitVec 8) (hm : b.extractLsb' 6 2 ≠ 3#2) :
    Select_Legacy_1_Opcode_03 c true b = .ok 2 := by
  simp [Select_Legacy_1_Opcode_03,x86_runtime,pure,Except.pure,hm,HAnd.hAnd,AndOp.and,strictAnd]

def body (ip : Addr) (c : Instruction_Context) (b : BitVec 8) : Prefix.SM Unit :=
  if b.extractLsb' 6 2 = 3#2 then
    Instructions.LSL_GPRv_GPRz (BitVec.add ip 2#64) c (b.extractLsb' 3 3) (b.extractLsb' 0 3)
  else
    Instructions.LSL_GPRv_MEMw (BitVec.add ip 2#64) c (b.extractLsb' 6 2) (b.extractLsb' 3 3)
      (b.extractLsb' 0 3)

theorem selected (ip : Addr) (c : Instruction_Context) (s t : BusCpu) (b : BitVec 8)
    (read : (Mem_Fetch (BitVec.add ip 1#64) 8).run s = (.ok b,t))
    (m : In64BitMode t) (f : DecoderFeatures t) :
    (Decode_Legacy_1_Opcode_03 ip c).run s = (body ip c b).run t := by
  unfold body
  split
  · rename_i hm
    unfold Decode_Legacy_1_Opcode_03
    decode_modrm_form s t ip read m f (selectRegister c b hm)
  · rename_i hm
    unfold Decode_Legacy_1_Opcode_03
    decode_modrm_form s t ip read m f (selectMemory c b hm)

end LslDecode

variable [inst : Bindings] {i : Fin 16} {s : BusCpu} {c : Instruction_Context}
  {ip : Addr} {n j : Nat} {keep : Bool}

theorem Opcode.lslGroup (op : Opcode i s true c ip 0x03 n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (gap : WordAt s.external.ram 0x1200018 0x00cf13000000ffff) :
    PathReplay i s := by
  have start : op.RunsForm j (Decode_Legacy_1_Opcode_03 ip c) := fun z v =>
    LslDecode.dispatch _ _ _ _ op.legacy.1.1.2.1 (d.mode.after v j) (op.read z v)
  have fail (z u : BusCpu) (e : Prefix.Error)
      (read : (Mem_Fetch (BitVec.add ip 1#64) 8).run z = (.error e,u)) :
      (Decode_Legacy_1_Opcode_03 ip c).run z = (.error e,u) := by
    unfold Decode_Legacy_1_Opcode_03
    spec_bind_rfl
    exact specM_bind_run_error _ _ read
  rcases op.modRM d _ start fail (LslDecode.body ip c) (LslDecode.selected ip c) with
    done | ⟨b,k,form⟩
  · exact done
  unfold LslDecode.body at form
  split at form
  · exact op.lslRegister d gap k _ _ form
  · rename_i hm
    exact op.lslMemory d extra gap k _ _ _ hm form

end Kernel.Proofs.Direct.UserInstr
