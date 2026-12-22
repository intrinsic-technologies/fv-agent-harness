import Kernel.Proofs.PrepNmiUserInstrIndirect

namespace Kernel.Proofs.Direct.UserInstr.Branch
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.maxSteps 500

variable {mr : BitVec 8} {c : Instruction_Context} {ip : Addr} {s t z : BusCpu}
  {i : Fin 16} {n j k : Nat} {keep : Bool}

def Reserved (mr : BitVec 8) : Prop :=
  (mr.extractLsb' 6 2 = 3 ∧ mr.extractLsb' 3 3 = 3) ∨
  (mr.extractLsb' 6 2 = 3 ∧ mr.extractLsb' 3 3 = 5) ∨ mr.extractLsb' 3 3 = 7

theorem reservedForm (c : Instruction_Context) (bad : Reserved mr) :
    Select_Legacy_0_Opcode_FF c true mr = .ok 0 := by
  rcases bad with ⟨md,r⟩ | ⟨md,r⟩ | r
  · simp [Select_Legacy_0_Opcode_FF,x86_runtime,pure,Except.pure,md,r,HAnd.hAnd,AndOp.and,strictAnd]
  · simp [Select_Legacy_0_Opcode_FF,x86_runtime,pure,Except.pure,md,r,HAnd.hAnd,AndOp.and,strictAnd]
  · simp [Select_Legacy_0_Opcode_FF,x86_runtime,pure,Except.pure,r,HAnd.hAnd,AndOp.and,strictAnd]

theorem farForm (c : Instruction_Context) (md : mr.extractLsb' 6 2 ≠ 3)
    (isCall : Bool) (sel : mr.extractLsb' 3 3 = if isCall then 3 else 5) :
    Select_Legacy_0_Opcode_FF c true mr = .ok (if isCall then 5 else 6) := by
  cases isCall <;> simp [Select_Legacy_0_Opcode_FF,x86_runtime,pure,Except.pure,
    sel,HAnd.hAnd,AndOp.and,strictAnd] <;> exact md

variable [inst : Bindings]

theorem reservedRun (c : Instruction_Context) (bad : Reserved mr)
    (byte : (Mem_Fetch (BitVec.add ip 1#64) 8).run s = (.ok mr,t))
    (mode : In64BitMode t) (feat : DecoderFeatures t) :
    (Decode_Legacy_0_Opcode_FF ip c).run s = (.error Prefix.ud,t) := by
  unfold Decode_Legacy_0_Opcode_FF
  refine (specM_bind_run (liftM (Std.Bits.Add_int (n := 64) ip 1)) _ (s := s) rfl).trans ?_
  refine (specM_bind_run _ _ byte).trans ?_
  decoder_select t mode feat [] (reservedForm c bad)
  simp only [Int.reduceBEq,Bool.false_eq_true,↓reduceIte]
  spec_bind_with mode
  rcases bad with ⟨md,r⟩ | ⟨md,r⟩ | r
  · simp [x86_runtime,md,r,HAnd.hAnd,AndOp.and,strictAnd]
    rfl
  · simp [x86_runtime,md,r,HAnd.hAnd,AndOp.and,strictAnd]
    spec_bind_with mode
    rfl
  · simp [x86_runtime,r,HAnd.hAnd,AndOp.and,strictAnd]
    spec_bind_with mode
    spec_bind_with mode
    rfl

theorem reservedFF (op : Opcode i s false c ip 0xff n j keep) (d : DecoderState inst i s)
    (byte : ModRM i s ip j k mr) (bad : Reserved mr) : PathReplay i s := by
  refine locked (k := k) op d ?_
  intro z v
  exact (decodeLegacy0_run_of_opcodeFF _ _ _ _ op.legacy.1.1.2.1 (op.read z v)
    (d.mode.after v j)).trans (congrArg some (reservedRun c bad (byte z v) (d.mode.after v k)
      (features d.hardware.machine.env _)))

theorem farDecode (c : Instruction_Context) (md : mr.extractLsb' 6 2 ≠ 3)
    (isCall : Bool) (sel : mr.extractLsb' 3 3 = if isCall then 3 else 5)
    (byte : (Mem_Fetch (BitVec.add ip 1#64) 8).run s = (.ok mr,t))
    (mode : In64BitMode t) (feat : DecoderFeatures t) :
    (Decode_Legacy_0_Opcode_FF ip c).run s =
      (if isCall then X86.Instructions.CALL_FAR_MEMp2 (BitVec.add ip 2#64) c
        (mr.extractLsb' 6 2) (mr.extractLsb' 0 3) else
       X86.Instructions.JMP_FAR_MEMp2 (BitVec.add ip 2#64) c
        (mr.extractLsb' 6 2) (mr.extractLsb' 0 3)).run t := by
  have index := farForm c md isCall sel
  unfold Decode_Legacy_0_Opcode_FF
  cases isCall
  · change Select_Legacy_0_Opcode_FF c true mr = .ok 6 at index
    decode_modrm_form s t ip byte mode feat index
  · change Select_Legacy_0_Opcode_FF c true mr = .ok 5 at index
    decode_modrm_form s t ip byte mode feat index

theorem ffFetchFault (op : Opcode i s false c ip 0xff n j keep) (d : DecoderState inst i s)
    {e : Prefix.Error} (fault : Prefix.Fault e)
    (fetch : ∀ z, Prefix.Variant i s z → (Mem_Fetch (BitVec.add ip 1#64) 8).run
      (afterFetches z j) = (.error e,afterFetches z k)) : PathReplay i s := by
  refine fetchFault (k := k) op d fault ?_
  intro z v
  refine (decodeLegacy0_run_of_opcodeFF _ _ _ _ op.legacy.1.1.2.1 (op.read z v)
    (d.mode.after v j)).trans (congrArg some ?_)
  unfold Decode_Legacy_0_Opcode_FF
  refine (specM_bind_run (liftM (Std.Bits.Add_int (n := 64) ip 1)) _
    (s := afterFetches z j) rfl).trans ?_
  exact specM_bind_run_error _ _ (fetch z v)

end Kernel.Proofs.Direct.UserInstr.Branch
