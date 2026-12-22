import Kernel.Proofs.PrepNmiUserInstrNear
import Kernel.Proofs.PrepNmiUserInstrTarget
import X86Proofs.Instructions.Call.Decode
import X86Proofs.Instructions.Ret.Generated.Imm16.Decode

namespace Kernel.Proofs.Direct.UserInstr.Branch
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.maxSteps 500

variable [inst : Bindings] {i : Fin 16} {s z : BusCpu} {c : Instruction_Context}
  {ip : Addr} {n j k : Nat} {keep : Bool}

omit inst in
theorem nextStep (t : BusCpu) (endIP : Addr) (op : Prefix.SM Unit) :
    (do Next_IP.assign endIP; op : Prefix.SM Unit).run t = op.run (withNextIP t endIP) := rfl

def runRet (c : Instruction_Context) (endIP : Addr) (v : BusCpu) (imm : BitVec 16) :
    Result Unit × BusCpu :=
  if c.lock_prefix_present then (.error Prefix.ud,v)
  else (X86.Instructions.Operations.RET_NEAR 64 64 imm).run (withNextIP v endIP)

theorem ret (op : Opcode i s false c ip 0xc3 n j keep)
    (mode : Prefix.Mode s) (env : Walk.PlatformControls inst) (stack : s.SS.is_stack = some true)
    (v : Prefix.Variant i s z) :
    (decoder false ip c).run (afterFetches z n) =
      some (runRet c (BitVec.add ip 1#64) (afterFetches z j) 0) := by
  have md := mode.after v j
  have ss : (afterFetches z j).SS.is_stack = some true := by obtain ⟨_,_,_,_,rfl⟩ := v; exact stack
  refine (decodeLegacy0_run_of_opcodeC3 _ _ _ _ op.legacy.1.1.2.1 (op.read z v) md).trans
    (congrArg some ((decodeLegacy0OpcodeC3_run_of_ret _ ip c md (features env _)).trans ?_))
  unfold X86.Instructions.RET_NEAR runRet
  spec_bind_with (get_run _)
  spec_bind_with (stackAddressSize_run_of_stack _ _ ss md)
  spec_bind_rfl
  simp only [op.legacy.1.1.1,Bool.not_true,Bool.false_eq_true,↓reduceIte]
  cases c.lock_prefix_present
  · simp only [Bool.false_eq_true,↓reduceIte]
    exact nextStep (afterFetches z j) (BitVec.add ip 1#64)
      (X86.Instructions.Operations.RET_NEAR 64 64 0)
  · rfl

theorem retImm (op : Opcode i s false c ip 0xc2 n j keep)
    (mode : Prefix.Mode s) (env : Walk.PlatformControls inst) (stack : s.SS.is_stack = some true)
    (v : Prefix.Variant i s z) {r : Result (BitVec 16)}
    (fetch : (Mem_Fetch (BitVec.add ip 1#64) 16).run (afterFetches z j) = (r,afterFetches z k)) :
    (decoder false ip c).run (afterFetches z n) =
      some (match r with
        | .error e => (.error e,afterFetches z k)
        | .ok imm => runRet c (next ip 16) (afterFetches z k) imm) := by
  have md := mode.after v j
  have ss : (afterFetches z j).SS.is_stack = some true := by obtain ⟨_,_,_,_,rfl⟩ := v; exact stack
  refine (decodeLegacy0_run_of_opcodeC2 _ _ _ _ op.legacy.1.1.2.1 (op.read z v) md).trans
    (congrArg some ((decodeLegacy0OpcodeC2_run_of_ret _ ip c md (features env _)).trans ?_))
  unfold X86.Instructions.RET_NEAR_IMMw
  spec_bind_with (get_run _)
  spec_bind_with (stackAddressSize_run_of_stack _ _ ss md)
  cases r with
  | error e => exact specM_bind_run_error _ _ fetch
  | ok imm =>
    refine (specM_bind_run _ _ fetch).trans ?_
    simp only [runRet,op.legacy.1.1.1,Bool.not_true,Bool.false_eq_true,↓reduceIte]
    cases c.lock_prefix_present
    · simp only [Bool.false_eq_true,↓reduceIte]
      refine (specM_bind_run (liftM (Std.Bits.Add_int (n := 64) (BitVec.add ip 1#64) 2))
        _ (s := afterFetches z k) (value := next ip 16) rfl).trans ?_
      exact nextStep (afterFetches z k) (next ip 16)
        (X86.Instructions.Operations.RET_NEAR 64 64 imm)
    · rfl

theorem callRel (op : Opcode i s false c ip 0xe8 n j keep)
    (mode : Prefix.Mode s) (env : Walk.PlatformControls inst)
    (v : Prefix.Variant i s z) {r : Result (BitVec 32)}
    (fetch : (Mem_Fetch (BitVec.add ip 1#64) 32).run (afterFetches z j) = (r,afterFetches z k)) :
    (decoder false ip c).run (afterFetches z n) =
      some (match r with
        | .error e => (.error e,afterFetches z k)
        | .ok disp =>
          if c.lock_prefix_present then (.error Prefix.ud,afterFetches z k)
          else (X86.Instructions.Operations.CALL_NEAR 64 c (disp.signExtend 64) true false false).run
            (withNextIP (afterFetches z k) (next ip 32))) := by
  have md := mode.after v j
  refine (decodeLegacy0_run_of_opcodeE8 _ _ _ _ op.legacy.1.1.2.1 (op.read z v) md).trans
    (congrArg some ((decodeLegacy0OpcodeE8_run_of_call _ ip c md (features env _)).trans ?_))
  unfold X86.Instructions.CALL_NEAR_RELBRd
  cases r with
  | error e => exact specM_bind_run_error _ _ fetch
  | ok disp =>
    refine (specM_bind_run _ _ fetch).trans ?_
    spec_bind_rfl
    simp only [op.legacy.1.1.2.1,Bool.not_false]
    cases c.lock_prefix_present
    · simp only [Bool.false_eq_true,↓reduceIte]
      refine (specM_bind_run (liftM (Std.Bits.Add_int (n := 64) (BitVec.add ip 1#64) 4))
        _ (s := afterFetches z k) (value := next ip 32) rfl).trans ?_
      exact nextStep (afterFetches z k) (next ip 32)
        (X86.Instructions.Operations.CALL_NEAR 64 c (disp.signExtend 64) true false false)
    · rfl

end Kernel.Proofs.Direct.UserInstr.Branch
