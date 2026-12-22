import Kernel.Proofs.PrepNmiUserInstrAdjustRM
import Kernel.Proofs.PrepNmiUserInstrFFDecode
import X86Proofs.Step.Decode.Legacy0OpcodeFE
import X86Proofs.Instructions.Inc.Generated.R8.Form
import X86Proofs.Instructions.Dec.Generated.R8.Form

namespace Kernel.Proofs.Direct.UserInstr.GroupFive
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware X86.Runtime.Syntax
open Branch
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {i : Fin 16} {s z : BusCpu} {c : Instruction_Context} {ip : Addr}
  {n j k : Nat} {keep : Bool} {mr : BitVec 8}

def adjustByte (dec : Bool) (ip : Addr) (c : Instruction_Context) (rm : BitVec 3) :
    Prefix.SM Unit :=
  if dec then X86.Instructions.DEC_GPR8 ip c rm else X86.Instructions.INC_GPR8 ip c rm

def byteOutputs (s : BusCpu) (dst : Operand 8) (out : BitVec 8 × StatusFlags) (ip : Addr) : Regs :=
  ⟨out.2.store s.RFLAGS,ip,s.RIP,s.Branch_Taken,(dst.write s out.1).GPR⟩

theorem adjustByte_locked (dec : Bool) (ip : Addr) (rm : BitVec 3)
    (lock : c.lock_prefix_present = true) (md : In64BitMode z) :
    (adjustByte dec ip c rm).run z = (.error Prefix.ud,z) := by
  have rd := readGPR8_run_gpr8 z (gprNumber c.rex_b4 c.rex_b3 rm) (byteRex c) md
  cases dec
  · change (X86.Instructions.INC_GPR8 ip c rm).run z = _
    unfold X86.Instructions.INC_GPR8
    simp only [concatBits_gprNumber,lock,↓reduceIte]
    spec_bind_with rd
    rfl
  · change (X86.Instructions.DEC_GPR8 ip c rm).run z = _
    unfold X86.Instructions.DEC_GPR8
    simp only [concatBits_gprNumber,lock,↓reduceIte]
    spec_bind_with rd
    rfl

theorem adjustByte_run (dec : Bool) (ip : Addr) (rm : BitVec 3)
    (lock : c.lock_prefix_present = false) (md : In64BitMode z) :
    (adjustByte dec ip c rm).run z =
      let dst : Operand 8 := .gpr8 (gprNumber c.rex_b4 c.rex_b3 rm) (byteRex c)
      (.ok (),writeOutputs z dst (adjust dec z.RFLAGS (dst.read z)) 0 ip) := by
  cases dec
  · exact inc_r8_gpr8_form z ip c rm md lock
  · exact dec_r8_gpr8_form z ip c rm md lock

theorem byteOutputs_apply (v : Prefix.Variant i s z) (dec : Bool) (k : Nat)
    (ip : Addr) (r : BitVec 5) (rex : Bool) :
    writeOutputs (afterFetches z k) (Operand.gpr8 r rex : Operand 8)
      (adjust dec (afterFetches z k).RFLAGS ((Operand.gpr8 r rex : Operand 8).read (afterFetches z k)))
      0 ip =
    (byteOutputs s (Operand.gpr8 r rex) (adjust dec s.RFLAGS ((Operand.gpr8 r rex : Operand 8).read s))
      ip).apply (afterFetches z k) := by
  have reg : ∃ idx, (Operand.gpr8 r rex : Operand 8) = .reg idx ∨
      (Operand.gpr8 r rex : Operand 8) = .regHigh idx := by
    unfold Operand.gpr8
    split
    · exact ⟨_,.inr rfl⟩
    · exact ⟨_,.inl rfl⟩
  have flags : (afterFetches z k).RFLAGS = s.RFLAGS := by obtain ⟨_,_,_,_,rfl⟩ := v; rfl
  obtain ⟨idx,hr | hr⟩ := reg <;>
    simp only [hr,writeOutputs,Operand.write,Operand.read,setFlags,byteOutputs,Regs.apply,
      oracleSkip_zero,v.gpr,flags] <;>
    obtain ⟨_,_,_,_,rfl⟩ := v <;> rfl

variable [inst : Bindings]

theorem decodeFE (op : Opcode i s false c ip 0xfe n j keep) (d : DecoderState inst i s)
    (v : Prefix.Variant i s z) :
    (decoder false ip c).run (afterFetches z n) =
      some ((Decode_Legacy_0_Opcode_FE ip c).run (afterFetches z j)) :=
  decodeLegacy0_run_of_opcodeFE _ _ _ _ op.legacy.1.1.2.1 (op.read z v) (d.mode.after v j)

theorem byteFetchFault (op : Opcode i s false c ip 0xfe n j keep) (d : DecoderState inst i s)
    {e : Prefix.Error} (fault : Prefix.Fault e)
    (fetch : ∀ z, Prefix.Variant i s z → (Mem_Fetch (BitVec.add ip 1#64) 8).run
      (afterFetches z j) = (.error e,afterFetches z k)) : PathReplay i s := by
  refine fetchFault (k := k) op d fault ?_
  intro z v
  refine (decodeFE op d v).trans (congrArg some ?_)
  unfold Decode_Legacy_0_Opcode_FE
  refine (specM_bind_run (liftM (Std.Bits.Add_int (n := 64) ip 1)) _
    (s := afterFetches z j) rfl).trans ?_
  exact specM_bind_run_error _ _ (fetch z v)

theorem byteRegister (op : Opcode i s false c ip 0xfe n j keep)
    (d : DecoderState inst i s) (byte : ModRM i s ip j k mr) (md : mr.extractLsb' 6 2 = 3)
    (dec : Bool) (sel : mr.extractLsb' 3 3 = if dec then 1 else 0) : PathReplay i s := by
  have run (z) (v : Prefix.Variant i s z) :
      (decoder false ip c).run (afterFetches z n) =
        some ((adjustByte dec (BitVec.add ip 2#64) c (mr.extractLsb' 0 3)).run
          (afterFetches z k)) := by
    have mode := d.mode.after v k
    have feat := features d.hardware.machine.env (afterFetches z k)
    refine (decodeFE op d v).trans (congrArg some ?_)
    cases dec
    · exact decodeLegacy0OpcodeFE_run_of_inc_register _ _ _ _ _ md sel mode feat (byte z v)
    · exact decodeLegacy0OpcodeFE_run_of_dec_register _ _ _ _ _ md sel mode feat (byte z v)
  cases lock : c.lock_prefix_present with
  | true =>
    exact locked (k := k) op d fun z v => (run z v).trans
      (congrArg some (adjustByte_locked dec _ _ lock (d.mode.after v k)))
  | false =>
    let dst : Operand 8 := .gpr8 (gprNumber c.rex_b4 c.rex_b3 (mr.extractLsb' 0 3)) (byteRex c)
    let out := adjust dec s.RFLAGS (dst.read s)
    let endIP := BitVec.add ip 2#64
    apply FullReplay.path
    refine op.registers d.ready d.mode.lma (byteOutputs s dst out endIP)
      (SafeFlags.status _ out.2) k
      (.straight rfl (Canonical.next (op.low d) (k := 2) (by decide))) ?_
    intro z v
    refine (run z v).trans (congrArg some ?_)
    refine (adjustByte_run dec endIP _ lock (d.mode.after v k)).trans ?_
    exact congrArg (Prod.mk _) (byteOutputs_apply v dec k endIP _ _)

theorem byteMemory (op : Opcode i s false c ip 0xfe n j keep)
    (d : DecoderState inst i s) (extra : OperandState s) (byte : ModRM i s ip j k mr)
    (md : mr.extractLsb' 6 2 ≠ 3) (dec : Bool)
    (sel : mr.extractLsb' 3 3 = if dec then 1 else 0) : PathReplay i s := by
  refine adjustMemory (k := k) (w := 8) op d extra md dec (.inl rfl) ?_
  intro z v
  have mode := d.mode.after v k
  have feat := features d.hardware.machine.env (afterFetches z k)
  refine (decodeFE op d v).trans (congrArg some ?_)
  cases dec <;> cases lock : c.lock_prefix_present
  · exact decodeLegacy0OpcodeFE_run_of_inc_memory _ _ _ _ _ md sel lock mode feat (byte z v)
  · exact decodeLegacy0OpcodeFE_run_of_inc_memory_lock _ _ _ _ _ md sel lock mode feat (byte z v)
  · exact decodeLegacy0OpcodeFE_run_of_dec_memory _ _ _ _ _ md sel lock mode feat (byte z v)
  · exact decodeLegacy0OpcodeFE_run_of_dec_memory_lock _ _ _ _ _ md sel lock mode feat (byte z v)

omit inst in
theorem byteSelect_reserved (c : Instruction_Context)
    (bad : mr.extractLsb' 3 3 ≠ 0 ∧ mr.extractLsb' 3 3 ≠ 1) :
    Select_Legacy_0_Opcode_FE c true mr = .ok 0 := by
  have h0 : (mr.extractLsb' 3 3 == 0#3) = false := beq_eq_false_iff_ne.mpr bad.1
  have h1 : (mr.extractLsb' 3 3 == 1#3) = false := beq_eq_false_iff_ne.mpr bad.2
  simp [Select_Legacy_0_Opcode_FE,x86_runtime,pure,Except.pure,h0,h1,HAnd.hAnd,AndOp.and,
    strictAnd]

theorem byteReservedRun (c : Instruction_Context)
    (bad : mr.extractLsb' 3 3 ≠ 0 ∧ mr.extractLsb' 3 3 ≠ 1) {t u : BusCpu}
    (byte : (Mem_Fetch (BitVec.add ip 1#64) 8).run t = (.ok mr,u))
    (mode : In64BitMode u) (feat : DecoderFeatures u) :
    (Decode_Legacy_0_Opcode_FE ip c).run t = (.error Prefix.ud,u) := by
  have reg : ∀ r : BitVec 3, r ≠ 0 → r ≠ 1 →
      r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by decide
  unfold Decode_Legacy_0_Opcode_FE
  refine (specM_bind_run (liftM (Std.Bits.Add_int (n := 64) ip 1)) _ (s := t) rfl).trans ?_
  refine (specM_bind_run _ _ byte).trans ?_
  decoder_select u mode feat [] (byteSelect_reserved c bad)
  simp only [Int.reduceBEq,Bool.false_eq_true,↓reduceIte]
  rcases reg _ bad.1 bad.2 with r | r | r | r | r | r <;>
  · repeat (first
      | spec_bind_with mode
      | simp [x86_runtime,r,HAnd.hAnd,AndOp.and,strictAnd]
      | rfl)

theorem byteReserved (op : Opcode i s false c ip 0xfe n j keep) (d : DecoderState inst i s)
    (byte : ModRM i s ip j k mr)
    (bad : mr.extractLsb' 3 3 ≠ 0 ∧ mr.extractLsb' 3 3 ≠ 1) : PathReplay i s := by
  refine locked (k := k) op d ?_
  intro z v
  refine (decodeFE op d v).trans (congrArg some ?_)
  exact byteReservedRun c bad (byte z v) (d.mode.after v k)
    (features d.hardware.machine.env _)

theorem groupFour (op : Opcode i s false c ip 0xfe n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) : PathReplay i s := by
  obtain ⟨r,k,f,read⟩ := d.bytes.fetch (n := j) (BitVec.add ip 1#64)
  cases r with
  | error e => exact byteFetchFault (k := k) op d (f e rfl) read
  | ok mr =>
    have byte : ModRM i s ip j k mr := read
    by_cases zero : mr.extractLsb' 3 3 = 0
    · by_cases md : mr.extractLsb' 6 2 = 3
      · exact byteRegister op d byte md false zero
      · exact byteMemory op d extra byte md false zero
    by_cases one : mr.extractLsb' 3 3 = 1
    · by_cases md : mr.extractLsb' 6 2 = 3
      · exact byteRegister op d byte md true one
      · exact byteMemory op d extra byte md true one
    exact byteReserved op d byte ⟨zero,one⟩

end Kernel.Proofs.Direct.UserInstr.GroupFive
