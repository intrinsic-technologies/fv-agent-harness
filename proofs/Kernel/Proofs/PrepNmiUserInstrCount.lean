import Kernel.Proofs.PrepNmiUserInstrDecode
import Kernel.Proofs.PrepNmiUserInstrLoop
import X86Proofs.Instructions.Loop.Generated.Rel8.Decode
import X86Proofs.Instructions.Loope.Generated.Rel8.Decode
import X86Proofs.Instructions.Loopne.Generated.Rel8.Decode
import X86Proofs.Instructions.Jrcxz.Generated.Rel8.Decode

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
theorem addressSizes (legacy : Prefix.Legacy s c) : c.address_size = 32 ∨ c.address_size = 64 := by
  rw [legacy.2.2,scanAddressSize]
  split <;> simp

theorem countTail (m : Walk.Machine inst z) (flat : FlatCode64 z.CS)
    (kind : Instruction_Loop_Type) (ctx : Instruction_Context) (disp : BitVec 8)
    (sz : ctx.address_size = 32 ∨ ctx.address_size = 64) (low : ip.toNat < 2^46) :
    (X86.Instructions.Operations.LOOP kind ctx.address_size 8 ctx disp).run
      (withNextIP z (next ip 8)) =
      (.ok (),branchState {z with GPR := countRegs ctx.address_size z}
        (countTake ctx.address_size kind z) (next ip 8) (target ip disp)) := by
  have mw : Walk.Machine inst (withNextIP z (next ip 8)) := m.transfer rfl
  rcases sz with eq | eq <;> rw [eq]
  · exact count32 (disp := disp) mw flat kind ctx (relative ip low disp (.inl rfl))
  · exact count64 (disp := disp) mw flat kind ctx (relative ip low disp (.inl rfl))

theorem modeP5 (t : BusCpu) :
    (liftM (Config.Read.MODEP5 (exception := X86.Exception)) :
      Runtime.SpecM X86.Exception BusCpu Bool).run t = (.ok inst.processor.config.MODEP5,t) := rfl

omit inst in
theorem variantCount (v : Prefix.Variant i s z) (k : Nat) (w : Int) :
    (∀ kind, countTake w kind (afterFetches z k) = countTake w kind s) ∧
    countRegs w (afterFetches z k) = countRegs w s ∧
    zeroTake w (afterFetches z k) = zeroTake w s := by
  obtain ⟨g,f⟩ := variantRegisters v k
  simp only [countTake,countRegs,zeroTake,counter,rcx,Operand.read_reg64,
    Operand.write_reg64,g,f,implies_true,and_self]

set_option hygiene false in
local macro "count_begin " step:ident decode:ident action:ident : tactic => `(tactic| (
  have md := mode.after v j
  refine ($step _ _ _ _ op.legacy.1.1.2.1 (op.read z v) md).trans
    (congrArg some (($decode _ ip c md (features hw.machine.env _)).trans ?_))
  have m := (UserAccess.variantAttempt hw v k).machine
  have flat := (variantFields hw v k).1
  have same := variantCount v k c.address_size
  rw [← same.1,← same.2.1]
  unfold $action
  cases r
  case error => exact specM_bind_run_error _ _ fetch
  rename_i disp
  refine (specM_bind_run _ _ fetch).trans ?_
  spec_bind_rfl))

set_option hygiene false in
local macro "count_end " kind:term : tactic => `(tactic| (
  cases lock : c.lock_prefix_present
  case true => rfl
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine (specM_bind_run (liftM (Std.Bits.Add_int (n := 64) (BitVec.add ip 1#64) 1))
    _ (value := next ip 8) rfl).trans ?_
  refine (specM_bind_run _ _ (s := afterFetches z k) (t := withNextIP (afterFetches z k) (next ip 8)) (value := ()) rfl).trans ?_
  have hd : BitVec.ofInt (Int.toNat 8) disp.toInt = disp := by simp
  rw [hd]
  exact countTail m flat $kind c disp (addressSizes op.legacy) low))

set_option hygiene false in
local macro "count_p5 " kind:term : tactic => `(tactic| (
  refine (specM_bind_run _ _ (modeP5 _)).trans ?_
  simp only [outcome,op.legacy.1.1.2.1,Bool.not_false,HAnd.hAnd,AndOp.and,strictAnd]
  cases inst.processor.config.MODEP5
  case true => rfl
  simp only [Bool.not_false,Bool.and_self,Bool.false_or,Bool.false_eq_true,↓reduceIte]
  count_end $kind))

theorem loopNE (op : Opcode i s false c ip 0xe0 n j keep)
    (hw : UserState.Hardware inst i s) (mode : Prefix.Mode s) (low : ip.toNat < 2^46)
    (v : Prefix.Variant i s z) {r : Result (BitVec 8)}
    (fetch : (Mem_Fetch (BitVec.add ip 1#64) 8).run (afterFetches z j) = (r,afterFetches z k)) :
    (decoder false ip c).run (afterFetches z n) =
      some (outcome (inst.processor.config.MODEP5 || c.lock_prefix_present) ip
        (countTake c.address_size .LOOPNE s) (countRegs c.address_size s) (afterFetches z k) r) := by
  count_begin decodeLegacy0_run_of_opcodeE0 decodeLegacy0OpcodeE0_run_of_loopne
    X86.Instructions.LOOPNE_RELBRb_2
  count_p5 .LOOPNE

theorem loopE (op : Opcode i s false c ip 0xe1 n j keep)
    (hw : UserState.Hardware inst i s) (mode : Prefix.Mode s) (low : ip.toNat < 2^46)
    (v : Prefix.Variant i s z) {r : Result (BitVec 8)}
    (fetch : (Mem_Fetch (BitVec.add ip 1#64) 8).run (afterFetches z j) = (r,afterFetches z k)) :
    (decoder false ip c).run (afterFetches z n) =
      some (outcome (inst.processor.config.MODEP5 || c.lock_prefix_present) ip
        (countTake c.address_size .LOOPE s) (countRegs c.address_size s) (afterFetches z k) r) := by
  count_begin decodeLegacy0_run_of_opcodeE1 decodeLegacy0OpcodeE1_run_of_loope
    X86.Instructions.LOOPE_RELBRb_2
  count_p5 .LOOPE

theorem loopAlways (op : Opcode i s false c ip 0xe2 n j keep)
    (hw : UserState.Hardware inst i s) (mode : Prefix.Mode s) (low : ip.toNat < 2^46)
    (v : Prefix.Variant i s z) {r : Result (BitVec 8)}
    (fetch : (Mem_Fetch (BitVec.add ip 1#64) 8).run (afterFetches z j) = (r,afterFetches z k)) :
    (decoder false ip c).run (afterFetches z n) =
      some (outcome c.lock_prefix_present ip (countTake c.address_size .LOOP s)
        (countRegs c.address_size s) (afterFetches z k) r) := by
  count_begin decodeLegacy0_run_of_opcodeE2 decodeLegacy0OpcodeE2_run_of_loop
    X86.Instructions.LOOP_RELBRb
  simp only [outcome,op.legacy.1.1.2.1,Bool.not_false]
  count_end .LOOP

theorem jcxz (op : Opcode i s false c ip 0xe3 n j keep)
    (hw : UserState.Hardware inst i s) (mode : Prefix.Mode s) (low : ip.toNat < 2^46)
    (v : Prefix.Variant i s z) {r : Result (BitVec 8)}
    (fetch : (Mem_Fetch (BitVec.add ip 1#64) 8).run (afterFetches z j) = (r,afterFetches z k)) :
    (decoder false ip c).run (afterFetches z n) =
      some (outcome c.lock_prefix_present ip (zeroTake c.address_size s)
        s.GPR (afterFetches z k) r) := by
  have md := mode.after v j
  have sizes := addressSizes op.legacy
  have sel : (Decode_Legacy_0_Opcode_E3 ip c).run (afterFetches z j) =
      (X86.Instructions.JRCXZ_RELBRb (BitVec.add ip 1#64) c).run (afterFetches z j) := by
    rcases sizes with eq | eq
    · exact decodeLegacy0OpcodeE3_run_of_jecxz _ _ _ eq md (features hw.machine.env _)
    · exact decodeLegacy0OpcodeE3_run_of_jrcxz _ _ _ eq md (features hw.machine.env _)
  refine (decodeLegacy0_run_of_opcodeE3 _ _ _ _ op.legacy.1.1.2.1 (op.read z v) md).trans
    (congrArg some (sel.trans ?_))
  have m : Walk.Machine inst (withNextIP (afterFetches z k) (next ip 8)) :=
    (UserAccess.variantAttempt hw v k).machine.transfer rfl
  have hf := variantFields hw v k
  rw [← (variantCount v k c.address_size).2.2,← hf.2.2.1]
  unfold X86.Instructions.JRCXZ_RELBRb
  cases r
  case error => exact specM_bind_run_error _ _ fetch
  rename_i disp
  refine (specM_bind_run _ _ fetch).trans ?_
  spec_bind_rfl
  simp only [outcome,op.legacy.1.1.2.1,Bool.not_false]
  cases lock : c.lock_prefix_present
  case true => rfl
  simp only [Bool.false_eq_true,↓reduceIte]
  refine (specM_bind_run (liftM (Std.Bits.Add_int (n := 64) (BitVec.add ip 1#64) 1))
    _ (value := next ip 8) rfl).trans ?_
  refine (specM_bind_run _ _ (s := afterFetches z k) (t := withNextIP (afterFetches z k) (next ip 8)) (value := ()) rfl).trans ?_
  exact zeroCount (disp := disp) m hf.1 c sizes (relative ip low disp (.inl rfl))

end Kernel.Proofs.Direct.UserInstr.Branch
