import Kernel.Proofs.PrepNmiUserInstrTarget
import Kernel.Proofs.UserAccessByte
import Kernel.Proofs.UserInstrOpcode

namespace Kernel.Proofs.Direct.UserInstr.Branch
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.maxSteps 500

def outcome {size : Nat} (reject : Bool) (ip : Addr)
    (take : Bool) (regs : Runtime.Array 32 Addr) (v : BusCpu) :
    Result (BitVec size) → Result Unit × BusCpu
  | .error e => (.error e,v)
  | .ok disp =>
    if reject then (.error Prefix.ud,v)
    else (.ok (),branchState {v with GPR := regs} take (next ip size) (target ip disp))

def test (x : BitVec 8) (s : BusCpu) : Bool :=
  condHolds (x.extractLsb' 0 4) (StatusFlags.ofRFLAGS s.RFLAGS)

variable [inst : Bindings] {i : Fin 16} {s z : BusCpu} {c : Instruction_Context}
  {ip : Addr} {x : BitVec 8} {n j k : Nat} {keep : Bool}

omit inst in
theorem variantRegisters (v : Prefix.Variant i s z) (k : Nat) :
    (afterFetches z k).GPR = s.GPR ∧ (afterFetches z k).RFLAGS = s.RFLAGS := by
  change z.GPR = s.GPR ∧ z.RFLAGS = s.RFLAGS
  obtain ⟨_,_,_,_,rfl⟩ := v
  exact ⟨rfl,rfl⟩

theorem variantFields (hw : UserState.Hardware inst i s) (v : Prefix.Variant i s z) (k : Nat) :
    FlatCode64 (afterFetches z k).CS ∧ (afterFetches z k).CPL = 3 ∧
    (afterFetches z k).GPR = s.GPR ∧ (∀ x, test x (afterFetches z k) = test x s) := by
  obtain ⟨g,f⟩ := variantRegisters v k
  have cs : z.CS = s.CS := by obtain ⟨_,_,_,_,rfl⟩ := v; rfl
  have cpl : z.CPL = s.CPL := by obtain ⟨_,_,_,_,rfl⟩ := v; rfl
  refine ⟨show FlatCode64 z.CS from cs.symm ▸ hw.flat,cpl.trans hw.cpl,g,?_⟩
  intro byte
  unfold test
  rw [f]

set_option hygiene false in
local macro "displacement " form:ident len:num : tactic => `(tactic| (
  unfold $form
  cases r
  case error => exact specM_bind_run_error _ _ fetch
  rename_i disp
  refine (specM_bind_run _ _ fetch).trans ?_
  spec_bind_rfl
  simp only [outcome, rex, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
  cases lock : c.lock_prefix_present
  case true => rfl
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine (specM_bind_run (liftM (Std.Bits.Add_int (n := 64) (BitVec.add ip 1#64) $len))
    _ (value := BitVec.add (BitVec.add ip 1#64) (BitVec.ofNat 64 $len)) rfl).trans ?_))

private theorem jcc8Form {u t : BusCpu} (m : Walk.Machine inst t) (flat : FlatCode64 t.CS)
    (x : BitVec 8) (rex : c.rex2_prefix_present = false) (low : ip.toNat < 2^46)
    {r : Result (BitVec 8)}
    (fetch : (Mem_Fetch (BitVec.add ip 1#64) 8).run u = (r,t)) :
    (X86.Instructions.JO_RELBRb_0 (BitVec.add ip 1#64) c x).run u =
      outcome c.lock_prefix_present ip (test x t) t.GPR t r := by
  displacement X86.Instructions.JO_RELBRb_0 1
  exact conditional m flat c (x.extractLsb' 0 4) (next ip 8) (disp.signExtend 64)
    (relative ip low disp (.inl rfl))

theorem jcc8 (op : Opcode i s false c ip x n j keep) (member : x ∈ jccOpcodes8)
    (hw : UserState.Hardware inst i s) (mode : Prefix.Mode s) (low : ip.toNat < 2^46)
    (v : Prefix.Variant i s z) {r : Result (BitVec 8)}
    (fetch : (Mem_Fetch (BitVec.add ip 1#64) 8).run (afterFetches z j) = (r,afterFetches z k)) :
    (decoder false ip c).run (afterFetches z n) =
      some (outcome c.lock_prefix_present ip (test x s) s.GPR (afterFetches z k) r) := by
  have md := mode.after v j
  have m := (UserAccess.variantAttempt hw v k).machine
  obtain ⟨flat,usr,gpr,flags⟩ := variantFields hw v k
  have form := jcc8Form m flat x op.legacy.1.1.2.1 low fetch
  rw [gpr,flags x] at form
  exact (decodeLegacy0_run_of_jccOpcode8 _ _ _ _ op.legacy.1.1.2.1 x member (op.read z v) md).trans
    (congrArg some ((decodeLegacy0Opcode70_run_of_jcc _ ip c x md (features hw.machine.env _)).trans form))

private theorem jcc32Form {u t : BusCpu} (m : Walk.Machine inst t) (flat : FlatCode64 t.CS)
    (x : BitVec 8) (rex : c.rex2_prefix_present = false) (low : ip.toNat < 2^46)
    {r : Result (BitVec 32)}
    (fetch : (Mem_Fetch (BitVec.add ip 1#64) 32).run u = (r,t)) :
    (X86.Instructions.JO_RELBRd_0 (BitVec.add ip 1#64) c x).run u =
      outcome c.lock_prefix_present ip (test x t) t.GPR t r := by
  displacement X86.Instructions.JO_RELBRd_0 4
  exact conditional m flat c (x.extractLsb' 0 4) (next ip 32) (disp.signExtend 64)
    (relative ip low disp (.inr rfl))

theorem jcc32 (op : Opcode i s true c ip x n j keep) (member : x ∈ jccOpcodes32)
    (hw : UserState.Hardware inst i s) (mode : Prefix.Mode s) (low : ip.toNat < 2^46)
    (v : Prefix.Variant i s z) {r : Result (BitVec 32)}
    (fetch : (Mem_Fetch (BitVec.add ip 1#64) 32).run (afterFetches z j) = (r,afterFetches z k)) :
    (decoder true ip c).run (afterFetches z n) =
      some (outcome c.lock_prefix_present ip (test x s) s.GPR (afterFetches z k) r) := by
  have md := mode.after v j
  have m := (UserAccess.variantAttempt hw v k).machine
  obtain ⟨flat,usr,gpr,flags⟩ := variantFields hw v k
  have form := jcc32Form m flat x op.legacy.1.1.2.1 low fetch
  rw [gpr,flags x] at form
  exact (decodeLegacy1_run_of_jccOpcode32 _ _ _ _ op.legacy.1.1.2.1 md x member (op.read z v)).trans
    (congrArg some ((decodeLegacy1Opcode80_run_of_jcc _ ip c x md (features hw.machine.env _)).trans form))

private theorem jmp8Form {u t : BusCpu} (m : Walk.Machine inst t) (flat : FlatCode64 t.CS)
    (user : t.CPL = 3) (rex : c.rex2_prefix_present = false) (low : ip.toNat < 2^46)
    {r : Result (BitVec 8)}
    (fetch : (Mem_Fetch (BitVec.add ip 1#64) 8).run u = (r,t)) :
    (X86.Instructions.JMP_RELBRb_1 (BitVec.add ip 1#64) c).run u =
      outcome c.lock_prefix_present ip true t.GPR t r := by
  displacement X86.Instructions.JMP_RELBRb_1 1
  exact unconditional m flat user c (next ip 8) (disp.signExtend 64)
    (relative ip low disp (.inl rfl))

theorem jmp8 (op : Opcode i s false c ip 0xeb n j keep)
    (hw : UserState.Hardware inst i s) (mode : Prefix.Mode s) (low : ip.toNat < 2^46)
    (v : Prefix.Variant i s z) {r : Result (BitVec 8)}
    (fetch : (Mem_Fetch (BitVec.add ip 1#64) 8).run (afterFetches z j) = (r,afterFetches z k)) :
    (decoder false ip c).run (afterFetches z n) =
      some (outcome c.lock_prefix_present ip true s.GPR (afterFetches z k) r) := by
  have md := mode.after v j
  have m := (UserAccess.variantAttempt hw v k).machine
  obtain ⟨flat,usr,gpr,flags⟩ := variantFields hw v k
  have form := jmp8Form m flat usr op.legacy.1.1.2.1 low fetch
  rw [gpr] at form
  exact (decodeLegacy0_run_of_opcodeEB _ _ _ _ op.legacy.1.1.2.1 (op.read z v) md).trans
    (congrArg some ((decodeLegacy0OpcodeEB_run_of_jmp _ ip c md (features hw.machine.env _)).trans form))

private theorem jmp32Form {u t : BusCpu} (m : Walk.Machine inst t) (flat : FlatCode64 t.CS)
    (user : t.CPL = 3) (rex : c.rex2_prefix_present = false) (low : ip.toNat < 2^46)
    {r : Result (BitVec 32)}
    (fetch : (Mem_Fetch (BitVec.add ip 1#64) 32).run u = (r,t)) :
    (X86.Instructions.JMP_RELBRd (BitVec.add ip 1#64) c).run u =
      outcome c.lock_prefix_present ip true t.GPR t r := by
  displacement X86.Instructions.JMP_RELBRd 4
  exact unconditional m flat user c (next ip 32) (disp.signExtend 64)
    (relative ip low disp (.inr rfl))

theorem jmp32 (op : Opcode i s false c ip 0xe9 n j keep)
    (hw : UserState.Hardware inst i s) (mode : Prefix.Mode s) (low : ip.toNat < 2^46)
    (v : Prefix.Variant i s z) {r : Result (BitVec 32)}
    (fetch : (Mem_Fetch (BitVec.add ip 1#64) 32).run (afterFetches z j) = (r,afterFetches z k)) :
    (decoder false ip c).run (afterFetches z n) =
      some (outcome c.lock_prefix_present ip true s.GPR (afterFetches z k) r) := by
  have md := mode.after v j
  have m := (UserAccess.variantAttempt hw v k).machine
  obtain ⟨flat,usr,gpr,flags⟩ := variantFields hw v k
  have form := jmp32Form m flat usr op.legacy.1.1.2.1 low fetch
  rw [gpr] at form
  exact (decodeLegacy0_run_of_opcodeE9 _ _ _ _ op.legacy.1.1.2.1 (op.read z v) md).trans
    (congrArg some ((decodeLegacy0OpcodeE9_run_of_jmp _ ip c md (features hw.machine.env _)).trans form))

end Kernel.Proofs.Direct.UserInstr.Branch
