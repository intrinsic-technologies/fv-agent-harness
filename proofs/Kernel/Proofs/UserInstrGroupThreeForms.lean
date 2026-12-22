import Kernel.Proofs.UserInstrGroupThreeCore

namespace Kernel.Proofs.Direct.UserInstr.GroupThree
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec UserAccess BitForm AluDest
open GroupTwo (regCases immRegCanonical immMemCanonical)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option backward.isDefEq.lazyWhnfCore false
set_option pp.structureInstances false

variable [inst : Bindings] {i : Fin 16} {s : BusCpu} {n j k : Nat} {ip : Addr}
  {c : Instruction_Context} {keep esc : Bool} {opc : BitVec 8}
  {op : Opcode i s esc c ip opc n j keep}

theorem Acc.mulReg8 (d : DecoderState inst i s) (rm : BitVec 3) :
    Acc op k (Instructions.MUL_GPR8 (BitVec.add ip 2#64) c rm) := by
  unfold Instructions.MUL_GPR8
  refine Acc.reg8 d _ _ _ ?_
  intro x l
  refine Acc.guard d _ _ ?_
  exact effFinish d l _ (regCanonical (op.low d)) (mulEffect (.inl rfl) x) _
    (fun t => finishNext _ _ t)

theorem Acc.mulRegV (d : DecoderState inst i s) (rm : BitVec 3) :
    Acc op k (Instructions.MUL_GPRv (BitVec.add ip 2#64) c rm) := by
  have size : MoveWidth c.operand_size := .inr op.legacy.operand
  unfold Instructions.MUL_GPRv
  refine Acc.gpr d _ _ ?_
  intro x l
  refine Acc.guard d _ _ ?_
  exact effFinish d l _ (regCanonical (op.low d)) (mulEffect size x) _
    (fun t => finishNext _ _ t)

theorem Acc.mulMem8 (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (rm : BitVec 3) (hm : mod ≠ 3) :
    Acc op k (Instructions.MUL_MEMb (BitVec.add ip 2#64) c mod rm) := by
  unfold Instructions.MUL_MEMb
  refine Acc.address d mod rm hm _ ?_
  intro off seg next rip rsp l which adv
  have can := Canonical.afterModRM (op.low d) adv
  obtain ⟨p,rel⟩ := op.legacy.relative rip off next
  refine Acc.step _ _ p (fun t => liftM_run_of_ok rel t) ?_
  obtain ⟨a,hs⟩ := extra.segment d op.legacy which p
  refine Acc.guard d _ _ ?_
  exact effLoad d extra next can hs (.inl rfl) (fun x => mulEffect (.inl rfl) x) _
    (fun x t => finishNext _ _ t)

theorem Acc.mulMemV (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (rm : BitVec 3) (hm : mod ≠ 3) :
    Acc op k (Instructions.MUL_MEMv (BitVec.add ip 2#64) c mod rm) := by
  have size : MoveWidth c.operand_size := .inr op.legacy.operand
  unfold Instructions.MUL_MEMv
  refine Acc.address d mod rm hm _ ?_
  intro off seg next rip rsp l which adv
  have can := Canonical.afterModRM (op.low d) adv
  obtain ⟨p,rel⟩ := op.legacy.relative rip off next
  refine Acc.step _ _ p (fun t => liftM_run_of_ok rel t) ?_
  obtain ⟨a,hs⟩ := extra.segment d op.legacy which p
  refine Acc.guard d _ _ ?_
  exact effLoad d extra next can hs size (fun x => mulEffect size x) _
    (fun x t => finishNext _ _ t)

theorem Acc.imulReg8 (d : DecoderState inst i s) (rm : BitVec 3) :
    Acc op k (Instructions.IMUL_GPR8 (BitVec.add ip 2#64) c rm) := by
  unfold Instructions.IMUL_GPR8
  refine Acc.reg8 d _ _ _ ?_
  intro x l
  refine Acc.guard d _ _ ?_
  exact effFinish d l _ (regCanonical (op.low d)) (imulEffect (.inl rfl) x) _
    (fun t => finishNext _ _ t)

theorem Acc.imulRegV (d : DecoderState inst i s) (rm : BitVec 3) :
    Acc op k (Instructions.IMUL_GPRv (BitVec.add ip 2#64) c rm) := by
  have size : MoveWidth c.operand_size := .inr op.legacy.operand
  unfold Instructions.IMUL_GPRv
  refine Acc.gpr d _ _ ?_
  intro x l
  refine Acc.guard d _ _ ?_
  exact effFinish d l _ (regCanonical (op.low d)) (imulEffect size x) _
    (fun t => finishNext _ _ t)

theorem Acc.imulMem8 (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (rm : BitVec 3) (hm : mod ≠ 3) :
    Acc op k (Instructions.IMUL_MEMb (BitVec.add ip 2#64) c mod rm) := by
  unfold Instructions.IMUL_MEMb
  refine Acc.address d mod rm hm _ ?_
  intro off seg next rip rsp l which adv
  have can := Canonical.afterModRM (op.low d) adv
  obtain ⟨p,rel⟩ := op.legacy.relative rip off next
  refine Acc.step _ _ p (fun t => liftM_run_of_ok rel t) ?_
  obtain ⟨a,hs⟩ := extra.segment d op.legacy which p
  refine Acc.guard d _ _ ?_
  exact effLoad d extra next can hs (.inl rfl) (fun x => imulEffect (.inl rfl) x) _
    (fun x t => finishNext _ _ t)

theorem Acc.imulMemV (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (rm : BitVec 3) (hm : mod ≠ 3) :
    Acc op k (Instructions.IMUL_MEMv (BitVec.add ip 2#64) c mod rm) := by
  have size : MoveWidth c.operand_size := .inr op.legacy.operand
  unfold Instructions.IMUL_MEMv
  refine Acc.address d mod rm hm _ ?_
  intro off seg next rip rsp l which adv
  have can := Canonical.afterModRM (op.low d) adv
  obtain ⟨p,rel⟩ := op.legacy.relative rip off next
  refine Acc.step _ _ p (fun t => liftM_run_of_ok rel t) ?_
  obtain ⟨a,hs⟩ := extra.segment d op.legacy which p
  refine Acc.guard d _ _ ?_
  exact effLoad d extra next can hs size (fun x => imulEffect size x) _
    (fun x t => finishNext _ _ t)

theorem Acc.divReg8 (d : DecoderState inst i s) (rm : BitVec 3) :
    Acc op k (Instructions.DIV_GPR8 (BitVec.add ip 2#64) c rm) := by
  unfold Instructions.DIV_GPR8
  refine Acc.reg8 d _ _ _ ?_
  intro x l
  refine Acc.guard d _ _ ?_
  exact effFinish d l _ (regCanonical (op.low d)) (divEffect (.inl rfl) x) _
    (fun t => finishNext _ _ t)

theorem Acc.divRegV (d : DecoderState inst i s) (rm : BitVec 3) :
    Acc op k (Instructions.DIV_GPRv (BitVec.add ip 2#64) c rm) := by
  have size : MoveWidth c.operand_size := .inr op.legacy.operand
  unfold Instructions.DIV_GPRv
  refine Acc.gpr d _ _ ?_
  intro x l
  refine Acc.guard d _ _ ?_
  exact effFinish d l _ (regCanonical (op.low d)) (divEffect size x) _
    (fun t => finishNext _ _ t)

theorem Acc.divMem8 (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (rm : BitVec 3) (hm : mod ≠ 3) :
    Acc op k (Instructions.DIV_MEMb (BitVec.add ip 2#64) c mod rm) := by
  unfold Instructions.DIV_MEMb
  refine Acc.address d mod rm hm _ ?_
  intro off seg next rip rsp l which adv
  have can := Canonical.afterModRM (op.low d) adv
  obtain ⟨p,rel⟩ := op.legacy.relative rip off next
  refine Acc.step _ _ p (fun t => liftM_run_of_ok rel t) ?_
  obtain ⟨a,hs⟩ := extra.segment d op.legacy which p
  refine Acc.guard d _ _ ?_
  exact effLoad d extra next can hs (.inl rfl) (fun x => divEffect (.inl rfl) x) _
    (fun x t => finishNext _ _ t)

theorem Acc.divMemV (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (rm : BitVec 3) (hm : mod ≠ 3) :
    Acc op k (Instructions.DIV_MEMv (BitVec.add ip 2#64) c mod rm) := by
  have size : MoveWidth c.operand_size := .inr op.legacy.operand
  unfold Instructions.DIV_MEMv
  refine Acc.address d mod rm hm _ ?_
  intro off seg next rip rsp l which adv
  have can := Canonical.afterModRM (op.low d) adv
  obtain ⟨p,rel⟩ := op.legacy.relative rip off next
  refine Acc.step _ _ p (fun t => liftM_run_of_ok rel t) ?_
  obtain ⟨a,hs⟩ := extra.segment d op.legacy which p
  refine Acc.guard d _ _ ?_
  exact effLoad d extra next can hs size (fun x => divEffect size x) _
    (fun x t => finishNext _ _ t)

theorem Acc.idivReg8 (d : DecoderState inst i s) (rm : BitVec 3) :
    Acc op k (Instructions.IDIV_GPR8 (BitVec.add ip 2#64) c rm) := by
  unfold Instructions.IDIV_GPR8
  refine Acc.reg8 d _ _ _ ?_
  intro x l
  refine Acc.guard d _ _ ?_
  exact effFinish d l _ (regCanonical (op.low d)) (idivEffect (.inl rfl) x) _
    (fun t => finishNext _ _ t)

theorem Acc.idivRegV (d : DecoderState inst i s) (rm : BitVec 3) :
    Acc op k (Instructions.IDIV_GPRv (BitVec.add ip 2#64) c rm) := by
  have size : MoveWidth c.operand_size := .inr op.legacy.operand
  unfold Instructions.IDIV_GPRv
  refine Acc.gpr d _ _ ?_
  intro x l
  refine Acc.guard d _ _ ?_
  exact effFinish d l _ (regCanonical (op.low d)) (idivEffect size x) _
    (fun t => finishNext _ _ t)

theorem Acc.idivMem8 (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (rm : BitVec 3) (hm : mod ≠ 3) :
    Acc op k (Instructions.IDIV_MEMb (BitVec.add ip 2#64) c mod rm) := by
  unfold Instructions.IDIV_MEMb
  refine Acc.address d mod rm hm _ ?_
  intro off seg next rip rsp l which adv
  have can := Canonical.afterModRM (op.low d) adv
  obtain ⟨p,rel⟩ := op.legacy.relative rip off next
  refine Acc.step _ _ p (fun t => liftM_run_of_ok rel t) ?_
  obtain ⟨a,hs⟩ := extra.segment d op.legacy which p
  refine Acc.guard d _ _ ?_
  exact effLoad d extra next can hs (.inl rfl) (fun x => idivEffect (.inl rfl) x) _
    (fun x t => finishNext _ _ t)

theorem Acc.idivMemV (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (rm : BitVec 3) (hm : mod ≠ 3) :
    Acc op k (Instructions.IDIV_MEMv (BitVec.add ip 2#64) c mod rm) := by
  have size : MoveWidth c.operand_size := .inr op.legacy.operand
  unfold Instructions.IDIV_MEMv
  refine Acc.address d mod rm hm _ ?_
  intro off seg next rip rsp l which adv
  have can := Canonical.afterModRM (op.low d) adv
  obtain ⟨p,rel⟩ := op.legacy.relative rip off next
  refine Acc.step _ _ p (fun t => liftM_run_of_ok rel t) ?_
  obtain ⟨a,hs⟩ := extra.segment d op.legacy which p
  refine Acc.guard d _ _ ?_
  exact effLoad d extra next can hs size (fun x => idivEffect size x) _
    (fun x t => finishNext _ _ t)

theorem Acc.notReg8 (d : DecoderState inst i s) (rm : BitVec 3) :
    Acc op k (Instructions.NOT_GPR8 (BitVec.add ip 2#64) c rm) := by
  unfold Instructions.NOT_GPR8
  refine Acc.reg8 d _ _ _ ?_
  intro x l
  refine Acc.guard d _ _ ?_
  exact regFinish d l _ (regCanonical (op.low d)) (computesNot (.inl rfl) x)
    (by intro _; exact .byte _ _ _)

theorem Acc.notRegV (d : DecoderState inst i s) (rm : BitVec 3) :
    Acc op k (Instructions.NOT_GPRv (BitVec.add ip 2#64) c rm) := by
  have size : MoveWidth c.operand_size := .inr op.legacy.operand
  unfold Instructions.NOT_GPRv
  refine Acc.gpr d _ _ ?_
  intro x l
  refine Acc.guard d _ _ ?_
  exact regFinish d l _ (regCanonical (op.low d)) (computesNot size x)
    (by intro _; exact .wide _ size _)

theorem Acc.notMem8 (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (rm : BitVec 3) (hm : mod ≠ 3) :
    Acc op k (Instructions.NOT_MEMb (BitVec.add ip 2#64) c mod rm) := by
  unfold Instructions.NOT_MEMb
  refine Acc.address d mod rm hm _ ?_
  intro off seg next rip rsp l which adv
  have can := Canonical.afterModRM (op.low d) adv
  obtain ⟨p,rel⟩ := op.legacy.relative rip off next
  refine Acc.step _ _ p (fun t => liftM_run_of_ok rel t) ?_
  obtain ⟨a,hs⟩ := extra.segment d op.legacy which p
  refine Acc.rmw d extra next hs (.inl rfl) false _ ?_
  intro x
  exact memFinish d l next can (computesNot (.inl rfl) x) hs (.inl rfl) false

theorem Acc.notLock8 (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (rm : BitVec 3) (hm : mod ≠ 3) :
    Acc op k (Instructions.NOT_LOCK_MEMb (BitVec.add ip 2#64) c mod rm) := by
  unfold Instructions.NOT_LOCK_MEMb
  refine Acc.address d mod rm hm _ ?_
  intro off seg next rip rsp l which adv
  have can := Canonical.afterModRM (op.low d) adv
  obtain ⟨p,rel⟩ := op.legacy.relative rip off next
  refine Acc.step _ _ p (fun t => liftM_run_of_ok rel t) ?_
  obtain ⟨a,hs⟩ := extra.segment d op.legacy which p
  refine Acc.rmw d extra next hs (.inl rfl) true _ ?_
  intro x
  exact memFinish d l next can (computesNot (.inl rfl) x) hs (.inl rfl) true

theorem Acc.notMemV (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (rm : BitVec 3) (hm : mod ≠ 3) :
    Acc op k (Instructions.NOT_MEMv (BitVec.add ip 2#64) c mod rm) := by
  have size : MoveWidth c.operand_size := .inr op.legacy.operand
  unfold Instructions.NOT_MEMv
  refine Acc.address d mod rm hm _ ?_
  intro off seg next rip rsp l which adv
  have can := Canonical.afterModRM (op.low d) adv
  obtain ⟨p,rel⟩ := op.legacy.relative rip off next
  refine Acc.step _ _ p (fun t => liftM_run_of_ok rel t) ?_
  obtain ⟨a,hs⟩ := extra.segment d op.legacy which p
  refine Acc.rmw d extra next hs size false _ ?_
  intro x
  exact memFinish d l next can (computesNot size x) hs size false

theorem Acc.notLockV (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (rm : BitVec 3) (hm : mod ≠ 3) :
    Acc op k (Instructions.NOT_LOCK_MEMv (BitVec.add ip 2#64) c mod rm) := by
  have size : MoveWidth c.operand_size := .inr op.legacy.operand
  unfold Instructions.NOT_LOCK_MEMv
  refine Acc.address d mod rm hm _ ?_
  intro off seg next rip rsp l which adv
  have can := Canonical.afterModRM (op.low d) adv
  obtain ⟨p,rel⟩ := op.legacy.relative rip off next
  refine Acc.step _ _ p (fun t => liftM_run_of_ok rel t) ?_
  obtain ⟨a,hs⟩ := extra.segment d op.legacy which p
  refine Acc.rmw d extra next hs size true _ ?_
  intro x
  exact memFinish d l next can (computesNot size x) hs size true

theorem Acc.negReg8 (d : DecoderState inst i s) (rm : BitVec 3) :
    Acc op k (Instructions.NEG_GPR8 (BitVec.add ip 2#64) c rm) := by
  unfold Instructions.NEG_GPR8
  refine Acc.reg8 d _ _ _ ?_
  intro x l
  refine Acc.guard d _ _ ?_
  exact regFinish d l _ (regCanonical (op.low d)) (computesNeg (.inl rfl) x)
    (by intro _; exact .byte _ _ _)

theorem Acc.negRegV (d : DecoderState inst i s) (rm : BitVec 3) :
    Acc op k (Instructions.NEG_GPRv (BitVec.add ip 2#64) c rm) := by
  have size : MoveWidth c.operand_size := .inr op.legacy.operand
  unfold Instructions.NEG_GPRv
  refine Acc.gpr d _ _ ?_
  intro x l
  refine Acc.guard d _ _ ?_
  exact regFinish d l _ (regCanonical (op.low d)) (computesNeg size x)
    (by intro _; exact .wide _ size _)

theorem Acc.negMem8 (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (rm : BitVec 3) (hm : mod ≠ 3) :
    Acc op k (Instructions.NEG_MEMb (BitVec.add ip 2#64) c mod rm) := by
  unfold Instructions.NEG_MEMb
  refine Acc.address d mod rm hm _ ?_
  intro off seg next rip rsp l which adv
  have can := Canonical.afterModRM (op.low d) adv
  obtain ⟨p,rel⟩ := op.legacy.relative rip off next
  refine Acc.step _ _ p (fun t => liftM_run_of_ok rel t) ?_
  obtain ⟨a,hs⟩ := extra.segment d op.legacy which p
  refine Acc.rmw d extra next hs (.inl rfl) false _ ?_
  intro x
  exact memFinish d l next can (computesNeg (.inl rfl) x) hs (.inl rfl) false

theorem Acc.negLock8 (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (rm : BitVec 3) (hm : mod ≠ 3) :
    Acc op k (Instructions.NEG_LOCK_MEMb (BitVec.add ip 2#64) c mod rm) := by
  unfold Instructions.NEG_LOCK_MEMb
  refine Acc.address d mod rm hm _ ?_
  intro off seg next rip rsp l which adv
  have can := Canonical.afterModRM (op.low d) adv
  obtain ⟨p,rel⟩ := op.legacy.relative rip off next
  refine Acc.step _ _ p (fun t => liftM_run_of_ok rel t) ?_
  obtain ⟨a,hs⟩ := extra.segment d op.legacy which p
  refine Acc.rmw d extra next hs (.inl rfl) true _ ?_
  intro x
  exact memFinish d l next can (computesNeg (.inl rfl) x) hs (.inl rfl) true

theorem Acc.negMemV (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (rm : BitVec 3) (hm : mod ≠ 3) :
    Acc op k (Instructions.NEG_MEMv (BitVec.add ip 2#64) c mod rm) := by
  have size : MoveWidth c.operand_size := .inr op.legacy.operand
  unfold Instructions.NEG_MEMv
  refine Acc.address d mod rm hm _ ?_
  intro off seg next rip rsp l which adv
  have can := Canonical.afterModRM (op.low d) adv
  obtain ⟨p,rel⟩ := op.legacy.relative rip off next
  refine Acc.step _ _ p (fun t => liftM_run_of_ok rel t) ?_
  obtain ⟨a,hs⟩ := extra.segment d op.legacy which p
  refine Acc.rmw d extra next hs size false _ ?_
  intro x
  exact memFinish d l next can (computesNeg size x) hs size false

theorem Acc.negLockV (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (rm : BitVec 3) (hm : mod ≠ 3) :
    Acc op k (Instructions.NEG_LOCK_MEMv (BitVec.add ip 2#64) c mod rm) := by
  have size : MoveWidth c.operand_size := .inr op.legacy.operand
  unfold Instructions.NEG_LOCK_MEMv
  refine Acc.address d mod rm hm _ ?_
  intro off seg next rip rsp l which adv
  have can := Canonical.afterModRM (op.low d) adv
  obtain ⟨p,rel⟩ := op.legacy.relative rip off next
  refine Acc.step _ _ p (fun t => liftM_run_of_ok rel t) ?_
  obtain ⟨a,hs⟩ := extra.segment d op.legacy which p
  refine Acc.rmw d extra next hs size true _ ?_
  intro x
  exact memFinish d l next can (computesNeg size x) hs size true

theorem Acc.testReg8 (d : DecoderState inst i s) (rm : BitVec 3) :
    Acc op k (Instructions.TEST_GPR8_IMMb_F6r0 (BitVec.add ip 2#64) c rm) := by
  unfold Instructions.TEST_GPR8_IMMb_F6r0
  refine Acc.reg8 d _ _ _ ?_
  intro x l
  refine Acc.imm d (BitVec.add ip 2#64) (m := 8) (w := 8) (.inl rfl) (by decide) _ ?_
  intro y l'
  refine Acc.guard d _ _ ?_
  exact effFinish d l' _ (immRegCanonical (op.low d))
    (Effect.flags (computesTest (.inl rfl) x y)) _ (fun t => finishImm _ _ t)

theorem Acc.testMem8 (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (rm : BitVec 3) (hm : mod ≠ 3) :
    Acc op k (Instructions.TEST_MEMb_IMMb_F6r0 (BitVec.add ip 2#64) c mod rm) := by
  unfold Instructions.TEST_MEMb_IMMb_F6r0
  refine Acc.address d mod rm hm _ ?_
  intro off seg next rip rsp l which adv
  refine Acc.imm d next (m := 8) (w := 8) (.inl rfl) (by decide) _ ?_
  intro y l'
  refine Acc.step _ _ (BitVec.add next 1#64) (fun _ => rfl) ?_
  obtain ⟨p,rel⟩ := op.legacy.relative rip off (BitVec.add next 1#64)
  refine Acc.step _ _ p (fun t => liftM_run_of_ok rel t) ?_
  obtain ⟨a,hs⟩ := extra.segment d op.legacy which p
  refine Acc.guard d _ _ ?_
  exact effLoad d extra _ (immMemCanonical (op.low d) adv) hs (.inl rfl)
    (fun x => Effect.flags (computesTest (.inl rfl) x y)) _ (fun x t => finishImm _ _ t)

theorem Acc.testRegV (d : DecoderState inst i s) (rm : BitVec 3) :
    Acc op k (Instructions.TEST_GPRv_IMMz_F7r0 (BitVec.add ip 2#64) c rm) := by
  have size : MoveWidth c.operand_size := .inr op.legacy.operand
  obtain ⟨sz,le⟩ := minOperand op.legacy.operand
  have can := endImm (p := BitVec.add ip 2#64) (op.low d) ⟨0,by decide,by simp⟩
    ((Std.Integer.Min c.operand_size 32).toNat / 8) (by omega)
  unfold Instructions.TEST_GPRv_IMMz_F7r0
  refine Acc.gpr d _ _ ?_
  intro x l
  refine Acc.imm d (BitVec.add ip 2#64) (.inr sz) le _ ?_
  intro y l'
  refine Acc.guard d _ _ ?_
  exact effFinish d l' _ can (Effect.flags (computesTest size x y)) _
    (fun t => nextImm _ sz _ t)

theorem Acc.testMemV (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (rm : BitVec 3) (hm : mod ≠ 3) :
    Acc op k (Instructions.TEST_MEMv_IMMz_F7r0 (BitVec.add ip 2#64) c mod rm) := by
  have size : MoveWidth c.operand_size := .inr op.legacy.operand
  obtain ⟨sz,le⟩ := minOperand op.legacy.operand
  unfold Instructions.TEST_MEMv_IMMz_F7r0
  refine Acc.address d mod rm hm _ ?_
  intro off seg next rip rsp l which adv
  have can := endImm (op.low d) adv ((Std.Integer.Min c.operand_size 32).toNat / 8) (by omega)
  refine Acc.imm d next (.inr sz) le _ ?_
  intro y l'
  refine Acc.advance next sz _ ?_
  obtain ⟨p,rel⟩ := op.legacy.relative rip off
    (BitVec.add next (BitVec.ofNat 64 ((Std.Integer.Min c.operand_size 32).toNat / 8)))
  refine Acc.step _ _ p (fun t => liftM_run_of_ok rel t) ?_
  obtain ⟨a,hs⟩ := extra.segment d op.legacy which p
  refine Acc.guard d _ _ ?_
  exact effLoad d extra _ can hs size
    (fun x => Effect.flags (computesTest size x y)) _ (fun x t => nextImm _ sz _ t)

end Kernel.Proofs.Direct.UserInstr.GroupThree
