import Kernel.Proofs.UserInstrGroupOneCore

namespace Kernel.Proofs.Direct.UserInstr.GroupOne
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec UserAccess
open GroupTwo
open BitForm (Computes finishNext finishImm)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option backward.isDefEq.lazyWhnfCore false
set_option pp.structureInstances false

variable [inst : Bindings] {i : Fin 16} {s : BusCpu} {n j k : Nat} {ip : Addr}
  {c : Instruction_Context} {keep esc : Bool} {ob : BitVec 8}
  {op : Opcode i s esc c ip ob n j keep}

theorem Accepts.ADD_GPRv_IMMz (d : DecoderState inst i s) (rm : BitVec 3) :
    Accepts op k (Instructions.ADD_GPRv_IMMz (BitVec.add ip 2#64) c rm) := by
  unfold Instructions.ADD_GPRv_IMMz
  refine Accepts.gpr d _ (.inr op.legacy.operand) _ ?_
  intro x l
  refine Accepts.fetchMin d (BitVec.add ip 2#64) op.legacy.operand _ ?_
  intro y l'
  refine Accepts.sext y (sextZ op.legacy.operand).1 (sextZ op.legacy.operand).2 _ ?_
  refine Accepts.guard d _ _ ?_
  exact Accepts.register d _ (regCanonicalZ (op.low d) op.legacy.operand) _ (addComputes (.inr op.legacy.operand) x _) _
    (fun v => .wide _ (.inr op.legacy.operand) v) _ (fun t => finishDiv _ op.legacy.operand _ _)

theorem Accepts.OR_GPRv_IMMz (d : DecoderState inst i s) (rm : BitVec 3) :
    Accepts op k (Instructions.OR_GPRv_IMMz (BitVec.add ip 2#64) c rm) := by
  unfold Instructions.OR_GPRv_IMMz
  refine Accepts.gpr d _ (.inr op.legacy.operand) _ ?_
  intro x l
  refine Accepts.fetchMin d (BitVec.add ip 2#64) op.legacy.operand _ ?_
  intro y l'
  refine Accepts.sext y (sextZ op.legacy.operand).1 (sextZ op.legacy.operand).2 _ ?_
  refine Accepts.guard d _ _ ?_
  exact Accepts.register d _ (regCanonicalZ (op.low d) op.legacy.operand) _ (orComputes (.inr op.legacy.operand) x _) _
    (fun v => .wide _ (.inr op.legacy.operand) v) _ (fun t => finishDiv _ op.legacy.operand _ _)

theorem Accepts.ADC_GPRv_IMMz (d : DecoderState inst i s) (rm : BitVec 3) :
    Accepts op k (Instructions.ADC_GPRv_IMMz (BitVec.add ip 2#64) c rm) := by
  unfold Instructions.ADC_GPRv_IMMz
  refine Accepts.gpr d _ (.inr op.legacy.operand) _ ?_
  intro x l
  refine Accepts.fetchMin d (BitVec.add ip 2#64) op.legacy.operand _ ?_
  intro y l'
  refine Accepts.sext y (sextZ op.legacy.operand).1 (sextZ op.legacy.operand).2 _ ?_
  refine Accepts.guard d _ _ ?_
  exact Accepts.register d _ (regCanonicalZ (op.low d) op.legacy.operand) _ (adcComputes (.inr op.legacy.operand) x _) _
    (fun v => .wide _ (.inr op.legacy.operand) v) _ (fun t => finishDiv _ op.legacy.operand _ _)

theorem Accepts.SBB_GPRv_IMMz (d : DecoderState inst i s) (rm : BitVec 3) :
    Accepts op k (Instructions.SBB_GPRv_IMMz (BitVec.add ip 2#64) c rm) := by
  unfold Instructions.SBB_GPRv_IMMz
  refine Accepts.gpr d _ (.inr op.legacy.operand) _ ?_
  intro x l
  refine Accepts.fetchMin d (BitVec.add ip 2#64) op.legacy.operand _ ?_
  intro y l'
  refine Accepts.sext y (sextZ op.legacy.operand).1 (sextZ op.legacy.operand).2 _ ?_
  refine Accepts.guard d _ _ ?_
  exact Accepts.register d _ (regCanonicalZ (op.low d) op.legacy.operand) _ (sbbComputes (.inr op.legacy.operand) x _) _
    (fun v => .wide _ (.inr op.legacy.operand) v) _ (fun t => finishDiv _ op.legacy.operand _ _)

theorem Accepts.AND_GPRv_IMMz (d : DecoderState inst i s) (rm : BitVec 3) :
    Accepts op k (Instructions.AND_GPRv_IMMz (BitVec.add ip 2#64) c rm) := by
  unfold Instructions.AND_GPRv_IMMz
  refine Accepts.gpr d _ (.inr op.legacy.operand) _ ?_
  intro x l
  refine Accepts.fetchMin d (BitVec.add ip 2#64) op.legacy.operand _ ?_
  intro y l'
  refine Accepts.sext y (sextZ op.legacy.operand).1 (sextZ op.legacy.operand).2 _ ?_
  refine Accepts.guard d _ _ ?_
  exact Accepts.register d _ (regCanonicalZ (op.low d) op.legacy.operand) _ (andComputes (.inr op.legacy.operand) x _) _
    (fun v => .wide _ (.inr op.legacy.operand) v) _ (fun t => finishDiv _ op.legacy.operand _ _)

theorem Accepts.SUB_GPRv_IMMz (d : DecoderState inst i s) (rm : BitVec 3) :
    Accepts op k (Instructions.SUB_GPRv_IMMz (BitVec.add ip 2#64) c rm) := by
  unfold Instructions.SUB_GPRv_IMMz
  refine Accepts.gpr d _ (.inr op.legacy.operand) _ ?_
  intro x l
  refine Accepts.fetchMin d (BitVec.add ip 2#64) op.legacy.operand _ ?_
  intro y l'
  refine Accepts.sext y (sextZ op.legacy.operand).1 (sextZ op.legacy.operand).2 _ ?_
  refine Accepts.guard d _ _ ?_
  exact Accepts.register d _ (regCanonicalZ (op.low d) op.legacy.operand) _ (subComputes (.inr op.legacy.operand) x _) _
    (fun v => .wide _ (.inr op.legacy.operand) v) _ (fun t => finishDiv _ op.legacy.operand _ _)

theorem Accepts.XOR_GPRv_IMMz (d : DecoderState inst i s) (rm : BitVec 3) :
    Accepts op k (Instructions.XOR_GPRv_IMMz (BitVec.add ip 2#64) c rm) := by
  unfold Instructions.XOR_GPRv_IMMz
  refine Accepts.gpr d _ (.inr op.legacy.operand) _ ?_
  intro x l
  refine Accepts.fetchMin d (BitVec.add ip 2#64) op.legacy.operand _ ?_
  intro y l'
  refine Accepts.sext y (sextZ op.legacy.operand).1 (sextZ op.legacy.operand).2 _ ?_
  refine Accepts.guard d _ _ ?_
  exact Accepts.register d _ (regCanonicalZ (op.low d) op.legacy.operand) _ (xorComputes (.inr op.legacy.operand) x _) _
    (fun v => .wide _ (.inr op.legacy.operand) v) _ (fun t => finishDiv _ op.legacy.operand _ _)

theorem Accepts.CMP_GPRv_IMMz (d : DecoderState inst i s) (rm : BitVec 3) :
    Accepts op k (Instructions.CMP_GPRv_IMMz (BitVec.add ip 2#64) c rm) := by
  unfold Instructions.CMP_GPRv_IMMz
  refine Accepts.gpr d _ (.inr op.legacy.operand) _ ?_
  intro x l
  refine Accepts.fetchMin d (BitVec.add ip 2#64) op.legacy.operand _ ?_
  intro y l'
  refine Accepts.sext y (sextZ op.legacy.operand).1 (sextZ op.legacy.operand).2 _ ?_
  refine Accepts.guard d _ _ ?_
  exact Accepts.flags d _ (regCanonicalZ (op.low d) op.legacy.operand) _ (cmpComputes (.inr op.legacy.operand) x _) _ (fun t => finishDiv _ op.legacy.operand _ _)

theorem Accepts.ADD_MEMv_IMMz (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (rm : BitVec 3) (hm : mod ≠ 3) :
    Accepts op k (Instructions.ADD_MEMv_IMMz (BitVec.add ip 2#64) c mod rm) := by
  unfold Instructions.ADD_MEMv_IMMz
  refine Accepts.effective d (BitVec.add ip 2#64) mod rm hm _ ?_
  intro o sg next rip rsp l which adv
  refine Accepts.fetchMin d next op.legacy.operand _ ?_
  intro y l'
  refine Accepts.sext y (sextZ op.legacy.operand).1 (sextZ op.legacy.operand).2 _ ?_
  refine Accepts.div op.legacy.operand _ ?_
  refine Accepts.addInt next _ _ ?_
  refine Accepts.relative rip o _ _ ?_
  intro p
  obtain ⟨sa,hs⟩ := extra.segment d op.legacy which p
  exact Accepts.rmw d extra _ (memCanonicalZ (op.low d) adv op.legacy.operand) hs (.inr op.legacy.operand) false _ _
    (fun x => addComputes (.inr op.legacy.operand) x _) (fun x t => finishDiv _ op.legacy.operand _ _)

theorem Accepts.OR_MEMv_IMMz (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (rm : BitVec 3) (hm : mod ≠ 3) :
    Accepts op k (Instructions.OR_MEMv_IMMz (BitVec.add ip 2#64) c mod rm) := by
  unfold Instructions.OR_MEMv_IMMz
  refine Accepts.effective d (BitVec.add ip 2#64) mod rm hm _ ?_
  intro o sg next rip rsp l which adv
  refine Accepts.fetchMin d next op.legacy.operand _ ?_
  intro y l'
  refine Accepts.sext y (sextZ op.legacy.operand).1 (sextZ op.legacy.operand).2 _ ?_
  refine Accepts.div op.legacy.operand _ ?_
  refine Accepts.addInt next _ _ ?_
  refine Accepts.relative rip o _ _ ?_
  intro p
  obtain ⟨sa,hs⟩ := extra.segment d op.legacy which p
  exact Accepts.rmw d extra _ (memCanonicalZ (op.low d) adv op.legacy.operand) hs (.inr op.legacy.operand) false _ _
    (fun x => orComputes (.inr op.legacy.operand) x _) (fun x t => finishDiv _ op.legacy.operand _ _)

theorem Accepts.ADC_MEMv_IMMz (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (rm : BitVec 3) (hm : mod ≠ 3) :
    Accepts op k (Instructions.ADC_MEMv_IMMz (BitVec.add ip 2#64) c mod rm) := by
  unfold Instructions.ADC_MEMv_IMMz
  refine Accepts.effective d (BitVec.add ip 2#64) mod rm hm _ ?_
  intro o sg next rip rsp l which adv
  refine Accepts.fetchMin d next op.legacy.operand _ ?_
  intro y l'
  refine Accepts.sext y (sextZ op.legacy.operand).1 (sextZ op.legacy.operand).2 _ ?_
  refine Accepts.div op.legacy.operand _ ?_
  refine Accepts.addInt next _ _ ?_
  refine Accepts.relative rip o _ _ ?_
  intro p
  obtain ⟨sa,hs⟩ := extra.segment d op.legacy which p
  exact Accepts.rmw d extra _ (memCanonicalZ (op.low d) adv op.legacy.operand) hs (.inr op.legacy.operand) false _ _
    (fun x => adcComputes (.inr op.legacy.operand) x _) (fun x t => finishDiv _ op.legacy.operand _ _)

theorem Accepts.SBB_MEMv_IMMz (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (rm : BitVec 3) (hm : mod ≠ 3) :
    Accepts op k (Instructions.SBB_MEMv_IMMz (BitVec.add ip 2#64) c mod rm) := by
  unfold Instructions.SBB_MEMv_IMMz
  refine Accepts.effective d (BitVec.add ip 2#64) mod rm hm _ ?_
  intro o sg next rip rsp l which adv
  refine Accepts.fetchMin d next op.legacy.operand _ ?_
  intro y l'
  refine Accepts.sext y (sextZ op.legacy.operand).1 (sextZ op.legacy.operand).2 _ ?_
  refine Accepts.div op.legacy.operand _ ?_
  refine Accepts.addInt next _ _ ?_
  refine Accepts.relative rip o _ _ ?_
  intro p
  obtain ⟨sa,hs⟩ := extra.segment d op.legacy which p
  exact Accepts.rmw d extra _ (memCanonicalZ (op.low d) adv op.legacy.operand) hs (.inr op.legacy.operand) false _ _
    (fun x => sbbComputes (.inr op.legacy.operand) x _) (fun x t => finishDiv _ op.legacy.operand _ _)

theorem Accepts.AND_MEMv_IMMz (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (rm : BitVec 3) (hm : mod ≠ 3) :
    Accepts op k (Instructions.AND_MEMv_IMMz (BitVec.add ip 2#64) c mod rm) := by
  unfold Instructions.AND_MEMv_IMMz
  refine Accepts.effective d (BitVec.add ip 2#64) mod rm hm _ ?_
  intro o sg next rip rsp l which adv
  refine Accepts.fetchMin d next op.legacy.operand _ ?_
  intro y l'
  refine Accepts.sext y (sextZ op.legacy.operand).1 (sextZ op.legacy.operand).2 _ ?_
  refine Accepts.div op.legacy.operand _ ?_
  refine Accepts.addInt next _ _ ?_
  refine Accepts.relative rip o _ _ ?_
  intro p
  obtain ⟨sa,hs⟩ := extra.segment d op.legacy which p
  exact Accepts.rmw d extra _ (memCanonicalZ (op.low d) adv op.legacy.operand) hs (.inr op.legacy.operand) false _ _
    (fun x => andComputes (.inr op.legacy.operand) x _) (fun x t => finishDiv _ op.legacy.operand _ _)

theorem Accepts.SUB_MEMv_IMMz (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (rm : BitVec 3) (hm : mod ≠ 3) :
    Accepts op k (Instructions.SUB_MEMv_IMMz (BitVec.add ip 2#64) c mod rm) := by
  unfold Instructions.SUB_MEMv_IMMz
  refine Accepts.effective d (BitVec.add ip 2#64) mod rm hm _ ?_
  intro o sg next rip rsp l which adv
  refine Accepts.fetchMin d next op.legacy.operand _ ?_
  intro y l'
  refine Accepts.sext y (sextZ op.legacy.operand).1 (sextZ op.legacy.operand).2 _ ?_
  refine Accepts.div op.legacy.operand _ ?_
  refine Accepts.addInt next _ _ ?_
  refine Accepts.relative rip o _ _ ?_
  intro p
  obtain ⟨sa,hs⟩ := extra.segment d op.legacy which p
  exact Accepts.rmw d extra _ (memCanonicalZ (op.low d) adv op.legacy.operand) hs (.inr op.legacy.operand) false _ _
    (fun x => subComputes (.inr op.legacy.operand) x _) (fun x t => finishDiv _ op.legacy.operand _ _)

theorem Accepts.XOR_MEMv_IMMz (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (rm : BitVec 3) (hm : mod ≠ 3) :
    Accepts op k (Instructions.XOR_MEMv_IMMz (BitVec.add ip 2#64) c mod rm) := by
  unfold Instructions.XOR_MEMv_IMMz
  refine Accepts.effective d (BitVec.add ip 2#64) mod rm hm _ ?_
  intro o sg next rip rsp l which adv
  refine Accepts.fetchMin d next op.legacy.operand _ ?_
  intro y l'
  refine Accepts.sext y (sextZ op.legacy.operand).1 (sextZ op.legacy.operand).2 _ ?_
  refine Accepts.div op.legacy.operand _ ?_
  refine Accepts.addInt next _ _ ?_
  refine Accepts.relative rip o _ _ ?_
  intro p
  obtain ⟨sa,hs⟩ := extra.segment d op.legacy which p
  exact Accepts.rmw d extra _ (memCanonicalZ (op.low d) adv op.legacy.operand) hs (.inr op.legacy.operand) false _ _
    (fun x => xorComputes (.inr op.legacy.operand) x _) (fun x t => finishDiv _ op.legacy.operand _ _)

theorem Accepts.CMP_MEMv_IMMz (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (rm : BitVec 3) (hm : mod ≠ 3) :
    Accepts op k (Instructions.CMP_MEMv_IMMz (BitVec.add ip 2#64) c mod rm) := by
  unfold Instructions.CMP_MEMv_IMMz
  refine Accepts.effective d (BitVec.add ip 2#64) mod rm hm _ ?_
  intro o sg next rip rsp l which adv
  refine Accepts.fetchMin d next op.legacy.operand _ ?_
  intro y l'
  refine Accepts.sext y (sextZ op.legacy.operand).1 (sextZ op.legacy.operand).2 _ ?_
  refine Accepts.div op.legacy.operand _ ?_
  refine Accepts.addInt next _ _ ?_
  refine Accepts.relative rip o _ _ ?_
  intro p
  obtain ⟨sa,hs⟩ := extra.segment d op.legacy which p
  refine Accepts.guard d _ _ ?_
  exact Accepts.compare d extra _ (memCanonicalZ (op.low d) adv op.legacy.operand) hs (.inr op.legacy.operand) _ _
    (fun x => cmpComputes (.inr op.legacy.operand) x _) (fun x t => finishDiv _ op.legacy.operand _ _)

theorem Accepts.ADD_LOCK_MEMv_IMMz (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (rm : BitVec 3) (hm : mod ≠ 3) :
    Accepts op k (Instructions.ADD_LOCK_MEMv_IMMz (BitVec.add ip 2#64) c mod rm) := by
  unfold Instructions.ADD_LOCK_MEMv_IMMz
  refine Accepts.effective d (BitVec.add ip 2#64) mod rm hm _ ?_
  intro o sg next rip rsp l which adv
  refine Accepts.fetchMin d next op.legacy.operand _ ?_
  intro y l'
  refine Accepts.sext y (sextZ op.legacy.operand).1 (sextZ op.legacy.operand).2 _ ?_
  refine Accepts.div op.legacy.operand _ ?_
  refine Accepts.addInt next _ _ ?_
  refine Accepts.relative rip o _ _ ?_
  intro p
  obtain ⟨sa,hs⟩ := extra.segment d op.legacy which p
  exact Accepts.rmw d extra _ (memCanonicalZ (op.low d) adv op.legacy.operand) hs (.inr op.legacy.operand) true _ _
    (fun x => addComputes (.inr op.legacy.operand) x _) (fun x t => finishDiv _ op.legacy.operand _ _)

theorem Accepts.OR_LOCK_MEMv_IMMz (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (rm : BitVec 3) (hm : mod ≠ 3) :
    Accepts op k (Instructions.OR_LOCK_MEMv_IMMz (BitVec.add ip 2#64) c mod rm) := by
  unfold Instructions.OR_LOCK_MEMv_IMMz
  refine Accepts.effective d (BitVec.add ip 2#64) mod rm hm _ ?_
  intro o sg next rip rsp l which adv
  refine Accepts.fetchMin d next op.legacy.operand _ ?_
  intro y l'
  refine Accepts.sext y (sextZ op.legacy.operand).1 (sextZ op.legacy.operand).2 _ ?_
  refine Accepts.div op.legacy.operand _ ?_
  refine Accepts.addInt next _ _ ?_
  refine Accepts.relative rip o _ _ ?_
  intro p
  obtain ⟨sa,hs⟩ := extra.segment d op.legacy which p
  exact Accepts.rmw d extra _ (memCanonicalZ (op.low d) adv op.legacy.operand) hs (.inr op.legacy.operand) true _ _
    (fun x => orComputes (.inr op.legacy.operand) x _) (fun x t => finishDiv _ op.legacy.operand _ _)

theorem Accepts.ADC_LOCK_MEMv_IMMz (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (rm : BitVec 3) (hm : mod ≠ 3) :
    Accepts op k (Instructions.ADC_LOCK_MEMv_IMMz (BitVec.add ip 2#64) c mod rm) := by
  unfold Instructions.ADC_LOCK_MEMv_IMMz
  refine Accepts.effective d (BitVec.add ip 2#64) mod rm hm _ ?_
  intro o sg next rip rsp l which adv
  refine Accepts.fetchMin d next op.legacy.operand _ ?_
  intro y l'
  refine Accepts.sext y (sextZ op.legacy.operand).1 (sextZ op.legacy.operand).2 _ ?_
  refine Accepts.div op.legacy.operand _ ?_
  refine Accepts.addInt next _ _ ?_
  refine Accepts.relative rip o _ _ ?_
  intro p
  obtain ⟨sa,hs⟩ := extra.segment d op.legacy which p
  exact Accepts.rmw d extra _ (memCanonicalZ (op.low d) adv op.legacy.operand) hs (.inr op.legacy.operand) true _ _
    (fun x => adcComputes (.inr op.legacy.operand) x _) (fun x t => finishDiv _ op.legacy.operand _ _)

theorem Accepts.SBB_LOCK_MEMv_IMMz (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (rm : BitVec 3) (hm : mod ≠ 3) :
    Accepts op k (Instructions.SBB_LOCK_MEMv_IMMz (BitVec.add ip 2#64) c mod rm) := by
  unfold Instructions.SBB_LOCK_MEMv_IMMz
  refine Accepts.effective d (BitVec.add ip 2#64) mod rm hm _ ?_
  intro o sg next rip rsp l which adv
  refine Accepts.fetchMin d next op.legacy.operand _ ?_
  intro y l'
  refine Accepts.sext y (sextZ op.legacy.operand).1 (sextZ op.legacy.operand).2 _ ?_
  refine Accepts.div op.legacy.operand _ ?_
  refine Accepts.addInt next _ _ ?_
  refine Accepts.relative rip o _ _ ?_
  intro p
  obtain ⟨sa,hs⟩ := extra.segment d op.legacy which p
  exact Accepts.rmw d extra _ (memCanonicalZ (op.low d) adv op.legacy.operand) hs (.inr op.legacy.operand) true _ _
    (fun x => sbbComputes (.inr op.legacy.operand) x _) (fun x t => finishDiv _ op.legacy.operand _ _)

theorem Accepts.AND_LOCK_MEMv_IMMz (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (rm : BitVec 3) (hm : mod ≠ 3) :
    Accepts op k (Instructions.AND_LOCK_MEMv_IMMz (BitVec.add ip 2#64) c mod rm) := by
  unfold Instructions.AND_LOCK_MEMv_IMMz
  refine Accepts.effective d (BitVec.add ip 2#64) mod rm hm _ ?_
  intro o sg next rip rsp l which adv
  refine Accepts.fetchMin d next op.legacy.operand _ ?_
  intro y l'
  refine Accepts.sext y (sextZ op.legacy.operand).1 (sextZ op.legacy.operand).2 _ ?_
  refine Accepts.div op.legacy.operand _ ?_
  refine Accepts.addInt next _ _ ?_
  refine Accepts.relative rip o _ _ ?_
  intro p
  obtain ⟨sa,hs⟩ := extra.segment d op.legacy which p
  exact Accepts.rmw d extra _ (memCanonicalZ (op.low d) adv op.legacy.operand) hs (.inr op.legacy.operand) true _ _
    (fun x => andComputes (.inr op.legacy.operand) x _) (fun x t => finishDiv _ op.legacy.operand _ _)

theorem Accepts.SUB_LOCK_MEMv_IMMz (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (rm : BitVec 3) (hm : mod ≠ 3) :
    Accepts op k (Instructions.SUB_LOCK_MEMv_IMMz (BitVec.add ip 2#64) c mod rm) := by
  unfold Instructions.SUB_LOCK_MEMv_IMMz
  refine Accepts.effective d (BitVec.add ip 2#64) mod rm hm _ ?_
  intro o sg next rip rsp l which adv
  refine Accepts.fetchMin d next op.legacy.operand _ ?_
  intro y l'
  refine Accepts.sext y (sextZ op.legacy.operand).1 (sextZ op.legacy.operand).2 _ ?_
  refine Accepts.div op.legacy.operand _ ?_
  refine Accepts.addInt next _ _ ?_
  refine Accepts.relative rip o _ _ ?_
  intro p
  obtain ⟨sa,hs⟩ := extra.segment d op.legacy which p
  exact Accepts.rmw d extra _ (memCanonicalZ (op.low d) adv op.legacy.operand) hs (.inr op.legacy.operand) true _ _
    (fun x => subComputes (.inr op.legacy.operand) x _) (fun x t => finishDiv _ op.legacy.operand _ _)

theorem Accepts.XOR_LOCK_MEMv_IMMz (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (rm : BitVec 3) (hm : mod ≠ 3) :
    Accepts op k (Instructions.XOR_LOCK_MEMv_IMMz (BitVec.add ip 2#64) c mod rm) := by
  unfold Instructions.XOR_LOCK_MEMv_IMMz
  refine Accepts.effective d (BitVec.add ip 2#64) mod rm hm _ ?_
  intro o sg next rip rsp l which adv
  refine Accepts.fetchMin d next op.legacy.operand _ ?_
  intro y l'
  refine Accepts.sext y (sextZ op.legacy.operand).1 (sextZ op.legacy.operand).2 _ ?_
  refine Accepts.div op.legacy.operand _ ?_
  refine Accepts.addInt next _ _ ?_
  refine Accepts.relative rip o _ _ ?_
  intro p
  obtain ⟨sa,hs⟩ := extra.segment d op.legacy which p
  exact Accepts.rmw d extra _ (memCanonicalZ (op.low d) adv op.legacy.operand) hs (.inr op.legacy.operand) true _ _
    (fun x => xorComputes (.inr op.legacy.operand) x _) (fun x t => finishDiv _ op.legacy.operand _ _)

end Kernel.Proofs.Direct.UserInstr.GroupOne
