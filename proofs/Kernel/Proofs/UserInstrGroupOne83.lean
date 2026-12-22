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

theorem Accepts.ADD_GPRv_IMMb (d : DecoderState inst i s) (rm : BitVec 3) :
    Accepts op k (Instructions.ADD_GPRv_IMMb (BitVec.add ip 2#64) c rm) := by
  unfold Instructions.ADD_GPRv_IMMb
  refine Accepts.gpr d _ (.inr op.legacy.operand) _ ?_
  intro x l
  refine Accepts.read d _ _ (d.fetch (BitVec.add ip 2#64) 8 (.inl rfl)) ?_
  intro y l'
  refine Accepts.sext y (by decide) (sext8 (.inr op.legacy.operand)) _ ?_
  refine Accepts.guard d _ _ ?_
  exact Accepts.register d _ (immRegCanonical (op.low d)) _ (addComputes (.inr op.legacy.operand) x _) _
    (fun v => .wide _ (.inr op.legacy.operand) v) _ (fun t => finishImm _ _ _)

theorem Accepts.OR_GPRv_IMMb (d : DecoderState inst i s) (rm : BitVec 3) :
    Accepts op k (Instructions.OR_GPRv_IMMb (BitVec.add ip 2#64) c rm) := by
  unfold Instructions.OR_GPRv_IMMb
  refine Accepts.gpr d _ (.inr op.legacy.operand) _ ?_
  intro x l
  refine Accepts.read d _ _ (d.fetch (BitVec.add ip 2#64) 8 (.inl rfl)) ?_
  intro y l'
  refine Accepts.sext y (by decide) (sext8 (.inr op.legacy.operand)) _ ?_
  refine Accepts.guard d _ _ ?_
  exact Accepts.register d _ (immRegCanonical (op.low d)) _ (orComputes (.inr op.legacy.operand) x _) _
    (fun v => .wide _ (.inr op.legacy.operand) v) _ (fun t => finishImm _ _ _)

theorem Accepts.ADC_GPRv_IMMb (d : DecoderState inst i s) (rm : BitVec 3) :
    Accepts op k (Instructions.ADC_GPRv_IMMb (BitVec.add ip 2#64) c rm) := by
  unfold Instructions.ADC_GPRv_IMMb
  refine Accepts.gpr d _ (.inr op.legacy.operand) _ ?_
  intro x l
  refine Accepts.read d _ _ (d.fetch (BitVec.add ip 2#64) 8 (.inl rfl)) ?_
  intro y l'
  refine Accepts.sext y (by decide) (sext8 (.inr op.legacy.operand)) _ ?_
  refine Accepts.guard d _ _ ?_
  exact Accepts.register d _ (immRegCanonical (op.low d)) _ (adcComputes (.inr op.legacy.operand) x _) _
    (fun v => .wide _ (.inr op.legacy.operand) v) _ (fun t => finishImm _ _ _)

theorem Accepts.SBB_GPRv_IMMb (d : DecoderState inst i s) (rm : BitVec 3) :
    Accepts op k (Instructions.SBB_GPRv_IMMb (BitVec.add ip 2#64) c rm) := by
  unfold Instructions.SBB_GPRv_IMMb
  refine Accepts.gpr d _ (.inr op.legacy.operand) _ ?_
  intro x l
  refine Accepts.read d _ _ (d.fetch (BitVec.add ip 2#64) 8 (.inl rfl)) ?_
  intro y l'
  refine Accepts.sext y (by decide) (sext8 (.inr op.legacy.operand)) _ ?_
  refine Accepts.guard d _ _ ?_
  exact Accepts.register d _ (immRegCanonical (op.low d)) _ (sbbComputes (.inr op.legacy.operand) x _) _
    (fun v => .wide _ (.inr op.legacy.operand) v) _ (fun t => finishImm _ _ _)

theorem Accepts.AND_GPRv_IMMb (d : DecoderState inst i s) (rm : BitVec 3) :
    Accepts op k (Instructions.AND_GPRv_IMMb (BitVec.add ip 2#64) c rm) := by
  unfold Instructions.AND_GPRv_IMMb
  refine Accepts.gpr d _ (.inr op.legacy.operand) _ ?_
  intro x l
  refine Accepts.read d _ _ (d.fetch (BitVec.add ip 2#64) 8 (.inl rfl)) ?_
  intro y l'
  refine Accepts.sext y (by decide) (sext8 (.inr op.legacy.operand)) _ ?_
  refine Accepts.guard d _ _ ?_
  exact Accepts.register d _ (immRegCanonical (op.low d)) _ (andComputes (.inr op.legacy.operand) x _) _
    (fun v => .wide _ (.inr op.legacy.operand) v) _ (fun t => finishImm _ _ _)

theorem Accepts.SUB_GPRv_IMMb (d : DecoderState inst i s) (rm : BitVec 3) :
    Accepts op k (Instructions.SUB_GPRv_IMMb (BitVec.add ip 2#64) c rm) := by
  unfold Instructions.SUB_GPRv_IMMb
  refine Accepts.gpr d _ (.inr op.legacy.operand) _ ?_
  intro x l
  refine Accepts.read d _ _ (d.fetch (BitVec.add ip 2#64) 8 (.inl rfl)) ?_
  intro y l'
  refine Accepts.sext y (by decide) (sext8 (.inr op.legacy.operand)) _ ?_
  refine Accepts.guard d _ _ ?_
  exact Accepts.register d _ (immRegCanonical (op.low d)) _ (subComputes (.inr op.legacy.operand) x _) _
    (fun v => .wide _ (.inr op.legacy.operand) v) _ (fun t => finishImm _ _ _)

theorem Accepts.XOR_GPRv_IMMb (d : DecoderState inst i s) (rm : BitVec 3) :
    Accepts op k (Instructions.XOR_GPRv_IMMb (BitVec.add ip 2#64) c rm) := by
  unfold Instructions.XOR_GPRv_IMMb
  refine Accepts.gpr d _ (.inr op.legacy.operand) _ ?_
  intro x l
  refine Accepts.read d _ _ (d.fetch (BitVec.add ip 2#64) 8 (.inl rfl)) ?_
  intro y l'
  refine Accepts.sext y (by decide) (sext8 (.inr op.legacy.operand)) _ ?_
  refine Accepts.guard d _ _ ?_
  exact Accepts.register d _ (immRegCanonical (op.low d)) _ (xorComputes (.inr op.legacy.operand) x _) _
    (fun v => .wide _ (.inr op.legacy.operand) v) _ (fun t => finishImm _ _ _)

theorem Accepts.CMP_GPRv_IMMb (d : DecoderState inst i s) (rm : BitVec 3) :
    Accepts op k (Instructions.CMP_GPRv_IMMb (BitVec.add ip 2#64) c rm) := by
  unfold Instructions.CMP_GPRv_IMMb
  refine Accepts.gpr d _ (.inr op.legacy.operand) _ ?_
  intro x l
  refine Accepts.read d _ _ (d.fetch (BitVec.add ip 2#64) 8 (.inl rfl)) ?_
  intro y l'
  refine Accepts.sext y (by decide) (sext8 (.inr op.legacy.operand)) _ ?_
  refine Accepts.guard d _ _ ?_
  exact Accepts.flags d _ (immRegCanonical (op.low d)) _ (cmpComputes (.inr op.legacy.operand) x _) _ (fun t => finishImm _ _ _)

theorem Accepts.ADD_MEMv_IMMb (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (rm : BitVec 3) (hm : mod ≠ 3) :
    Accepts op k (Instructions.ADD_MEMv_IMMb (BitVec.add ip 2#64) c mod rm) := by
  unfold Instructions.ADD_MEMv_IMMb
  refine Accepts.effective d (BitVec.add ip 2#64) mod rm hm _ ?_
  intro o sg next rip rsp l which adv
  refine Accepts.read d _ _ (d.fetch next 8 (.inl rfl)) ?_
  intro y l'
  refine Accepts.sext y (by decide) (sext8 (.inr op.legacy.operand)) _ ?_
  refine Accepts.add next _ ?_
  refine Accepts.relative rip o _ _ ?_
  intro p
  obtain ⟨sa,hs⟩ := extra.segment d op.legacy which p
  exact Accepts.rmw d extra _ (immMemCanonical (op.low d) adv) hs (.inr op.legacy.operand) false _ _
    (fun x => addComputes (.inr op.legacy.operand) x _) (fun x t => finishImm _ _ _)

theorem Accepts.OR_MEMv_IMMb (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (rm : BitVec 3) (hm : mod ≠ 3) :
    Accepts op k (Instructions.OR_MEMv_IMMb (BitVec.add ip 2#64) c mod rm) := by
  unfold Instructions.OR_MEMv_IMMb
  refine Accepts.effective d (BitVec.add ip 2#64) mod rm hm _ ?_
  intro o sg next rip rsp l which adv
  refine Accepts.read d _ _ (d.fetch next 8 (.inl rfl)) ?_
  intro y l'
  refine Accepts.sext y (by decide) (sext8 (.inr op.legacy.operand)) _ ?_
  refine Accepts.add next _ ?_
  refine Accepts.relative rip o _ _ ?_
  intro p
  obtain ⟨sa,hs⟩ := extra.segment d op.legacy which p
  exact Accepts.rmw d extra _ (immMemCanonical (op.low d) adv) hs (.inr op.legacy.operand) false _ _
    (fun x => orComputes (.inr op.legacy.operand) x _) (fun x t => finishImm _ _ _)

theorem Accepts.ADC_MEMv_IMMb (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (rm : BitVec 3) (hm : mod ≠ 3) :
    Accepts op k (Instructions.ADC_MEMv_IMMb (BitVec.add ip 2#64) c mod rm) := by
  unfold Instructions.ADC_MEMv_IMMb
  refine Accepts.effective d (BitVec.add ip 2#64) mod rm hm _ ?_
  intro o sg next rip rsp l which adv
  refine Accepts.read d _ _ (d.fetch next 8 (.inl rfl)) ?_
  intro y l'
  refine Accepts.sext y (by decide) (sext8 (.inr op.legacy.operand)) _ ?_
  refine Accepts.add next _ ?_
  refine Accepts.relative rip o _ _ ?_
  intro p
  obtain ⟨sa,hs⟩ := extra.segment d op.legacy which p
  exact Accepts.rmw d extra _ (immMemCanonical (op.low d) adv) hs (.inr op.legacy.operand) false _ _
    (fun x => adcComputes (.inr op.legacy.operand) x _) (fun x t => finishImm _ _ _)

theorem Accepts.SBB_MEMv_IMMb (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (rm : BitVec 3) (hm : mod ≠ 3) :
    Accepts op k (Instructions.SBB_MEMv_IMMb (BitVec.add ip 2#64) c mod rm) := by
  unfold Instructions.SBB_MEMv_IMMb
  refine Accepts.effective d (BitVec.add ip 2#64) mod rm hm _ ?_
  intro o sg next rip rsp l which adv
  refine Accepts.read d _ _ (d.fetch next 8 (.inl rfl)) ?_
  intro y l'
  refine Accepts.sext y (by decide) (sext8 (.inr op.legacy.operand)) _ ?_
  refine Accepts.add next _ ?_
  refine Accepts.relative rip o _ _ ?_
  intro p
  obtain ⟨sa,hs⟩ := extra.segment d op.legacy which p
  exact Accepts.rmw d extra _ (immMemCanonical (op.low d) adv) hs (.inr op.legacy.operand) false _ _
    (fun x => sbbComputes (.inr op.legacy.operand) x _) (fun x t => finishImm _ _ _)

theorem Accepts.AND_MEMv_IMMb (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (rm : BitVec 3) (hm : mod ≠ 3) :
    Accepts op k (Instructions.AND_MEMv_IMMb (BitVec.add ip 2#64) c mod rm) := by
  unfold Instructions.AND_MEMv_IMMb
  refine Accepts.effective d (BitVec.add ip 2#64) mod rm hm _ ?_
  intro o sg next rip rsp l which adv
  refine Accepts.read d _ _ (d.fetch next 8 (.inl rfl)) ?_
  intro y l'
  refine Accepts.sext y (by decide) (sext8 (.inr op.legacy.operand)) _ ?_
  refine Accepts.add next _ ?_
  refine Accepts.relative rip o _ _ ?_
  intro p
  obtain ⟨sa,hs⟩ := extra.segment d op.legacy which p
  exact Accepts.rmw d extra _ (immMemCanonical (op.low d) adv) hs (.inr op.legacy.operand) false _ _
    (fun x => andComputes (.inr op.legacy.operand) x _) (fun x t => finishImm _ _ _)

theorem Accepts.SUB_MEMv_IMMb (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (rm : BitVec 3) (hm : mod ≠ 3) :
    Accepts op k (Instructions.SUB_MEMv_IMMb (BitVec.add ip 2#64) c mod rm) := by
  unfold Instructions.SUB_MEMv_IMMb
  refine Accepts.effective d (BitVec.add ip 2#64) mod rm hm _ ?_
  intro o sg next rip rsp l which adv
  refine Accepts.read d _ _ (d.fetch next 8 (.inl rfl)) ?_
  intro y l'
  refine Accepts.sext y (by decide) (sext8 (.inr op.legacy.operand)) _ ?_
  refine Accepts.add next _ ?_
  refine Accepts.relative rip o _ _ ?_
  intro p
  obtain ⟨sa,hs⟩ := extra.segment d op.legacy which p
  exact Accepts.rmw d extra _ (immMemCanonical (op.low d) adv) hs (.inr op.legacy.operand) false _ _
    (fun x => subComputes (.inr op.legacy.operand) x _) (fun x t => finishImm _ _ _)

theorem Accepts.XOR_MEMv_IMMb (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (rm : BitVec 3) (hm : mod ≠ 3) :
    Accepts op k (Instructions.XOR_MEMv_IMMb (BitVec.add ip 2#64) c mod rm) := by
  unfold Instructions.XOR_MEMv_IMMb
  refine Accepts.effective d (BitVec.add ip 2#64) mod rm hm _ ?_
  intro o sg next rip rsp l which adv
  refine Accepts.read d _ _ (d.fetch next 8 (.inl rfl)) ?_
  intro y l'
  refine Accepts.sext y (by decide) (sext8 (.inr op.legacy.operand)) _ ?_
  refine Accepts.add next _ ?_
  refine Accepts.relative rip o _ _ ?_
  intro p
  obtain ⟨sa,hs⟩ := extra.segment d op.legacy which p
  exact Accepts.rmw d extra _ (immMemCanonical (op.low d) adv) hs (.inr op.legacy.operand) false _ _
    (fun x => xorComputes (.inr op.legacy.operand) x _) (fun x t => finishImm _ _ _)

theorem Accepts.CMP_MEMv_IMMb (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (rm : BitVec 3) (hm : mod ≠ 3) :
    Accepts op k (Instructions.CMP_MEMv_IMMb (BitVec.add ip 2#64) c mod rm) := by
  unfold Instructions.CMP_MEMv_IMMb
  refine Accepts.effective d (BitVec.add ip 2#64) mod rm hm _ ?_
  intro o sg next rip rsp l which adv
  refine Accepts.read d _ _ (d.fetch next 8 (.inl rfl)) ?_
  intro y l'
  refine Accepts.sext y (by decide) (sext8 (.inr op.legacy.operand)) _ ?_
  refine Accepts.add next _ ?_
  refine Accepts.relative rip o _ _ ?_
  intro p
  obtain ⟨sa,hs⟩ := extra.segment d op.legacy which p
  refine Accepts.guard d _ _ ?_
  exact Accepts.compare d extra _ (immMemCanonical (op.low d) adv) hs (.inr op.legacy.operand) _ _
    (fun x => cmpComputes (.inr op.legacy.operand) x _) (fun x t => finishImm _ _ _)

theorem Accepts.ADD_LOCK_MEMv_IMMb (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (rm : BitVec 3) (hm : mod ≠ 3) :
    Accepts op k (Instructions.ADD_LOCK_MEMv_IMMb (BitVec.add ip 2#64) c mod rm) := by
  unfold Instructions.ADD_LOCK_MEMv_IMMb
  refine Accepts.effective d (BitVec.add ip 2#64) mod rm hm _ ?_
  intro o sg next rip rsp l which adv
  refine Accepts.read d _ _ (d.fetch next 8 (.inl rfl)) ?_
  intro y l'
  refine Accepts.sext y (by decide) (sext8 (.inr op.legacy.operand)) _ ?_
  refine Accepts.add next _ ?_
  refine Accepts.relative rip o _ _ ?_
  intro p
  obtain ⟨sa,hs⟩ := extra.segment d op.legacy which p
  exact Accepts.rmw d extra _ (immMemCanonical (op.low d) adv) hs (.inr op.legacy.operand) true _ _
    (fun x => addComputes (.inr op.legacy.operand) x _) (fun x t => finishImm _ _ _)

theorem Accepts.OR_LOCK_MEMv_IMMb (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (rm : BitVec 3) (hm : mod ≠ 3) :
    Accepts op k (Instructions.OR_LOCK_MEMv_IMMb (BitVec.add ip 2#64) c mod rm) := by
  unfold Instructions.OR_LOCK_MEMv_IMMb
  refine Accepts.effective d (BitVec.add ip 2#64) mod rm hm _ ?_
  intro o sg next rip rsp l which adv
  refine Accepts.read d _ _ (d.fetch next 8 (.inl rfl)) ?_
  intro y l'
  refine Accepts.sext y (by decide) (sext8 (.inr op.legacy.operand)) _ ?_
  refine Accepts.add next _ ?_
  refine Accepts.relative rip o _ _ ?_
  intro p
  obtain ⟨sa,hs⟩ := extra.segment d op.legacy which p
  exact Accepts.rmw d extra _ (immMemCanonical (op.low d) adv) hs (.inr op.legacy.operand) true _ _
    (fun x => orComputes (.inr op.legacy.operand) x _) (fun x t => finishImm _ _ _)

theorem Accepts.ADC_LOCK_MEMv_IMMb (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (rm : BitVec 3) (hm : mod ≠ 3) :
    Accepts op k (Instructions.ADC_LOCK_MEMv_IMMb (BitVec.add ip 2#64) c mod rm) := by
  unfold Instructions.ADC_LOCK_MEMv_IMMb
  refine Accepts.effective d (BitVec.add ip 2#64) mod rm hm _ ?_
  intro o sg next rip rsp l which adv
  refine Accepts.read d _ _ (d.fetch next 8 (.inl rfl)) ?_
  intro y l'
  refine Accepts.sext y (by decide) (sext8 (.inr op.legacy.operand)) _ ?_
  refine Accepts.add next _ ?_
  refine Accepts.relative rip o _ _ ?_
  intro p
  obtain ⟨sa,hs⟩ := extra.segment d op.legacy which p
  exact Accepts.rmw d extra _ (immMemCanonical (op.low d) adv) hs (.inr op.legacy.operand) true _ _
    (fun x => adcComputes (.inr op.legacy.operand) x _) (fun x t => finishImm _ _ _)

theorem Accepts.SBB_LOCK_MEMv_IMMb (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (rm : BitVec 3) (hm : mod ≠ 3) :
    Accepts op k (Instructions.SBB_LOCK_MEMv_IMMb (BitVec.add ip 2#64) c mod rm) := by
  unfold Instructions.SBB_LOCK_MEMv_IMMb
  refine Accepts.effective d (BitVec.add ip 2#64) mod rm hm _ ?_
  intro o sg next rip rsp l which adv
  refine Accepts.read d _ _ (d.fetch next 8 (.inl rfl)) ?_
  intro y l'
  refine Accepts.sext y (by decide) (sext8 (.inr op.legacy.operand)) _ ?_
  refine Accepts.add next _ ?_
  refine Accepts.relative rip o _ _ ?_
  intro p
  obtain ⟨sa,hs⟩ := extra.segment d op.legacy which p
  exact Accepts.rmw d extra _ (immMemCanonical (op.low d) adv) hs (.inr op.legacy.operand) true _ _
    (fun x => sbbComputes (.inr op.legacy.operand) x _) (fun x t => finishImm _ _ _)

theorem Accepts.AND_LOCK_MEMv_IMMb (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (rm : BitVec 3) (hm : mod ≠ 3) :
    Accepts op k (Instructions.AND_LOCK_MEMv_IMMb (BitVec.add ip 2#64) c mod rm) := by
  unfold Instructions.AND_LOCK_MEMv_IMMb
  refine Accepts.effective d (BitVec.add ip 2#64) mod rm hm _ ?_
  intro o sg next rip rsp l which adv
  refine Accepts.read d _ _ (d.fetch next 8 (.inl rfl)) ?_
  intro y l'
  refine Accepts.sext y (by decide) (sext8 (.inr op.legacy.operand)) _ ?_
  refine Accepts.add next _ ?_
  refine Accepts.relative rip o _ _ ?_
  intro p
  obtain ⟨sa,hs⟩ := extra.segment d op.legacy which p
  exact Accepts.rmw d extra _ (immMemCanonical (op.low d) adv) hs (.inr op.legacy.operand) true _ _
    (fun x => andComputes (.inr op.legacy.operand) x _) (fun x t => finishImm _ _ _)

theorem Accepts.SUB_LOCK_MEMv_IMMb (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (rm : BitVec 3) (hm : mod ≠ 3) :
    Accepts op k (Instructions.SUB_LOCK_MEMv_IMMb (BitVec.add ip 2#64) c mod rm) := by
  unfold Instructions.SUB_LOCK_MEMv_IMMb
  refine Accepts.effective d (BitVec.add ip 2#64) mod rm hm _ ?_
  intro o sg next rip rsp l which adv
  refine Accepts.read d _ _ (d.fetch next 8 (.inl rfl)) ?_
  intro y l'
  refine Accepts.sext y (by decide) (sext8 (.inr op.legacy.operand)) _ ?_
  refine Accepts.add next _ ?_
  refine Accepts.relative rip o _ _ ?_
  intro p
  obtain ⟨sa,hs⟩ := extra.segment d op.legacy which p
  exact Accepts.rmw d extra _ (immMemCanonical (op.low d) adv) hs (.inr op.legacy.operand) true _ _
    (fun x => subComputes (.inr op.legacy.operand) x _) (fun x t => finishImm _ _ _)

theorem Accepts.XOR_LOCK_MEMv_IMMb (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (rm : BitVec 3) (hm : mod ≠ 3) :
    Accepts op k (Instructions.XOR_LOCK_MEMv_IMMb (BitVec.add ip 2#64) c mod rm) := by
  unfold Instructions.XOR_LOCK_MEMv_IMMb
  refine Accepts.effective d (BitVec.add ip 2#64) mod rm hm _ ?_
  intro o sg next rip rsp l which adv
  refine Accepts.read d _ _ (d.fetch next 8 (.inl rfl)) ?_
  intro y l'
  refine Accepts.sext y (by decide) (sext8 (.inr op.legacy.operand)) _ ?_
  refine Accepts.add next _ ?_
  refine Accepts.relative rip o _ _ ?_
  intro p
  obtain ⟨sa,hs⟩ := extra.segment d op.legacy which p
  exact Accepts.rmw d extra _ (immMemCanonical (op.low d) adv) hs (.inr op.legacy.operand) true _ _
    (fun x => xorComputes (.inr op.legacy.operand) x _) (fun x t => finishImm _ _ _)

end Kernel.Proofs.Direct.UserInstr.GroupOne
