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

theorem Accepts.ADD_GPR8_IMMb_80r0 (d : DecoderState inst i s) (rm : BitVec 3) :
    Accepts op k (Instructions.ADD_GPR8_IMMb_80r0 (BitVec.add ip 2#64) c rm) := by
  unfold Instructions.ADD_GPR8_IMMb_80r0
  refine Accepts.byte d _ _ _ ?_
  refine Accepts.read d _ _ (d.fetch (BitVec.add ip 2#64) 8 (.inl rfl)) ?_
  intro y l'
  refine Accepts.sext y (by decide) (sext8 (.inl rfl)) _ ?_
  refine Accepts.guard d _ _ ?_
  exact Accepts.register d _ (immRegCanonical (op.low d)) _ (addComputes (.inl rfl) _ _) _
    (fun v => .byte _ _ v) _ (fun t => finishImm _ _ _)

theorem Accepts.OR_GPR8_IMMb_80r1 (d : DecoderState inst i s) (rm : BitVec 3) :
    Accepts op k (Instructions.OR_GPR8_IMMb_80r1 (BitVec.add ip 2#64) c rm) := by
  unfold Instructions.OR_GPR8_IMMb_80r1
  refine Accepts.byte d _ _ _ ?_
  refine Accepts.read d _ _ (d.fetch (BitVec.add ip 2#64) 8 (.inl rfl)) ?_
  intro y l'
  refine Accepts.sext y (by decide) (sext8 (.inl rfl)) _ ?_
  refine Accepts.guard d _ _ ?_
  exact Accepts.register d _ (immRegCanonical (op.low d)) _ (orComputes (.inl rfl) _ _) _
    (fun v => .byte _ _ v) _ (fun t => finishImm _ _ _)

theorem Accepts.ADC_GPR8_IMMb_80r2 (d : DecoderState inst i s) (rm : BitVec 3) :
    Accepts op k (Instructions.ADC_GPR8_IMMb_80r2 (BitVec.add ip 2#64) c rm) := by
  unfold Instructions.ADC_GPR8_IMMb_80r2
  refine Accepts.byte d _ _ _ ?_
  refine Accepts.read d _ _ (d.fetch (BitVec.add ip 2#64) 8 (.inl rfl)) ?_
  intro y l'
  refine Accepts.sext y (by decide) (sext8 (.inl rfl)) _ ?_
  refine Accepts.guard d _ _ ?_
  exact Accepts.register d _ (immRegCanonical (op.low d)) _ (adcComputes (.inl rfl) _ _) _
    (fun v => .byte _ _ v) _ (fun t => finishImm _ _ _)

theorem Accepts.SBB_GPR8_IMMb_80r3 (d : DecoderState inst i s) (rm : BitVec 3) :
    Accepts op k (Instructions.SBB_GPR8_IMMb_80r3 (BitVec.add ip 2#64) c rm) := by
  unfold Instructions.SBB_GPR8_IMMb_80r3
  refine Accepts.byte d _ _ _ ?_
  refine Accepts.read d _ _ (d.fetch (BitVec.add ip 2#64) 8 (.inl rfl)) ?_
  intro y l'
  refine Accepts.sext y (by decide) (sext8 (.inl rfl)) _ ?_
  refine Accepts.guard d _ _ ?_
  exact Accepts.register d _ (immRegCanonical (op.low d)) _ (sbbComputes (.inl rfl) _ _) _
    (fun v => .byte _ _ v) _ (fun t => finishImm _ _ _)

theorem Accepts.AND_GPR8_IMMb_80r4 (d : DecoderState inst i s) (rm : BitVec 3) :
    Accepts op k (Instructions.AND_GPR8_IMMb_80r4 (BitVec.add ip 2#64) c rm) := by
  unfold Instructions.AND_GPR8_IMMb_80r4
  refine Accepts.byte d _ _ _ ?_
  refine Accepts.read d _ _ (d.fetch (BitVec.add ip 2#64) 8 (.inl rfl)) ?_
  intro y l'
  refine Accepts.sext y (by decide) (sext8 (.inl rfl)) _ ?_
  refine Accepts.guard d _ _ ?_
  exact Accepts.register d _ (immRegCanonical (op.low d)) _ (andComputes (.inl rfl) _ _) _
    (fun v => .byte _ _ v) _ (fun t => finishImm _ _ _)

theorem Accepts.SUB_GPR8_IMMb_80r5 (d : DecoderState inst i s) (rm : BitVec 3) :
    Accepts op k (Instructions.SUB_GPR8_IMMb_80r5 (BitVec.add ip 2#64) c rm) := by
  unfold Instructions.SUB_GPR8_IMMb_80r5
  refine Accepts.byte d _ _ _ ?_
  refine Accepts.read d _ _ (d.fetch (BitVec.add ip 2#64) 8 (.inl rfl)) ?_
  intro y l'
  refine Accepts.sext y (by decide) (sext8 (.inl rfl)) _ ?_
  refine Accepts.guard d _ _ ?_
  exact Accepts.register d _ (immRegCanonical (op.low d)) _ (subComputes (.inl rfl) _ _) _
    (fun v => .byte _ _ v) _ (fun t => finishImm _ _ _)

theorem Accepts.XOR_GPR8_IMMb_80r6 (d : DecoderState inst i s) (rm : BitVec 3) :
    Accepts op k (Instructions.XOR_GPR8_IMMb_80r6 (BitVec.add ip 2#64) c rm) := by
  unfold Instructions.XOR_GPR8_IMMb_80r6
  refine Accepts.byte d _ _ _ ?_
  refine Accepts.read d _ _ (d.fetch (BitVec.add ip 2#64) 8 (.inl rfl)) ?_
  intro y l'
  refine Accepts.sext y (by decide) (sext8 (.inl rfl)) _ ?_
  refine Accepts.guard d _ _ ?_
  exact Accepts.register d _ (immRegCanonical (op.low d)) _ (xorComputes (.inl rfl) _ _) _
    (fun v => .byte _ _ v) _ (fun t => finishImm _ _ _)

theorem Accepts.CMP_GPR8_IMMb_80r7 (d : DecoderState inst i s) (rm : BitVec 3) :
    Accepts op k (Instructions.CMP_GPR8_IMMb_80r7 (BitVec.add ip 2#64) c rm) := by
  unfold Instructions.CMP_GPR8_IMMb_80r7
  refine Accepts.byte d _ _ _ ?_
  refine Accepts.read d _ _ (d.fetch (BitVec.add ip 2#64) 8 (.inl rfl)) ?_
  intro y l'
  refine Accepts.sext y (by decide) (sext8 (.inl rfl)) _ ?_
  refine Accepts.guard d _ _ ?_
  exact Accepts.flags d _ (immRegCanonical (op.low d)) _ (cmpComputes (.inl rfl) _ _) _ (fun t => finishImm _ _ _)

theorem Accepts.XOR_MEMb_IMMb_80r6 (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (rm : BitVec 3) (hm : mod ≠ 3) :
    Accepts op k (Instructions.XOR_MEMb_IMMb_80r6 (BitVec.add ip 2#64) c mod rm) := by
  unfold Instructions.XOR_MEMb_IMMb_80r6
  refine Accepts.effective d (BitVec.add ip 2#64) mod rm hm _ ?_
  intro o sg next rip rsp l which adv
  refine Accepts.read d _ _ (d.fetch next 8 (.inl rfl)) ?_
  intro y l'
  refine Accepts.sext y (by decide) (sext8 (.inl rfl)) _ ?_
  refine Accepts.add next _ ?_
  refine Accepts.relative rip o _ _ ?_
  intro p
  obtain ⟨sa,hs⟩ := extra.segment d op.legacy which p
  exact Accepts.rmw d extra _ (immMemCanonical (op.low d) adv) hs (.inl rfl) false _ _
    (fun x => xorComputes (.inl rfl) x _) (fun x t => finishImm _ _ _)

theorem Accepts.CMP_MEMb_IMMb_80r7 (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (rm : BitVec 3) (hm : mod ≠ 3) :
    Accepts op k (Instructions.CMP_MEMb_IMMb_80r7 (BitVec.add ip 2#64) c mod rm) := by
  unfold Instructions.CMP_MEMb_IMMb_80r7
  refine Accepts.effective d (BitVec.add ip 2#64) mod rm hm _ ?_
  intro o sg next rip rsp l which adv
  refine Accepts.read d _ _ (d.fetch next 8 (.inl rfl)) ?_
  intro y l'
  refine Accepts.sext y (by decide) (sext8 (.inl rfl)) _ ?_
  refine Accepts.add next _ ?_
  refine Accepts.relative rip o _ _ ?_
  intro p
  obtain ⟨sa,hs⟩ := extra.segment d op.legacy which p
  refine Accepts.guard d _ _ ?_
  exact Accepts.compare d extra _ (immMemCanonical (op.low d) adv) hs (.inl rfl) _ _
    (fun x => cmpComputes (.inl rfl) x _) (fun x t => finishImm _ _ _)

theorem Accepts.ADD_MEMb_IMMb_80r0 (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (rm : BitVec 3) (hm : mod ≠ 3) :
    Accepts op k (Instructions.ADD_MEMb_IMMb_80r0 (BitVec.add ip 2#64) c mod rm) := by
  unfold Instructions.ADD_MEMb_IMMb_80r0
  refine Accepts.effective d (BitVec.add ip 2#64) mod rm hm _ ?_
  intro o sg next rip rsp l which adv
  refine Accepts.read d _ _ (d.fetch next 8 (.inl rfl)) ?_
  intro y l'
  refine Accepts.sext y (by decide) (sext8 (.inl rfl)) _ ?_
  refine Accepts.add next _ ?_
  refine Accepts.relative rip o _ _ ?_
  intro p
  obtain ⟨sa,hs⟩ := extra.segment d op.legacy which p
  exact Accepts.rmw d extra _ (immMemCanonical (op.low d) adv) hs (.inl rfl) false _ _
    (fun x => addComputes (.inl rfl) x _) (fun x t => finishImm _ _ _)

theorem Accepts.OR_MEMb_IMMb_80r1 (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (rm : BitVec 3) (hm : mod ≠ 3) :
    Accepts op k (Instructions.OR_MEMb_IMMb_80r1 (BitVec.add ip 2#64) c mod rm) := by
  unfold Instructions.OR_MEMb_IMMb_80r1
  refine Accepts.effective d (BitVec.add ip 2#64) mod rm hm _ ?_
  intro o sg next rip rsp l which adv
  refine Accepts.read d _ _ (d.fetch next 8 (.inl rfl)) ?_
  intro y l'
  refine Accepts.sext y (by decide) (sext8 (.inl rfl)) _ ?_
  refine Accepts.add next _ ?_
  refine Accepts.relative rip o _ _ ?_
  intro p
  obtain ⟨sa,hs⟩ := extra.segment d op.legacy which p
  exact Accepts.rmw d extra _ (immMemCanonical (op.low d) adv) hs (.inl rfl) false _ _
    (fun x => orComputes (.inl rfl) x _) (fun x t => finishImm _ _ _)

theorem Accepts.ADC_MEMb_IMMb_80r2 (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (rm : BitVec 3) (hm : mod ≠ 3) :
    Accepts op k (Instructions.ADC_MEMb_IMMb_80r2 (BitVec.add ip 2#64) c mod rm) := by
  unfold Instructions.ADC_MEMb_IMMb_80r2
  refine Accepts.effective d (BitVec.add ip 2#64) mod rm hm _ ?_
  intro o sg next rip rsp l which adv
  refine Accepts.read d _ _ (d.fetch next 8 (.inl rfl)) ?_
  intro y l'
  refine Accepts.sext y (by decide) (sext8 (.inl rfl)) _ ?_
  refine Accepts.add next _ ?_
  refine Accepts.relative rip o _ _ ?_
  intro p
  obtain ⟨sa,hs⟩ := extra.segment d op.legacy which p
  exact Accepts.rmw d extra _ (immMemCanonical (op.low d) adv) hs (.inl rfl) false _ _
    (fun x => adcComputes (.inl rfl) x _) (fun x t => finishImm _ _ _)

theorem Accepts.SBB_MEMb_IMMb_80r3 (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (rm : BitVec 3) (hm : mod ≠ 3) :
    Accepts op k (Instructions.SBB_MEMb_IMMb_80r3 (BitVec.add ip 2#64) c mod rm) := by
  unfold Instructions.SBB_MEMb_IMMb_80r3
  refine Accepts.effective d (BitVec.add ip 2#64) mod rm hm _ ?_
  intro o sg next rip rsp l which adv
  refine Accepts.read d _ _ (d.fetch next 8 (.inl rfl)) ?_
  intro y l'
  refine Accepts.sext y (by decide) (sext8 (.inl rfl)) _ ?_
  refine Accepts.add next _ ?_
  refine Accepts.relative rip o _ _ ?_
  intro p
  obtain ⟨sa,hs⟩ := extra.segment d op.legacy which p
  exact Accepts.rmw d extra _ (immMemCanonical (op.low d) adv) hs (.inl rfl) false _ _
    (fun x => sbbComputes (.inl rfl) x _) (fun x t => finishImm _ _ _)

theorem Accepts.AND_MEMb_IMMb_80r4 (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (rm : BitVec 3) (hm : mod ≠ 3) :
    Accepts op k (Instructions.AND_MEMb_IMMb_80r4 (BitVec.add ip 2#64) c mod rm) := by
  unfold Instructions.AND_MEMb_IMMb_80r4
  refine Accepts.effective d (BitVec.add ip 2#64) mod rm hm _ ?_
  intro o sg next rip rsp l which adv
  refine Accepts.read d _ _ (d.fetch next 8 (.inl rfl)) ?_
  intro y l'
  refine Accepts.sext y (by decide) (sext8 (.inl rfl)) _ ?_
  refine Accepts.add next _ ?_
  refine Accepts.relative rip o _ _ ?_
  intro p
  obtain ⟨sa,hs⟩ := extra.segment d op.legacy which p
  exact Accepts.rmw d extra _ (immMemCanonical (op.low d) adv) hs (.inl rfl) false _ _
    (fun x => andComputes (.inl rfl) x _) (fun x t => finishImm _ _ _)

theorem Accepts.SUB_MEMb_IMMb_80r5 (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (rm : BitVec 3) (hm : mod ≠ 3) :
    Accepts op k (Instructions.SUB_MEMb_IMMb_80r5 (BitVec.add ip 2#64) c mod rm) := by
  unfold Instructions.SUB_MEMb_IMMb_80r5
  refine Accepts.effective d (BitVec.add ip 2#64) mod rm hm _ ?_
  intro o sg next rip rsp l which adv
  refine Accepts.read d _ _ (d.fetch next 8 (.inl rfl)) ?_
  intro y l'
  refine Accepts.sext y (by decide) (sext8 (.inl rfl)) _ ?_
  refine Accepts.add next _ ?_
  refine Accepts.relative rip o _ _ ?_
  intro p
  obtain ⟨sa,hs⟩ := extra.segment d op.legacy which p
  exact Accepts.rmw d extra _ (immMemCanonical (op.low d) adv) hs (.inl rfl) false _ _
    (fun x => subComputes (.inl rfl) x _) (fun x t => finishImm _ _ _)

theorem Accepts.ADD_LOCK_MEMb_IMMb_80r0 (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (rm : BitVec 3) (hm : mod ≠ 3) :
    Accepts op k (Instructions.ADD_LOCK_MEMb_IMMb_80r0 (BitVec.add ip 2#64) c mod rm) := by
  unfold Instructions.ADD_LOCK_MEMb_IMMb_80r0
  refine Accepts.effective d (BitVec.add ip 2#64) mod rm hm _ ?_
  intro o sg next rip rsp l which adv
  refine Accepts.read d _ _ (d.fetch next 8 (.inl rfl)) ?_
  intro y l'
  refine Accepts.sext y (by decide) (sext8 (.inl rfl)) _ ?_
  refine Accepts.add next _ ?_
  refine Accepts.relative rip o _ _ ?_
  intro p
  obtain ⟨sa,hs⟩ := extra.segment d op.legacy which p
  exact Accepts.rmw d extra _ (immMemCanonical (op.low d) adv) hs (.inl rfl) true _ _
    (fun x => addComputes (.inl rfl) x _) (fun x t => finishImm _ _ _)

theorem Accepts.OR_LOCK_MEMb_IMMb_80r1 (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (rm : BitVec 3) (hm : mod ≠ 3) :
    Accepts op k (Instructions.OR_LOCK_MEMb_IMMb_80r1 (BitVec.add ip 2#64) c mod rm) := by
  unfold Instructions.OR_LOCK_MEMb_IMMb_80r1
  refine Accepts.effective d (BitVec.add ip 2#64) mod rm hm _ ?_
  intro o sg next rip rsp l which adv
  refine Accepts.read d _ _ (d.fetch next 8 (.inl rfl)) ?_
  intro y l'
  refine Accepts.sext y (by decide) (sext8 (.inl rfl)) _ ?_
  refine Accepts.add next _ ?_
  refine Accepts.relative rip o _ _ ?_
  intro p
  obtain ⟨sa,hs⟩ := extra.segment d op.legacy which p
  exact Accepts.rmw d extra _ (immMemCanonical (op.low d) adv) hs (.inl rfl) true _ _
    (fun x => orComputes (.inl rfl) x _) (fun x t => finishImm _ _ _)

theorem Accepts.ADC_LOCK_MEMb_IMMb_80r2 (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (rm : BitVec 3) (hm : mod ≠ 3) :
    Accepts op k (Instructions.ADC_LOCK_MEMb_IMMb_80r2 (BitVec.add ip 2#64) c mod rm) := by
  unfold Instructions.ADC_LOCK_MEMb_IMMb_80r2
  refine Accepts.effective d (BitVec.add ip 2#64) mod rm hm _ ?_
  intro o sg next rip rsp l which adv
  refine Accepts.read d _ _ (d.fetch next 8 (.inl rfl)) ?_
  intro y l'
  refine Accepts.sext y (by decide) (sext8 (.inl rfl)) _ ?_
  refine Accepts.add next _ ?_
  refine Accepts.relative rip o _ _ ?_
  intro p
  obtain ⟨sa,hs⟩ := extra.segment d op.legacy which p
  exact Accepts.rmw d extra _ (immMemCanonical (op.low d) adv) hs (.inl rfl) true _ _
    (fun x => adcComputes (.inl rfl) x _) (fun x t => finishImm _ _ _)

theorem Accepts.SBB_LOCK_MEMb_IMMb_80r3 (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (rm : BitVec 3) (hm : mod ≠ 3) :
    Accepts op k (Instructions.SBB_LOCK_MEMb_IMMb_80r3 (BitVec.add ip 2#64) c mod rm) := by
  unfold Instructions.SBB_LOCK_MEMb_IMMb_80r3
  refine Accepts.effective d (BitVec.add ip 2#64) mod rm hm _ ?_
  intro o sg next rip rsp l which adv
  refine Accepts.read d _ _ (d.fetch next 8 (.inl rfl)) ?_
  intro y l'
  refine Accepts.sext y (by decide) (sext8 (.inl rfl)) _ ?_
  refine Accepts.add next _ ?_
  refine Accepts.relative rip o _ _ ?_
  intro p
  obtain ⟨sa,hs⟩ := extra.segment d op.legacy which p
  exact Accepts.rmw d extra _ (immMemCanonical (op.low d) adv) hs (.inl rfl) true _ _
    (fun x => sbbComputes (.inl rfl) x _) (fun x t => finishImm _ _ _)

theorem Accepts.AND_LOCK_MEMb_IMMb_80r4 (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (rm : BitVec 3) (hm : mod ≠ 3) :
    Accepts op k (Instructions.AND_LOCK_MEMb_IMMb_80r4 (BitVec.add ip 2#64) c mod rm) := by
  unfold Instructions.AND_LOCK_MEMb_IMMb_80r4
  refine Accepts.effective d (BitVec.add ip 2#64) mod rm hm _ ?_
  intro o sg next rip rsp l which adv
  refine Accepts.read d _ _ (d.fetch next 8 (.inl rfl)) ?_
  intro y l'
  refine Accepts.sext y (by decide) (sext8 (.inl rfl)) _ ?_
  refine Accepts.add next _ ?_
  refine Accepts.relative rip o _ _ ?_
  intro p
  obtain ⟨sa,hs⟩ := extra.segment d op.legacy which p
  exact Accepts.rmw d extra _ (immMemCanonical (op.low d) adv) hs (.inl rfl) true _ _
    (fun x => andComputes (.inl rfl) x _) (fun x t => finishImm _ _ _)

theorem Accepts.SUB_LOCK_MEMb_IMMb_80r5 (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (rm : BitVec 3) (hm : mod ≠ 3) :
    Accepts op k (Instructions.SUB_LOCK_MEMb_IMMb_80r5 (BitVec.add ip 2#64) c mod rm) := by
  unfold Instructions.SUB_LOCK_MEMb_IMMb_80r5
  refine Accepts.effective d (BitVec.add ip 2#64) mod rm hm _ ?_
  intro o sg next rip rsp l which adv
  refine Accepts.read d _ _ (d.fetch next 8 (.inl rfl)) ?_
  intro y l'
  refine Accepts.sext y (by decide) (sext8 (.inl rfl)) _ ?_
  refine Accepts.add next _ ?_
  refine Accepts.relative rip o _ _ ?_
  intro p
  obtain ⟨sa,hs⟩ := extra.segment d op.legacy which p
  exact Accepts.rmw d extra _ (immMemCanonical (op.low d) adv) hs (.inl rfl) true _ _
    (fun x => subComputes (.inl rfl) x _) (fun x t => finishImm _ _ _)

theorem Accepts.XOR_LOCK_MEMb_IMMb_80r6 (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (rm : BitVec 3) (hm : mod ≠ 3) :
    Accepts op k (Instructions.XOR_LOCK_MEMb_IMMb_80r6 (BitVec.add ip 2#64) c mod rm) := by
  unfold Instructions.XOR_LOCK_MEMb_IMMb_80r6
  refine Accepts.effective d (BitVec.add ip 2#64) mod rm hm _ ?_
  intro o sg next rip rsp l which adv
  refine Accepts.read d _ _ (d.fetch next 8 (.inl rfl)) ?_
  intro y l'
  refine Accepts.sext y (by decide) (sext8 (.inl rfl)) _ ?_
  refine Accepts.add next _ ?_
  refine Accepts.relative rip o _ _ ?_
  intro p
  obtain ⟨sa,hs⟩ := extra.segment d op.legacy which p
  exact Accepts.rmw d extra _ (immMemCanonical (op.low d) adv) hs (.inl rfl) true _ _
    (fun x => xorComputes (.inl rfl) x _) (fun x t => finishImm _ _ _)

end Kernel.Proofs.Direct.UserInstr.GroupOne
