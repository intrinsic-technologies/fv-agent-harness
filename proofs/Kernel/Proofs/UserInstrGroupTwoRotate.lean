import Kernel.Proofs.UserInstrGroupTwoCore

namespace Kernel.Proofs.Direct.UserInstr.GroupTwo
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec UserAccess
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

theorem Accepts.ROL_GPR8_IMMb (d : DecoderState inst i s) (rm : BitVec 3) :
    Accepts op k (Instructions.ROL_GPR8_IMMb (BitVec.add ip 2#64) c rm) := by
  unfold Instructions.ROL_GPR8_IMMb
  refine Accepts.byte d _ _ _ ?_
  refine Accepts.read d _ _ (d.fetch (BitVec.add ip 2#64) 8 (.inl rfl)) ?_
  intro y l'
  refine Accepts.guard d _ _ ?_
  exact Accepts.register d _ (immRegCanonical (op.low d)) _ (rolComputes (.inl rfl) _ y) _
    (fun v => .byte _ _ v) _ (fun t => finishImm _ _ _)

theorem Accepts.ROL_MEMb_IMMb (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (rm : BitVec 3) (hm : mod ≠ 3) :
    Accepts op k (Instructions.ROL_MEMb_IMMb (BitVec.add ip 2#64) c mod rm) := by
  unfold Instructions.ROL_MEMb_IMMb
  refine Accepts.effective d (BitVec.add ip 2#64) mod rm hm _ ?_
  intro o sg next rip rsp l which adv
  refine Accepts.read d _ _ (d.fetch next 8 (.inl rfl)) ?_
  intro y l'
  refine Accepts.add next _ ?_
  refine Accepts.relative rip o _ _ ?_
  intro p
  obtain ⟨sa,hs⟩ := extra.segment d op.legacy which p
  refine Accepts.guard d _ _ ?_
  exact Accepts.memory d extra _ (immMemCanonical (op.low d) adv) hs (.inl rfl) _ _
    (fun x => rolComputes (.inl rfl) x y) (fun x t => finishImm _ _ _)

theorem Accepts.ROR_GPR8_IMMb (d : DecoderState inst i s) (rm : BitVec 3) :
    Accepts op k (Instructions.ROR_GPR8_IMMb (BitVec.add ip 2#64) c rm) := by
  unfold Instructions.ROR_GPR8_IMMb
  refine Accepts.byte d _ _ _ ?_
  refine Accepts.read d _ _ (d.fetch (BitVec.add ip 2#64) 8 (.inl rfl)) ?_
  intro y l'
  refine Accepts.guard d _ _ ?_
  exact Accepts.register d _ (immRegCanonical (op.low d)) _ (rorComputes (.inl rfl) _ y) _
    (fun v => .byte _ _ v) _ (fun t => finishImm _ _ _)

theorem Accepts.ROR_MEMb_IMMb (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (rm : BitVec 3) (hm : mod ≠ 3) :
    Accepts op k (Instructions.ROR_MEMb_IMMb (BitVec.add ip 2#64) c mod rm) := by
  unfold Instructions.ROR_MEMb_IMMb
  refine Accepts.effective d (BitVec.add ip 2#64) mod rm hm _ ?_
  intro o sg next rip rsp l which adv
  refine Accepts.read d _ _ (d.fetch next 8 (.inl rfl)) ?_
  intro y l'
  refine Accepts.add next _ ?_
  refine Accepts.relative rip o _ _ ?_
  intro p
  obtain ⟨sa,hs⟩ := extra.segment d op.legacy which p
  refine Accepts.guard d _ _ ?_
  exact Accepts.memory d extra _ (immMemCanonical (op.low d) adv) hs (.inl rfl) _ _
    (fun x => rorComputes (.inl rfl) x y) (fun x t => finishImm _ _ _)

theorem Accepts.RCL_GPR8_IMMb (d : DecoderState inst i s) (rm : BitVec 3) :
    Accepts op k (Instructions.RCL_GPR8_IMMb (BitVec.add ip 2#64) c rm) := by
  unfold Instructions.RCL_GPR8_IMMb
  refine Accepts.byte d _ _ _ ?_
  refine Accepts.read d _ _ (d.fetch (BitVec.add ip 2#64) 8 (.inl rfl)) ?_
  intro y l'
  refine Accepts.guard d _ _ ?_
  exact Accepts.register d _ (immRegCanonical (op.low d)) _ (rclComputes (.inl rfl) _ y) _
    (fun v => .byte _ _ v) _ (fun t => finishImm _ _ _)

theorem Accepts.RCL_MEMb_IMMb (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (rm : BitVec 3) (hm : mod ≠ 3) :
    Accepts op k (Instructions.RCL_MEMb_IMMb (BitVec.add ip 2#64) c mod rm) := by
  unfold Instructions.RCL_MEMb_IMMb
  refine Accepts.effective d (BitVec.add ip 2#64) mod rm hm _ ?_
  intro o sg next rip rsp l which adv
  refine Accepts.read d _ _ (d.fetch next 8 (.inl rfl)) ?_
  intro y l'
  refine Accepts.add next _ ?_
  refine Accepts.relative rip o _ _ ?_
  intro p
  obtain ⟨sa,hs⟩ := extra.segment d op.legacy which p
  refine Accepts.guard d _ _ ?_
  exact Accepts.memory d extra _ (immMemCanonical (op.low d) adv) hs (.inl rfl) _ _
    (fun x => rclComputes (.inl rfl) x y) (fun x t => finishImm _ _ _)

theorem Accepts.RCR_GPR8_IMMb (d : DecoderState inst i s) (rm : BitVec 3) :
    Accepts op k (Instructions.RCR_GPR8_IMMb (BitVec.add ip 2#64) c rm) := by
  unfold Instructions.RCR_GPR8_IMMb
  refine Accepts.byte d _ _ _ ?_
  refine Accepts.read d _ _ (d.fetch (BitVec.add ip 2#64) 8 (.inl rfl)) ?_
  intro y l'
  refine Accepts.guard d _ _ ?_
  exact Accepts.register d _ (immRegCanonical (op.low d)) _ (rcrComputes (.inl rfl) _ y) _
    (fun v => .byte _ _ v) _ (fun t => finishImm _ _ _)

theorem Accepts.RCR_MEMb_IMMb (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (rm : BitVec 3) (hm : mod ≠ 3) :
    Accepts op k (Instructions.RCR_MEMb_IMMb (BitVec.add ip 2#64) c mod rm) := by
  unfold Instructions.RCR_MEMb_IMMb
  refine Accepts.effective d (BitVec.add ip 2#64) mod rm hm _ ?_
  intro o sg next rip rsp l which adv
  refine Accepts.read d _ _ (d.fetch next 8 (.inl rfl)) ?_
  intro y l'
  refine Accepts.add next _ ?_
  refine Accepts.relative rip o _ _ ?_
  intro p
  obtain ⟨sa,hs⟩ := extra.segment d op.legacy which p
  refine Accepts.guard d _ _ ?_
  exact Accepts.memory d extra _ (immMemCanonical (op.low d) adv) hs (.inl rfl) _ _
    (fun x => rcrComputes (.inl rfl) x y) (fun x t => finishImm _ _ _)

theorem Accepts.ROL_GPRv_IMMb (d : DecoderState inst i s) (rm : BitVec 3) :
    Accepts op k (Instructions.ROL_GPRv_IMMb (BitVec.add ip 2#64) c rm) := by
  unfold Instructions.ROL_GPRv_IMMb
  refine Accepts.gpr d _ (.inr op.legacy.operand) _ ?_
  intro x l
  refine Accepts.read d _ _ (d.fetch (BitVec.add ip 2#64) 8 (.inl rfl)) ?_
  intro y l'
  refine Accepts.guard d _ _ ?_
  exact Accepts.register d _ (immRegCanonical (op.low d)) _ (rolComputes (.inr op.legacy.operand) x y) _
    (fun v => .wide _ (.inr op.legacy.operand) v) _ (fun t => finishImm _ _ _)

theorem Accepts.ROL_MEMv_IMMb (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (rm : BitVec 3) (hm : mod ≠ 3) :
    Accepts op k (Instructions.ROL_MEMv_IMMb (BitVec.add ip 2#64) c mod rm) := by
  unfold Instructions.ROL_MEMv_IMMb
  refine Accepts.effective d (BitVec.add ip 2#64) mod rm hm _ ?_
  intro o sg next rip rsp l which adv
  refine Accepts.read d _ _ (d.fetch next 8 (.inl rfl)) ?_
  intro y l'
  refine Accepts.add next _ ?_
  refine Accepts.relative rip o _ _ ?_
  intro p
  obtain ⟨sa,hs⟩ := extra.segment d op.legacy which p
  refine Accepts.guard d _ _ ?_
  exact Accepts.memory d extra _ (immMemCanonical (op.low d) adv) hs (.inr op.legacy.operand) _ _
    (fun x => rolComputes (.inr op.legacy.operand) x y) (fun x t => finishImm _ _ _)

theorem Accepts.ROR_GPRv_IMMb (d : DecoderState inst i s) (rm : BitVec 3) :
    Accepts op k (Instructions.ROR_GPRv_IMMb (BitVec.add ip 2#64) c rm) := by
  unfold Instructions.ROR_GPRv_IMMb
  refine Accepts.gpr d _ (.inr op.legacy.operand) _ ?_
  intro x l
  refine Accepts.read d _ _ (d.fetch (BitVec.add ip 2#64) 8 (.inl rfl)) ?_
  intro y l'
  refine Accepts.guard d _ _ ?_
  exact Accepts.register d _ (immRegCanonical (op.low d)) _ (rorComputes (.inr op.legacy.operand) x y) _
    (fun v => .wide _ (.inr op.legacy.operand) v) _ (fun t => finishImm _ _ _)

theorem Accepts.ROR_MEMv_IMMb (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (rm : BitVec 3) (hm : mod ≠ 3) :
    Accepts op k (Instructions.ROR_MEMv_IMMb (BitVec.add ip 2#64) c mod rm) := by
  unfold Instructions.ROR_MEMv_IMMb
  refine Accepts.effective d (BitVec.add ip 2#64) mod rm hm _ ?_
  intro o sg next rip rsp l which adv
  refine Accepts.read d _ _ (d.fetch next 8 (.inl rfl)) ?_
  intro y l'
  refine Accepts.add next _ ?_
  refine Accepts.relative rip o _ _ ?_
  intro p
  obtain ⟨sa,hs⟩ := extra.segment d op.legacy which p
  refine Accepts.guard d _ _ ?_
  exact Accepts.memory d extra _ (immMemCanonical (op.low d) adv) hs (.inr op.legacy.operand) _ _
    (fun x => rorComputes (.inr op.legacy.operand) x y) (fun x t => finishImm _ _ _)

theorem Accepts.RCL_GPRv_IMMb (d : DecoderState inst i s) (rm : BitVec 3) :
    Accepts op k (Instructions.RCL_GPRv_IMMb (BitVec.add ip 2#64) c rm) := by
  unfold Instructions.RCL_GPRv_IMMb
  refine Accepts.gpr d _ (.inr op.legacy.operand) _ ?_
  intro x l
  refine Accepts.read d _ _ (d.fetch (BitVec.add ip 2#64) 8 (.inl rfl)) ?_
  intro y l'
  refine Accepts.guard d _ _ ?_
  exact Accepts.register d _ (immRegCanonical (op.low d)) _ (rclComputes (.inr op.legacy.operand) x y) _
    (fun v => .wide _ (.inr op.legacy.operand) v) _ (fun t => finishImm _ _ _)

theorem Accepts.RCL_MEMv_IMMb (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (rm : BitVec 3) (hm : mod ≠ 3) :
    Accepts op k (Instructions.RCL_MEMv_IMMb (BitVec.add ip 2#64) c mod rm) := by
  unfold Instructions.RCL_MEMv_IMMb
  refine Accepts.effective d (BitVec.add ip 2#64) mod rm hm _ ?_
  intro o sg next rip rsp l which adv
  refine Accepts.read d _ _ (d.fetch next 8 (.inl rfl)) ?_
  intro y l'
  refine Accepts.add next _ ?_
  refine Accepts.relative rip o _ _ ?_
  intro p
  obtain ⟨sa,hs⟩ := extra.segment d op.legacy which p
  refine Accepts.guard d _ _ ?_
  exact Accepts.memory d extra _ (immMemCanonical (op.low d) adv) hs (.inr op.legacy.operand) _ _
    (fun x => rclComputes (.inr op.legacy.operand) x y) (fun x t => finishImm _ _ _)

theorem Accepts.RCR_GPRv_IMMb (d : DecoderState inst i s) (rm : BitVec 3) :
    Accepts op k (Instructions.RCR_GPRv_IMMb (BitVec.add ip 2#64) c rm) := by
  unfold Instructions.RCR_GPRv_IMMb
  refine Accepts.gpr d _ (.inr op.legacy.operand) _ ?_
  intro x l
  refine Accepts.read d _ _ (d.fetch (BitVec.add ip 2#64) 8 (.inl rfl)) ?_
  intro y l'
  refine Accepts.guard d _ _ ?_
  exact Accepts.register d _ (immRegCanonical (op.low d)) _ (rcrComputes (.inr op.legacy.operand) x y) _
    (fun v => .wide _ (.inr op.legacy.operand) v) _ (fun t => finishImm _ _ _)

theorem Accepts.RCR_MEMv_IMMb (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (rm : BitVec 3) (hm : mod ≠ 3) :
    Accepts op k (Instructions.RCR_MEMv_IMMb (BitVec.add ip 2#64) c mod rm) := by
  unfold Instructions.RCR_MEMv_IMMb
  refine Accepts.effective d (BitVec.add ip 2#64) mod rm hm _ ?_
  intro o sg next rip rsp l which adv
  refine Accepts.read d _ _ (d.fetch next 8 (.inl rfl)) ?_
  intro y l'
  refine Accepts.add next _ ?_
  refine Accepts.relative rip o _ _ ?_
  intro p
  obtain ⟨sa,hs⟩ := extra.segment d op.legacy which p
  refine Accepts.guard d _ _ ?_
  exact Accepts.memory d extra _ (immMemCanonical (op.low d) adv) hs (.inr op.legacy.operand) _ _
    (fun x => rcrComputes (.inr op.legacy.operand) x y) (fun x t => finishImm _ _ _)

theorem Accepts.ROL_GPRv_ONE (d : DecoderState inst i s) (rm : BitVec 3) :
    Accepts op k (Instructions.ROL_GPRv_ONE (BitVec.add ip 2#64) c rm) := by
  unfold Instructions.ROL_GPRv_ONE
  refine Accepts.gpr d _ (.inr op.legacy.operand) _ ?_
  intro x l
  refine Accepts.guard d _ _ ?_
  exact Accepts.register d _ (Canonical.next (op.low d) (k := 2) (by decide)) _ (rolComputes (.inr op.legacy.operand) x _) _
    (fun v => .wide _ (.inr op.legacy.operand) v) _ (fun t => finishNext _ _ _)

theorem Accepts.ROL_MEMv_ONE (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (rm : BitVec 3) (hm : mod ≠ 3) :
    Accepts op k (Instructions.ROL_MEMv_ONE (BitVec.add ip 2#64) c mod rm) := by
  unfold Instructions.ROL_MEMv_ONE
  refine Accepts.effective d (BitVec.add ip 2#64) mod rm hm _ ?_
  intro o sg next rip rsp l which adv
  refine Accepts.relative rip o next _ ?_
  intro p
  obtain ⟨sa,hs⟩ := extra.segment d op.legacy which p
  refine Accepts.guard d _ _ ?_
  exact Accepts.memory d extra _ (Canonical.afterModRM (op.low d) adv) hs (.inr op.legacy.operand) _ _
    (fun x => rolComputes (.inr op.legacy.operand) x _) (fun x t => finishNext _ _ _)

theorem Accepts.ROR_GPRv_ONE (d : DecoderState inst i s) (rm : BitVec 3) :
    Accepts op k (Instructions.ROR_GPRv_ONE (BitVec.add ip 2#64) c rm) := by
  unfold Instructions.ROR_GPRv_ONE
  refine Accepts.gpr d _ (.inr op.legacy.operand) _ ?_
  intro x l
  refine Accepts.guard d _ _ ?_
  exact Accepts.register d _ (Canonical.next (op.low d) (k := 2) (by decide)) _ (rorComputes (.inr op.legacy.operand) x _) _
    (fun v => .wide _ (.inr op.legacy.operand) v) _ (fun t => finishNext _ _ _)

theorem Accepts.ROR_MEMv_ONE (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (rm : BitVec 3) (hm : mod ≠ 3) :
    Accepts op k (Instructions.ROR_MEMv_ONE (BitVec.add ip 2#64) c mod rm) := by
  unfold Instructions.ROR_MEMv_ONE
  refine Accepts.effective d (BitVec.add ip 2#64) mod rm hm _ ?_
  intro o sg next rip rsp l which adv
  refine Accepts.relative rip o next _ ?_
  intro p
  obtain ⟨sa,hs⟩ := extra.segment d op.legacy which p
  refine Accepts.guard d _ _ ?_
  exact Accepts.memory d extra _ (Canonical.afterModRM (op.low d) adv) hs (.inr op.legacy.operand) _ _
    (fun x => rorComputes (.inr op.legacy.operand) x _) (fun x t => finishNext _ _ _)

theorem Accepts.RCL_GPRv_ONE (d : DecoderState inst i s) (rm : BitVec 3) :
    Accepts op k (Instructions.RCL_GPRv_ONE (BitVec.add ip 2#64) c rm) := by
  unfold Instructions.RCL_GPRv_ONE
  refine Accepts.gpr d _ (.inr op.legacy.operand) _ ?_
  intro x l
  refine Accepts.guard d _ _ ?_
  exact Accepts.register d _ (Canonical.next (op.low d) (k := 2) (by decide)) _ (rclComputes (.inr op.legacy.operand) x _) _
    (fun v => .wide _ (.inr op.legacy.operand) v) _ (fun t => finishNext _ _ _)

theorem Accepts.RCL_MEMv_ONE (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (rm : BitVec 3) (hm : mod ≠ 3) :
    Accepts op k (Instructions.RCL_MEMv_ONE (BitVec.add ip 2#64) c mod rm) := by
  unfold Instructions.RCL_MEMv_ONE
  refine Accepts.effective d (BitVec.add ip 2#64) mod rm hm _ ?_
  intro o sg next rip rsp l which adv
  refine Accepts.relative rip o next _ ?_
  intro p
  obtain ⟨sa,hs⟩ := extra.segment d op.legacy which p
  refine Accepts.guard d _ _ ?_
  exact Accepts.memory d extra _ (Canonical.afterModRM (op.low d) adv) hs (.inr op.legacy.operand) _ _
    (fun x => rclComputes (.inr op.legacy.operand) x _) (fun x t => finishNext _ _ _)

theorem Accepts.RCR_GPRv_ONE (d : DecoderState inst i s) (rm : BitVec 3) :
    Accepts op k (Instructions.RCR_GPRv_ONE (BitVec.add ip 2#64) c rm) := by
  unfold Instructions.RCR_GPRv_ONE
  refine Accepts.gpr d _ (.inr op.legacy.operand) _ ?_
  intro x l
  refine Accepts.guard d _ _ ?_
  exact Accepts.register d _ (Canonical.next (op.low d) (k := 2) (by decide)) _ (rcrComputes (.inr op.legacy.operand) x _) _
    (fun v => .wide _ (.inr op.legacy.operand) v) _ (fun t => finishNext _ _ _)

theorem Accepts.RCR_MEMv_ONE (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (rm : BitVec 3) (hm : mod ≠ 3) :
    Accepts op k (Instructions.RCR_MEMv_ONE (BitVec.add ip 2#64) c mod rm) := by
  unfold Instructions.RCR_MEMv_ONE
  refine Accepts.effective d (BitVec.add ip 2#64) mod rm hm _ ?_
  intro o sg next rip rsp l which adv
  refine Accepts.relative rip o next _ ?_
  intro p
  obtain ⟨sa,hs⟩ := extra.segment d op.legacy which p
  refine Accepts.guard d _ _ ?_
  exact Accepts.memory d extra _ (Canonical.afterModRM (op.low d) adv) hs (.inr op.legacy.operand) _ _
    (fun x => rcrComputes (.inr op.legacy.operand) x _) (fun x t => finishNext _ _ _)

theorem Accepts.ROL_GPRv_CL (d : DecoderState inst i s) (rm : BitVec 3) :
    Accepts op k (Instructions.ROL_GPRv_CL (BitVec.add ip 2#64) c rm) := by
  unfold Instructions.ROL_GPRv_CL
  refine Accepts.gpr d _ (.inr op.legacy.operand) _ ?_
  intro x l
  refine Accepts.cl _ ?_
  refine Accepts.guard d _ _ ?_
  exact Accepts.register d _ (Canonical.next (op.low d) (k := 2) (by decide)) _ (rolComputes (.inr op.legacy.operand) x _) _
    (fun v => .wide _ (.inr op.legacy.operand) v) _ (fun t => finishNext _ _ _)

theorem Accepts.ROL_MEMv_CL (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (rm : BitVec 3) (hm : mod ≠ 3) :
    Accepts op k (Instructions.ROL_MEMv_CL (BitVec.add ip 2#64) c mod rm) := by
  unfold Instructions.ROL_MEMv_CL
  refine Accepts.effective d (BitVec.add ip 2#64) mod rm hm _ ?_
  intro o sg next rip rsp l which adv
  refine Accepts.cl _ ?_
  refine Accepts.relative rip o next _ ?_
  intro p
  obtain ⟨sa,hs⟩ := extra.segment d op.legacy which p
  refine Accepts.guard d _ _ ?_
  exact Accepts.memory d extra _ (Canonical.afterModRM (op.low d) adv) hs (.inr op.legacy.operand) _ _
    (fun x => rolComputes (.inr op.legacy.operand) x _) (fun x t => finishNext _ _ _)

theorem Accepts.ROR_GPRv_CL (d : DecoderState inst i s) (rm : BitVec 3) :
    Accepts op k (Instructions.ROR_GPRv_CL (BitVec.add ip 2#64) c rm) := by
  unfold Instructions.ROR_GPRv_CL
  refine Accepts.gpr d _ (.inr op.legacy.operand) _ ?_
  intro x l
  refine Accepts.cl _ ?_
  refine Accepts.guard d _ _ ?_
  exact Accepts.register d _ (Canonical.next (op.low d) (k := 2) (by decide)) _ (rorComputes (.inr op.legacy.operand) x _) _
    (fun v => .wide _ (.inr op.legacy.operand) v) _ (fun t => finishNext _ _ _)

theorem Accepts.ROR_MEMv_CL (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (rm : BitVec 3) (hm : mod ≠ 3) :
    Accepts op k (Instructions.ROR_MEMv_CL (BitVec.add ip 2#64) c mod rm) := by
  unfold Instructions.ROR_MEMv_CL
  refine Accepts.effective d (BitVec.add ip 2#64) mod rm hm _ ?_
  intro o sg next rip rsp l which adv
  refine Accepts.cl _ ?_
  refine Accepts.relative rip o next _ ?_
  intro p
  obtain ⟨sa,hs⟩ := extra.segment d op.legacy which p
  refine Accepts.guard d _ _ ?_
  exact Accepts.memory d extra _ (Canonical.afterModRM (op.low d) adv) hs (.inr op.legacy.operand) _ _
    (fun x => rorComputes (.inr op.legacy.operand) x _) (fun x t => finishNext _ _ _)

theorem Accepts.RCL_GPRv_CL (d : DecoderState inst i s) (rm : BitVec 3) :
    Accepts op k (Instructions.RCL_GPRv_CL (BitVec.add ip 2#64) c rm) := by
  unfold Instructions.RCL_GPRv_CL
  refine Accepts.gpr d _ (.inr op.legacy.operand) _ ?_
  intro x l
  refine Accepts.cl _ ?_
  refine Accepts.guard d _ _ ?_
  exact Accepts.register d _ (Canonical.next (op.low d) (k := 2) (by decide)) _ (rclComputes (.inr op.legacy.operand) x _) _
    (fun v => .wide _ (.inr op.legacy.operand) v) _ (fun t => finishNext _ _ _)

theorem Accepts.RCL_MEMv_CL (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (rm : BitVec 3) (hm : mod ≠ 3) :
    Accepts op k (Instructions.RCL_MEMv_CL (BitVec.add ip 2#64) c mod rm) := by
  unfold Instructions.RCL_MEMv_CL
  refine Accepts.effective d (BitVec.add ip 2#64) mod rm hm _ ?_
  intro o sg next rip rsp l which adv
  refine Accepts.cl _ ?_
  refine Accepts.relative rip o next _ ?_
  intro p
  obtain ⟨sa,hs⟩ := extra.segment d op.legacy which p
  refine Accepts.guard d _ _ ?_
  exact Accepts.memory d extra _ (Canonical.afterModRM (op.low d) adv) hs (.inr op.legacy.operand) _ _
    (fun x => rclComputes (.inr op.legacy.operand) x _) (fun x t => finishNext _ _ _)

theorem Accepts.RCR_GPRv_CL (d : DecoderState inst i s) (rm : BitVec 3) :
    Accepts op k (Instructions.RCR_GPRv_CL (BitVec.add ip 2#64) c rm) := by
  unfold Instructions.RCR_GPRv_CL
  refine Accepts.gpr d _ (.inr op.legacy.operand) _ ?_
  intro x l
  refine Accepts.cl _ ?_
  refine Accepts.guard d _ _ ?_
  exact Accepts.register d _ (Canonical.next (op.low d) (k := 2) (by decide)) _ (rcrComputes (.inr op.legacy.operand) x _) _
    (fun v => .wide _ (.inr op.legacy.operand) v) _ (fun t => finishNext _ _ _)

theorem Accepts.RCR_MEMv_CL (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (rm : BitVec 3) (hm : mod ≠ 3) :
    Accepts op k (Instructions.RCR_MEMv_CL (BitVec.add ip 2#64) c mod rm) := by
  unfold Instructions.RCR_MEMv_CL
  refine Accepts.effective d (BitVec.add ip 2#64) mod rm hm _ ?_
  intro o sg next rip rsp l which adv
  refine Accepts.cl _ ?_
  refine Accepts.relative rip o next _ ?_
  intro p
  obtain ⟨sa,hs⟩ := extra.segment d op.legacy which p
  refine Accepts.guard d _ _ ?_
  exact Accepts.memory d extra _ (Canonical.afterModRM (op.low d) adv) hs (.inr op.legacy.operand) _ _
    (fun x => rcrComputes (.inr op.legacy.operand) x _) (fun x t => finishNext _ _ _)

theorem Accepts.ROL_GPR8_ONE (d : DecoderState inst i s) (rm : BitVec 3) :
    Accepts op k (Instructions.ROL_GPR8_ONE (BitVec.add ip 2#64) c rm) := by
  unfold Instructions.ROL_GPR8_ONE
  refine Accepts.byte d _ _ _ ?_
  refine Accepts.guard d _ _ ?_
  exact Accepts.register d _ (Canonical.next (op.low d) (k := 2) (by decide)) _ (rolComputes (.inl rfl) _ _) _
    (fun v => .byte _ _ v) _ (fun t => finishNext _ _ _)

theorem Accepts.ROL_MEMb_ONE (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (rm : BitVec 3) (hm : mod ≠ 3) :
    Accepts op k (Instructions.ROL_MEMb_ONE (BitVec.add ip 2#64) c mod rm) := by
  unfold Instructions.ROL_MEMb_ONE
  refine Accepts.effective d (BitVec.add ip 2#64) mod rm hm _ ?_
  intro o sg next rip rsp l which adv
  refine Accepts.relative rip o next _ ?_
  intro p
  obtain ⟨sa,hs⟩ := extra.segment d op.legacy which p
  refine Accepts.guard d _ _ ?_
  exact Accepts.memory d extra _ (Canonical.afterModRM (op.low d) adv) hs (.inl rfl) _ _
    (fun x => rolComputes (.inl rfl) x _) (fun x t => finishNext _ _ _)

theorem Accepts.ROR_GPR8_ONE (d : DecoderState inst i s) (rm : BitVec 3) :
    Accepts op k (Instructions.ROR_GPR8_ONE (BitVec.add ip 2#64) c rm) := by
  unfold Instructions.ROR_GPR8_ONE
  refine Accepts.byte d _ _ _ ?_
  refine Accepts.guard d _ _ ?_
  exact Accepts.register d _ (Canonical.next (op.low d) (k := 2) (by decide)) _ (rorComputes (.inl rfl) _ _) _
    (fun v => .byte _ _ v) _ (fun t => finishNext _ _ _)

theorem Accepts.ROR_MEMb_ONE (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (rm : BitVec 3) (hm : mod ≠ 3) :
    Accepts op k (Instructions.ROR_MEMb_ONE (BitVec.add ip 2#64) c mod rm) := by
  unfold Instructions.ROR_MEMb_ONE
  refine Accepts.effective d (BitVec.add ip 2#64) mod rm hm _ ?_
  intro o sg next rip rsp l which adv
  refine Accepts.relative rip o next _ ?_
  intro p
  obtain ⟨sa,hs⟩ := extra.segment d op.legacy which p
  refine Accepts.guard d _ _ ?_
  exact Accepts.memory d extra _ (Canonical.afterModRM (op.low d) adv) hs (.inl rfl) _ _
    (fun x => rorComputes (.inl rfl) x _) (fun x t => finishNext _ _ _)

theorem Accepts.RCL_GPR8_ONE (d : DecoderState inst i s) (rm : BitVec 3) :
    Accepts op k (Instructions.RCL_GPR8_ONE (BitVec.add ip 2#64) c rm) := by
  unfold Instructions.RCL_GPR8_ONE
  refine Accepts.byte d _ _ _ ?_
  refine Accepts.guard d _ _ ?_
  exact Accepts.register d _ (Canonical.next (op.low d) (k := 2) (by decide)) _ (rclComputes (.inl rfl) _ _) _
    (fun v => .byte _ _ v) _ (fun t => finishNext _ _ _)

theorem Accepts.RCL_MEMb_ONE (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (rm : BitVec 3) (hm : mod ≠ 3) :
    Accepts op k (Instructions.RCL_MEMb_ONE (BitVec.add ip 2#64) c mod rm) := by
  unfold Instructions.RCL_MEMb_ONE
  refine Accepts.effective d (BitVec.add ip 2#64) mod rm hm _ ?_
  intro o sg next rip rsp l which adv
  refine Accepts.relative rip o next _ ?_
  intro p
  obtain ⟨sa,hs⟩ := extra.segment d op.legacy which p
  refine Accepts.guard d _ _ ?_
  exact Accepts.memory d extra _ (Canonical.afterModRM (op.low d) adv) hs (.inl rfl) _ _
    (fun x => rclComputes (.inl rfl) x _) (fun x t => finishNext _ _ _)

theorem Accepts.RCR_GPR8_ONE (d : DecoderState inst i s) (rm : BitVec 3) :
    Accepts op k (Instructions.RCR_GPR8_ONE (BitVec.add ip 2#64) c rm) := by
  unfold Instructions.RCR_GPR8_ONE
  refine Accepts.byte d _ _ _ ?_
  refine Accepts.guard d _ _ ?_
  exact Accepts.register d _ (Canonical.next (op.low d) (k := 2) (by decide)) _ (rcrComputes (.inl rfl) _ _) _
    (fun v => .byte _ _ v) _ (fun t => finishNext _ _ _)

theorem Accepts.RCR_MEMb_ONE (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (rm : BitVec 3) (hm : mod ≠ 3) :
    Accepts op k (Instructions.RCR_MEMb_ONE (BitVec.add ip 2#64) c mod rm) := by
  unfold Instructions.RCR_MEMb_ONE
  refine Accepts.effective d (BitVec.add ip 2#64) mod rm hm _ ?_
  intro o sg next rip rsp l which adv
  refine Accepts.relative rip o next _ ?_
  intro p
  obtain ⟨sa,hs⟩ := extra.segment d op.legacy which p
  refine Accepts.guard d _ _ ?_
  exact Accepts.memory d extra _ (Canonical.afterModRM (op.low d) adv) hs (.inl rfl) _ _
    (fun x => rcrComputes (.inl rfl) x _) (fun x t => finishNext _ _ _)

theorem Accepts.ROL_GPR8_CL (d : DecoderState inst i s) (rm : BitVec 3) :
    Accepts op k (Instructions.ROL_GPR8_CL (BitVec.add ip 2#64) c rm) := by
  unfold Instructions.ROL_GPR8_CL
  refine Accepts.byte d _ _ _ ?_
  refine Accepts.cl _ ?_
  refine Accepts.guard d _ _ ?_
  exact Accepts.register d _ (Canonical.next (op.low d) (k := 2) (by decide)) _ (rolComputes (.inl rfl) _ _) _
    (fun v => .byte _ _ v) _ (fun t => finishNext _ _ _)

theorem Accepts.ROL_MEMb_CL (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (rm : BitVec 3) (hm : mod ≠ 3) :
    Accepts op k (Instructions.ROL_MEMb_CL (BitVec.add ip 2#64) c mod rm) := by
  unfold Instructions.ROL_MEMb_CL
  refine Accepts.effective d (BitVec.add ip 2#64) mod rm hm _ ?_
  intro o sg next rip rsp l which adv
  refine Accepts.cl _ ?_
  refine Accepts.relative rip o next _ ?_
  intro p
  obtain ⟨sa,hs⟩ := extra.segment d op.legacy which p
  refine Accepts.guard d _ _ ?_
  exact Accepts.memory d extra _ (Canonical.afterModRM (op.low d) adv) hs (.inl rfl) _ _
    (fun x => rolComputes (.inl rfl) x _) (fun x t => finishNext _ _ _)

theorem Accepts.ROR_GPR8_CL (d : DecoderState inst i s) (rm : BitVec 3) :
    Accepts op k (Instructions.ROR_GPR8_CL (BitVec.add ip 2#64) c rm) := by
  unfold Instructions.ROR_GPR8_CL
  refine Accepts.byte d _ _ _ ?_
  refine Accepts.cl _ ?_
  refine Accepts.guard d _ _ ?_
  exact Accepts.register d _ (Canonical.next (op.low d) (k := 2) (by decide)) _ (rorComputes (.inl rfl) _ _) _
    (fun v => .byte _ _ v) _ (fun t => finishNext _ _ _)

theorem Accepts.ROR_MEMb_CL (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (rm : BitVec 3) (hm : mod ≠ 3) :
    Accepts op k (Instructions.ROR_MEMb_CL (BitVec.add ip 2#64) c mod rm) := by
  unfold Instructions.ROR_MEMb_CL
  refine Accepts.effective d (BitVec.add ip 2#64) mod rm hm _ ?_
  intro o sg next rip rsp l which adv
  refine Accepts.cl _ ?_
  refine Accepts.relative rip o next _ ?_
  intro p
  obtain ⟨sa,hs⟩ := extra.segment d op.legacy which p
  refine Accepts.guard d _ _ ?_
  exact Accepts.memory d extra _ (Canonical.afterModRM (op.low d) adv) hs (.inl rfl) _ _
    (fun x => rorComputes (.inl rfl) x _) (fun x t => finishNext _ _ _)

theorem Accepts.RCL_GPR8_CL (d : DecoderState inst i s) (rm : BitVec 3) :
    Accepts op k (Instructions.RCL_GPR8_CL (BitVec.add ip 2#64) c rm) := by
  unfold Instructions.RCL_GPR8_CL
  refine Accepts.byte d _ _ _ ?_
  refine Accepts.cl _ ?_
  refine Accepts.guard d _ _ ?_
  exact Accepts.register d _ (Canonical.next (op.low d) (k := 2) (by decide)) _ (rclComputes (.inl rfl) _ _) _
    (fun v => .byte _ _ v) _ (fun t => finishNext _ _ _)

theorem Accepts.RCL_MEMb_CL (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (rm : BitVec 3) (hm : mod ≠ 3) :
    Accepts op k (Instructions.RCL_MEMb_CL (BitVec.add ip 2#64) c mod rm) := by
  unfold Instructions.RCL_MEMb_CL
  refine Accepts.effective d (BitVec.add ip 2#64) mod rm hm _ ?_
  intro o sg next rip rsp l which adv
  refine Accepts.cl _ ?_
  refine Accepts.relative rip o next _ ?_
  intro p
  obtain ⟨sa,hs⟩ := extra.segment d op.legacy which p
  refine Accepts.guard d _ _ ?_
  exact Accepts.memory d extra _ (Canonical.afterModRM (op.low d) adv) hs (.inl rfl) _ _
    (fun x => rclComputes (.inl rfl) x _) (fun x t => finishNext _ _ _)

theorem Accepts.RCR_GPR8_CL (d : DecoderState inst i s) (rm : BitVec 3) :
    Accepts op k (Instructions.RCR_GPR8_CL (BitVec.add ip 2#64) c rm) := by
  unfold Instructions.RCR_GPR8_CL
  refine Accepts.byte d _ _ _ ?_
  refine Accepts.cl _ ?_
  refine Accepts.guard d _ _ ?_
  exact Accepts.register d _ (Canonical.next (op.low d) (k := 2) (by decide)) _ (rcrComputes (.inl rfl) _ _) _
    (fun v => .byte _ _ v) _ (fun t => finishNext _ _ _)

theorem Accepts.RCR_MEMb_CL (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (rm : BitVec 3) (hm : mod ≠ 3) :
    Accepts op k (Instructions.RCR_MEMb_CL (BitVec.add ip 2#64) c mod rm) := by
  unfold Instructions.RCR_MEMb_CL
  refine Accepts.effective d (BitVec.add ip 2#64) mod rm hm _ ?_
  intro o sg next rip rsp l which adv
  refine Accepts.cl _ ?_
  refine Accepts.relative rip o next _ ?_
  intro p
  obtain ⟨sa,hs⟩ := extra.segment d op.legacy which p
  refine Accepts.guard d _ _ ?_
  exact Accepts.memory d extra _ (Canonical.afterModRM (op.low d) adv) hs (.inl rfl) _ _
    (fun x => rcrComputes (.inl rfl) x _) (fun x t => finishNext _ _ _)

end Kernel.Proofs.Direct.UserInstr.GroupTwo
