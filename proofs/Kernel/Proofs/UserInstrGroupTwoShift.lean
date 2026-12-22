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

theorem Accepts.SHL_GPR8_IMMb_C0r4 (d : DecoderState inst i s) (rm : BitVec 3) :
    Accepts op k (Instructions.SHL_GPR8_IMMb_C0r4 (BitVec.add ip 2#64) c rm) := by
  unfold Instructions.SHL_GPR8_IMMb_C0r4
  refine Accepts.byte d _ _ _ ?_
  refine Accepts.read d _ _ (d.fetch (BitVec.add ip 2#64) 8 (.inl rfl)) ?_
  intro y l'
  refine Accepts.guard d _ _ ?_
  exact Accepts.register d _ (immRegCanonical (op.low d)) _ (shlComputes (.inl rfl) _ y) _
    (fun v => .byte _ _ v) _ (fun t => finishImm _ _ _)

theorem Accepts.SHL_MEMb_IMMb_C0r4 (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (rm : BitVec 3) (hm : mod ≠ 3) :
    Accepts op k (Instructions.SHL_MEMb_IMMb_C0r4 (BitVec.add ip 2#64) c mod rm) := by
  unfold Instructions.SHL_MEMb_IMMb_C0r4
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
    (fun x => shlComputes (.inl rfl) x y) (fun x t => finishImm _ _ _)

theorem Accepts.SHR_GPR8_IMMb (d : DecoderState inst i s) (rm : BitVec 3) :
    Accepts op k (Instructions.SHR_GPR8_IMMb (BitVec.add ip 2#64) c rm) := by
  unfold Instructions.SHR_GPR8_IMMb
  refine Accepts.byte d _ _ _ ?_
  refine Accepts.read d _ _ (d.fetch (BitVec.add ip 2#64) 8 (.inl rfl)) ?_
  intro y l'
  refine Accepts.guard d _ _ ?_
  exact Accepts.register d _ (immRegCanonical (op.low d)) _ (shrComputes (.inl rfl) _ y) _
    (fun v => .byte _ _ v) _ (fun t => finishImm _ _ _)

theorem Accepts.SHR_MEMb_IMMb (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (rm : BitVec 3) (hm : mod ≠ 3) :
    Accepts op k (Instructions.SHR_MEMb_IMMb (BitVec.add ip 2#64) c mod rm) := by
  unfold Instructions.SHR_MEMb_IMMb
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
    (fun x => shrComputes (.inl rfl) x y) (fun x t => finishImm _ _ _)

theorem Accepts.SHL_GPR8_IMMb_C0r6 (d : DecoderState inst i s) (rm : BitVec 3) :
    Accepts op k (Instructions.SHL_GPR8_IMMb_C0r6 (BitVec.add ip 2#64) c rm) := by
  unfold Instructions.SHL_GPR8_IMMb_C0r6
  refine Accepts.byte d _ _ _ ?_
  refine Accepts.read d _ _ (d.fetch (BitVec.add ip 2#64) 8 (.inl rfl)) ?_
  intro y l'
  refine Accepts.guard d _ _ ?_
  exact Accepts.register d _ (immRegCanonical (op.low d)) _ (shlComputes (.inl rfl) _ y) _
    (fun v => .byte _ _ v) _ (fun t => finishImm _ _ _)

theorem Accepts.SHL_MEMb_IMMb_C0r6 (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (rm : BitVec 3) (hm : mod ≠ 3) :
    Accepts op k (Instructions.SHL_MEMb_IMMb_C0r6 (BitVec.add ip 2#64) c mod rm) := by
  unfold Instructions.SHL_MEMb_IMMb_C0r6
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
    (fun x => shlComputes (.inl rfl) x y) (fun x t => finishImm _ _ _)

theorem Accepts.SAR_GPR8_IMMb (d : DecoderState inst i s) (rm : BitVec 3) :
    Accepts op k (Instructions.SAR_GPR8_IMMb (BitVec.add ip 2#64) c rm) := by
  unfold Instructions.SAR_GPR8_IMMb
  refine Accepts.byte d _ _ _ ?_
  refine Accepts.read d _ _ (d.fetch (BitVec.add ip 2#64) 8 (.inl rfl)) ?_
  intro y l'
  refine Accepts.guard d _ _ ?_
  exact Accepts.register d _ (immRegCanonical (op.low d)) _ (sarComputes (.inl rfl) _ y) _
    (fun v => .byte _ _ v) _ (fun t => finishImm _ _ _)

theorem Accepts.SAR_MEMb_IMMb (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (rm : BitVec 3) (hm : mod ≠ 3) :
    Accepts op k (Instructions.SAR_MEMb_IMMb (BitVec.add ip 2#64) c mod rm) := by
  unfold Instructions.SAR_MEMb_IMMb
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
    (fun x => sarComputes (.inl rfl) x y) (fun x t => finishImm _ _ _)

theorem Accepts.SHL_GPRv_IMMb_C1r4 (d : DecoderState inst i s) (rm : BitVec 3) :
    Accepts op k (Instructions.SHL_GPRv_IMMb_C1r4 (BitVec.add ip 2#64) c rm) := by
  unfold Instructions.SHL_GPRv_IMMb_C1r4
  refine Accepts.gpr d _ (.inr op.legacy.operand) _ ?_
  intro x l
  refine Accepts.read d _ _ (d.fetch (BitVec.add ip 2#64) 8 (.inl rfl)) ?_
  intro y l'
  refine Accepts.guard d _ _ ?_
  exact Accepts.register d _ (immRegCanonical (op.low d)) _ (shlComputes (.inr op.legacy.operand) x y) _
    (fun v => .wide _ (.inr op.legacy.operand) v) _ (fun t => finishImm _ _ _)

theorem Accepts.SHL_MEMv_IMMb_C1r4 (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (rm : BitVec 3) (hm : mod ≠ 3) :
    Accepts op k (Instructions.SHL_MEMv_IMMb_C1r4 (BitVec.add ip 2#64) c mod rm) := by
  unfold Instructions.SHL_MEMv_IMMb_C1r4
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
    (fun x => shlComputes (.inr op.legacy.operand) x y) (fun x t => finishImm _ _ _)

theorem Accepts.SHR_GPRv_IMMb (d : DecoderState inst i s) (rm : BitVec 3) :
    Accepts op k (Instructions.SHR_GPRv_IMMb (BitVec.add ip 2#64) c rm) := by
  unfold Instructions.SHR_GPRv_IMMb
  refine Accepts.gpr d _ (.inr op.legacy.operand) _ ?_
  intro x l
  refine Accepts.read d _ _ (d.fetch (BitVec.add ip 2#64) 8 (.inl rfl)) ?_
  intro y l'
  refine Accepts.guard d _ _ ?_
  exact Accepts.register d _ (immRegCanonical (op.low d)) _ (shrComputes (.inr op.legacy.operand) x y) _
    (fun v => .wide _ (.inr op.legacy.operand) v) _ (fun t => finishImm _ _ _)

theorem Accepts.SHR_MEMv_IMMb (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (rm : BitVec 3) (hm : mod ≠ 3) :
    Accepts op k (Instructions.SHR_MEMv_IMMb (BitVec.add ip 2#64) c mod rm) := by
  unfold Instructions.SHR_MEMv_IMMb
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
    (fun x => shrComputes (.inr op.legacy.operand) x y) (fun x t => finishImm _ _ _)

theorem Accepts.SHL_GPRv_IMMb_C1r6 (d : DecoderState inst i s) (rm : BitVec 3) :
    Accepts op k (Instructions.SHL_GPRv_IMMb_C1r6 (BitVec.add ip 2#64) c rm) := by
  unfold Instructions.SHL_GPRv_IMMb_C1r6
  refine Accepts.gpr d _ (.inr op.legacy.operand) _ ?_
  intro x l
  refine Accepts.read d _ _ (d.fetch (BitVec.add ip 2#64) 8 (.inl rfl)) ?_
  intro y l'
  refine Accepts.guard d _ _ ?_
  exact Accepts.register d _ (immRegCanonical (op.low d)) _ (shlComputes (.inr op.legacy.operand) x y) _
    (fun v => .wide _ (.inr op.legacy.operand) v) _ (fun t => finishImm _ _ _)

theorem Accepts.SHL_MEMv_IMMb_C1r6 (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (rm : BitVec 3) (hm : mod ≠ 3) :
    Accepts op k (Instructions.SHL_MEMv_IMMb_C1r6 (BitVec.add ip 2#64) c mod rm) := by
  unfold Instructions.SHL_MEMv_IMMb_C1r6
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
    (fun x => shlComputes (.inr op.legacy.operand) x y) (fun x t => finishImm _ _ _)

theorem Accepts.SAR_GPRv_IMMb (d : DecoderState inst i s) (rm : BitVec 3) :
    Accepts op k (Instructions.SAR_GPRv_IMMb (BitVec.add ip 2#64) c rm) := by
  unfold Instructions.SAR_GPRv_IMMb
  refine Accepts.gpr d _ (.inr op.legacy.operand) _ ?_
  intro x l
  refine Accepts.read d _ _ (d.fetch (BitVec.add ip 2#64) 8 (.inl rfl)) ?_
  intro y l'
  refine Accepts.guard d _ _ ?_
  exact Accepts.register d _ (immRegCanonical (op.low d)) _ (sarComputes (.inr op.legacy.operand) x y) _
    (fun v => .wide _ (.inr op.legacy.operand) v) _ (fun t => finishImm _ _ _)

theorem Accepts.SAR_MEMv_IMMb (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (rm : BitVec 3) (hm : mod ≠ 3) :
    Accepts op k (Instructions.SAR_MEMv_IMMb (BitVec.add ip 2#64) c mod rm) := by
  unfold Instructions.SAR_MEMv_IMMb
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
    (fun x => sarComputes (.inr op.legacy.operand) x y) (fun x t => finishImm _ _ _)

theorem Accepts.SHL_GPRv_ONE_D1r4 (d : DecoderState inst i s) (rm : BitVec 3) :
    Accepts op k (Instructions.SHL_GPRv_ONE_D1r4 (BitVec.add ip 2#64) c rm) := by
  unfold Instructions.SHL_GPRv_ONE_D1r4
  refine Accepts.gpr d _ (.inr op.legacy.operand) _ ?_
  intro x l
  refine Accepts.guard d _ _ ?_
  exact Accepts.register d _ (Canonical.next (op.low d) (k := 2) (by decide)) _ (shlComputes (.inr op.legacy.operand) x _) _
    (fun v => .wide _ (.inr op.legacy.operand) v) _ (fun t => finishNext _ _ _)

theorem Accepts.SHL_MEMv_ONE_D1r4 (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (rm : BitVec 3) (hm : mod ≠ 3) :
    Accepts op k (Instructions.SHL_MEMv_ONE_D1r4 (BitVec.add ip 2#64) c mod rm) := by
  unfold Instructions.SHL_MEMv_ONE_D1r4
  refine Accepts.effective d (BitVec.add ip 2#64) mod rm hm _ ?_
  intro o sg next rip rsp l which adv
  refine Accepts.relative rip o next _ ?_
  intro p
  obtain ⟨sa,hs⟩ := extra.segment d op.legacy which p
  refine Accepts.guard d _ _ ?_
  exact Accepts.memory d extra _ (Canonical.afterModRM (op.low d) adv) hs (.inr op.legacy.operand) _ _
    (fun x => shlComputes (.inr op.legacy.operand) x _) (fun x t => finishNext _ _ _)

theorem Accepts.SHR_GPRv_ONE (d : DecoderState inst i s) (rm : BitVec 3) :
    Accepts op k (Instructions.SHR_GPRv_ONE (BitVec.add ip 2#64) c rm) := by
  unfold Instructions.SHR_GPRv_ONE
  refine Accepts.gpr d _ (.inr op.legacy.operand) _ ?_
  intro x l
  refine Accepts.guard d _ _ ?_
  exact Accepts.register d _ (Canonical.next (op.low d) (k := 2) (by decide)) _ (shrComputes (.inr op.legacy.operand) x _) _
    (fun v => .wide _ (.inr op.legacy.operand) v) _ (fun t => finishNext _ _ _)

theorem Accepts.SHR_MEMv_ONE (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (rm : BitVec 3) (hm : mod ≠ 3) :
    Accepts op k (Instructions.SHR_MEMv_ONE (BitVec.add ip 2#64) c mod rm) := by
  unfold Instructions.SHR_MEMv_ONE
  refine Accepts.effective d (BitVec.add ip 2#64) mod rm hm _ ?_
  intro o sg next rip rsp l which adv
  refine Accepts.relative rip o next _ ?_
  intro p
  obtain ⟨sa,hs⟩ := extra.segment d op.legacy which p
  refine Accepts.guard d _ _ ?_
  exact Accepts.memory d extra _ (Canonical.afterModRM (op.low d) adv) hs (.inr op.legacy.operand) _ _
    (fun x => shrComputes (.inr op.legacy.operand) x _) (fun x t => finishNext _ _ _)

theorem Accepts.SHL_GPRv_ONE_D1r6 (d : DecoderState inst i s) (rm : BitVec 3) :
    Accepts op k (Instructions.SHL_GPRv_ONE_D1r6 (BitVec.add ip 2#64) c rm) := by
  unfold Instructions.SHL_GPRv_ONE_D1r6
  refine Accepts.gpr d _ (.inr op.legacy.operand) _ ?_
  intro x l
  refine Accepts.guard d _ _ ?_
  exact Accepts.register d _ (Canonical.next (op.low d) (k := 2) (by decide)) _ (shlComputes (.inr op.legacy.operand) x _) _
    (fun v => .wide _ (.inr op.legacy.operand) v) _ (fun t => finishNext _ _ _)

theorem Accepts.SHL_MEMv_ONE_D1r6 (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (rm : BitVec 3) (hm : mod ≠ 3) :
    Accepts op k (Instructions.SHL_MEMv_ONE_D1r6 (BitVec.add ip 2#64) c mod rm) := by
  unfold Instructions.SHL_MEMv_ONE_D1r6
  refine Accepts.effective d (BitVec.add ip 2#64) mod rm hm _ ?_
  intro o sg next rip rsp l which adv
  refine Accepts.relative rip o next _ ?_
  intro p
  obtain ⟨sa,hs⟩ := extra.segment d op.legacy which p
  refine Accepts.guard d _ _ ?_
  exact Accepts.memory d extra _ (Canonical.afterModRM (op.low d) adv) hs (.inr op.legacy.operand) _ _
    (fun x => shlComputes (.inr op.legacy.operand) x _) (fun x t => finishNext _ _ _)

theorem Accepts.SAR_GPRv_ONE (d : DecoderState inst i s) (rm : BitVec 3) :
    Accepts op k (Instructions.SAR_GPRv_ONE (BitVec.add ip 2#64) c rm) := by
  unfold Instructions.SAR_GPRv_ONE
  refine Accepts.gpr d _ (.inr op.legacy.operand) _ ?_
  intro x l
  refine Accepts.guard d _ _ ?_
  exact Accepts.register d _ (Canonical.next (op.low d) (k := 2) (by decide)) _ (sarComputes (.inr op.legacy.operand) x _) _
    (fun v => .wide _ (.inr op.legacy.operand) v) _ (fun t => finishNext _ _ _)

theorem Accepts.SAR_MEMv_ONE (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (rm : BitVec 3) (hm : mod ≠ 3) :
    Accepts op k (Instructions.SAR_MEMv_ONE (BitVec.add ip 2#64) c mod rm) := by
  unfold Instructions.SAR_MEMv_ONE
  refine Accepts.effective d (BitVec.add ip 2#64) mod rm hm _ ?_
  intro o sg next rip rsp l which adv
  refine Accepts.relative rip o next _ ?_
  intro p
  obtain ⟨sa,hs⟩ := extra.segment d op.legacy which p
  refine Accepts.guard d _ _ ?_
  exact Accepts.memory d extra _ (Canonical.afterModRM (op.low d) adv) hs (.inr op.legacy.operand) _ _
    (fun x => sarComputes (.inr op.legacy.operand) x _) (fun x t => finishNext _ _ _)

theorem Accepts.SHL_GPRv_CL_D3r4 (d : DecoderState inst i s) (rm : BitVec 3) :
    Accepts op k (Instructions.SHL_GPRv_CL_D3r4 (BitVec.add ip 2#64) c rm) := by
  unfold Instructions.SHL_GPRv_CL_D3r4
  refine Accepts.gpr d _ (.inr op.legacy.operand) _ ?_
  intro x l
  refine Accepts.cl _ ?_
  refine Accepts.guard d _ _ ?_
  exact Accepts.register d _ (Canonical.next (op.low d) (k := 2) (by decide)) _ (shlComputes (.inr op.legacy.operand) x _) _
    (fun v => .wide _ (.inr op.legacy.operand) v) _ (fun t => finishNext _ _ _)

theorem Accepts.SHL_MEMv_CL_D3r4 (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (rm : BitVec 3) (hm : mod ≠ 3) :
    Accepts op k (Instructions.SHL_MEMv_CL_D3r4 (BitVec.add ip 2#64) c mod rm) := by
  unfold Instructions.SHL_MEMv_CL_D3r4
  refine Accepts.effective d (BitVec.add ip 2#64) mod rm hm _ ?_
  intro o sg next rip rsp l which adv
  refine Accepts.cl _ ?_
  refine Accepts.relative rip o next _ ?_
  intro p
  obtain ⟨sa,hs⟩ := extra.segment d op.legacy which p
  refine Accepts.guard d _ _ ?_
  exact Accepts.memory d extra _ (Canonical.afterModRM (op.low d) adv) hs (.inr op.legacy.operand) _ _
    (fun x => shlComputes (.inr op.legacy.operand) x _) (fun x t => finishNext _ _ _)

theorem Accepts.SHR_GPRv_CL (d : DecoderState inst i s) (rm : BitVec 3) :
    Accepts op k (Instructions.SHR_GPRv_CL (BitVec.add ip 2#64) c rm) := by
  unfold Instructions.SHR_GPRv_CL
  refine Accepts.gpr d _ (.inr op.legacy.operand) _ ?_
  intro x l
  refine Accepts.cl _ ?_
  refine Accepts.guard d _ _ ?_
  exact Accepts.register d _ (Canonical.next (op.low d) (k := 2) (by decide)) _ (shrComputes (.inr op.legacy.operand) x _) _
    (fun v => .wide _ (.inr op.legacy.operand) v) _ (fun t => finishNext _ _ _)

theorem Accepts.SHR_MEMv_CL (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (rm : BitVec 3) (hm : mod ≠ 3) :
    Accepts op k (Instructions.SHR_MEMv_CL (BitVec.add ip 2#64) c mod rm) := by
  unfold Instructions.SHR_MEMv_CL
  refine Accepts.effective d (BitVec.add ip 2#64) mod rm hm _ ?_
  intro o sg next rip rsp l which adv
  refine Accepts.cl _ ?_
  refine Accepts.relative rip o next _ ?_
  intro p
  obtain ⟨sa,hs⟩ := extra.segment d op.legacy which p
  refine Accepts.guard d _ _ ?_
  exact Accepts.memory d extra _ (Canonical.afterModRM (op.low d) adv) hs (.inr op.legacy.operand) _ _
    (fun x => shrComputes (.inr op.legacy.operand) x _) (fun x t => finishNext _ _ _)

theorem Accepts.SHL_GPRv_CL_D3r6 (d : DecoderState inst i s) (rm : BitVec 3) :
    Accepts op k (Instructions.SHL_GPRv_CL_D3r6 (BitVec.add ip 2#64) c rm) := by
  unfold Instructions.SHL_GPRv_CL_D3r6
  refine Accepts.gpr d _ (.inr op.legacy.operand) _ ?_
  intro x l
  refine Accepts.cl _ ?_
  refine Accepts.guard d _ _ ?_
  exact Accepts.register d _ (Canonical.next (op.low d) (k := 2) (by decide)) _ (shlComputes (.inr op.legacy.operand) x _) _
    (fun v => .wide _ (.inr op.legacy.operand) v) _ (fun t => finishNext _ _ _)

theorem Accepts.SHL_MEMv_CL_D3r6 (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (rm : BitVec 3) (hm : mod ≠ 3) :
    Accepts op k (Instructions.SHL_MEMv_CL_D3r6 (BitVec.add ip 2#64) c mod rm) := by
  unfold Instructions.SHL_MEMv_CL_D3r6
  refine Accepts.effective d (BitVec.add ip 2#64) mod rm hm _ ?_
  intro o sg next rip rsp l which adv
  refine Accepts.cl _ ?_
  refine Accepts.relative rip o next _ ?_
  intro p
  obtain ⟨sa,hs⟩ := extra.segment d op.legacy which p
  refine Accepts.guard d _ _ ?_
  exact Accepts.memory d extra _ (Canonical.afterModRM (op.low d) adv) hs (.inr op.legacy.operand) _ _
    (fun x => shlComputes (.inr op.legacy.operand) x _) (fun x t => finishNext _ _ _)

theorem Accepts.SAR_GPRv_CL (d : DecoderState inst i s) (rm : BitVec 3) :
    Accepts op k (Instructions.SAR_GPRv_CL (BitVec.add ip 2#64) c rm) := by
  unfold Instructions.SAR_GPRv_CL
  refine Accepts.gpr d _ (.inr op.legacy.operand) _ ?_
  intro x l
  refine Accepts.cl _ ?_
  refine Accepts.guard d _ _ ?_
  exact Accepts.register d _ (Canonical.next (op.low d) (k := 2) (by decide)) _ (sarComputes (.inr op.legacy.operand) x _) _
    (fun v => .wide _ (.inr op.legacy.operand) v) _ (fun t => finishNext _ _ _)

theorem Accepts.SAR_MEMv_CL (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (rm : BitVec 3) (hm : mod ≠ 3) :
    Accepts op k (Instructions.SAR_MEMv_CL (BitVec.add ip 2#64) c mod rm) := by
  unfold Instructions.SAR_MEMv_CL
  refine Accepts.effective d (BitVec.add ip 2#64) mod rm hm _ ?_
  intro o sg next rip rsp l which adv
  refine Accepts.cl _ ?_
  refine Accepts.relative rip o next _ ?_
  intro p
  obtain ⟨sa,hs⟩ := extra.segment d op.legacy which p
  refine Accepts.guard d _ _ ?_
  exact Accepts.memory d extra _ (Canonical.afterModRM (op.low d) adv) hs (.inr op.legacy.operand) _ _
    (fun x => sarComputes (.inr op.legacy.operand) x _) (fun x t => finishNext _ _ _)

theorem Accepts.SHL_GPR8_ONE_D0r4 (d : DecoderState inst i s) (rm : BitVec 3) :
    Accepts op k (Instructions.SHL_GPR8_ONE_D0r4 (BitVec.add ip 2#64) c rm) := by
  unfold Instructions.SHL_GPR8_ONE_D0r4
  refine Accepts.byte d _ _ _ ?_
  refine Accepts.guard d _ _ ?_
  exact Accepts.register d _ (Canonical.next (op.low d) (k := 2) (by decide)) _ (shlComputes (.inl rfl) _ _) _
    (fun v => .byte _ _ v) _ (fun t => finishNext _ _ _)

theorem Accepts.SHL_MEMb_ONE_D0r4 (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (rm : BitVec 3) (hm : mod ≠ 3) :
    Accepts op k (Instructions.SHL_MEMb_ONE_D0r4 (BitVec.add ip 2#64) c mod rm) := by
  unfold Instructions.SHL_MEMb_ONE_D0r4
  refine Accepts.effective d (BitVec.add ip 2#64) mod rm hm _ ?_
  intro o sg next rip rsp l which adv
  refine Accepts.relative rip o next _ ?_
  intro p
  obtain ⟨sa,hs⟩ := extra.segment d op.legacy which p
  refine Accepts.guard d _ _ ?_
  exact Accepts.memory d extra _ (Canonical.afterModRM (op.low d) adv) hs (.inl rfl) _ _
    (fun x => shlComputes (.inl rfl) x _) (fun x t => finishNext _ _ _)

theorem Accepts.SHR_GPR8_ONE (d : DecoderState inst i s) (rm : BitVec 3) :
    Accepts op k (Instructions.SHR_GPR8_ONE (BitVec.add ip 2#64) c rm) := by
  unfold Instructions.SHR_GPR8_ONE
  refine Accepts.byte d _ _ _ ?_
  refine Accepts.guard d _ _ ?_
  exact Accepts.register d _ (Canonical.next (op.low d) (k := 2) (by decide)) _ (shrComputes (.inl rfl) _ _) _
    (fun v => .byte _ _ v) _ (fun t => finishNext _ _ _)

theorem Accepts.SHR_MEMb_ONE (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (rm : BitVec 3) (hm : mod ≠ 3) :
    Accepts op k (Instructions.SHR_MEMb_ONE (BitVec.add ip 2#64) c mod rm) := by
  unfold Instructions.SHR_MEMb_ONE
  refine Accepts.effective d (BitVec.add ip 2#64) mod rm hm _ ?_
  intro o sg next rip rsp l which adv
  refine Accepts.relative rip o next _ ?_
  intro p
  obtain ⟨sa,hs⟩ := extra.segment d op.legacy which p
  refine Accepts.guard d _ _ ?_
  exact Accepts.memory d extra _ (Canonical.afterModRM (op.low d) adv) hs (.inl rfl) _ _
    (fun x => shrComputes (.inl rfl) x _) (fun x t => finishNext _ _ _)

theorem Accepts.SHL_GPR8_ONE_D0r6 (d : DecoderState inst i s) (rm : BitVec 3) :
    Accepts op k (Instructions.SHL_GPR8_ONE_D0r6 (BitVec.add ip 2#64) c rm) := by
  unfold Instructions.SHL_GPR8_ONE_D0r6
  refine Accepts.byte d _ _ _ ?_
  refine Accepts.guard d _ _ ?_
  exact Accepts.register d _ (Canonical.next (op.low d) (k := 2) (by decide)) _ (shlComputes (.inl rfl) _ _) _
    (fun v => .byte _ _ v) _ (fun t => finishNext _ _ _)

theorem Accepts.SHL_MEMb_ONE_D0r6 (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (rm : BitVec 3) (hm : mod ≠ 3) :
    Accepts op k (Instructions.SHL_MEMb_ONE_D0r6 (BitVec.add ip 2#64) c mod rm) := by
  unfold Instructions.SHL_MEMb_ONE_D0r6
  refine Accepts.effective d (BitVec.add ip 2#64) mod rm hm _ ?_
  intro o sg next rip rsp l which adv
  refine Accepts.relative rip o next _ ?_
  intro p
  obtain ⟨sa,hs⟩ := extra.segment d op.legacy which p
  refine Accepts.guard d _ _ ?_
  exact Accepts.memory d extra _ (Canonical.afterModRM (op.low d) adv) hs (.inl rfl) _ _
    (fun x => shlComputes (.inl rfl) x _) (fun x t => finishNext _ _ _)

theorem Accepts.SAR_GPR8_ONE (d : DecoderState inst i s) (rm : BitVec 3) :
    Accepts op k (Instructions.SAR_GPR8_ONE (BitVec.add ip 2#64) c rm) := by
  unfold Instructions.SAR_GPR8_ONE
  refine Accepts.byte d _ _ _ ?_
  refine Accepts.guard d _ _ ?_
  exact Accepts.register d _ (Canonical.next (op.low d) (k := 2) (by decide)) _ (sarComputes (.inl rfl) _ _) _
    (fun v => .byte _ _ v) _ (fun t => finishNext _ _ _)

theorem Accepts.SAR_MEMb_ONE (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (rm : BitVec 3) (hm : mod ≠ 3) :
    Accepts op k (Instructions.SAR_MEMb_ONE (BitVec.add ip 2#64) c mod rm) := by
  unfold Instructions.SAR_MEMb_ONE
  refine Accepts.effective d (BitVec.add ip 2#64) mod rm hm _ ?_
  intro o sg next rip rsp l which adv
  refine Accepts.relative rip o next _ ?_
  intro p
  obtain ⟨sa,hs⟩ := extra.segment d op.legacy which p
  refine Accepts.guard d _ _ ?_
  exact Accepts.memory d extra _ (Canonical.afterModRM (op.low d) adv) hs (.inl rfl) _ _
    (fun x => sarComputes (.inl rfl) x _) (fun x t => finishNext _ _ _)

theorem Accepts.SHL_GPR8_CL_D2r4 (d : DecoderState inst i s) (rm : BitVec 3) :
    Accepts op k (Instructions.SHL_GPR8_CL_D2r4 (BitVec.add ip 2#64) c rm) := by
  unfold Instructions.SHL_GPR8_CL_D2r4
  refine Accepts.byte d _ _ _ ?_
  refine Accepts.cl _ ?_
  refine Accepts.guard d _ _ ?_
  exact Accepts.register d _ (Canonical.next (op.low d) (k := 2) (by decide)) _ (shlComputes (.inl rfl) _ _) _
    (fun v => .byte _ _ v) _ (fun t => finishNext _ _ _)

theorem Accepts.SHL_MEMb_CL_D2r4 (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (rm : BitVec 3) (hm : mod ≠ 3) :
    Accepts op k (Instructions.SHL_MEMb_CL_D2r4 (BitVec.add ip 2#64) c mod rm) := by
  unfold Instructions.SHL_MEMb_CL_D2r4
  refine Accepts.effective d (BitVec.add ip 2#64) mod rm hm _ ?_
  intro o sg next rip rsp l which adv
  refine Accepts.cl _ ?_
  refine Accepts.relative rip o next _ ?_
  intro p
  obtain ⟨sa,hs⟩ := extra.segment d op.legacy which p
  refine Accepts.guard d _ _ ?_
  exact Accepts.memory d extra _ (Canonical.afterModRM (op.low d) adv) hs (.inl rfl) _ _
    (fun x => shlComputes (.inl rfl) x _) (fun x t => finishNext _ _ _)

theorem Accepts.SHR_GPR8_CL (d : DecoderState inst i s) (rm : BitVec 3) :
    Accepts op k (Instructions.SHR_GPR8_CL (BitVec.add ip 2#64) c rm) := by
  unfold Instructions.SHR_GPR8_CL
  refine Accepts.byte d _ _ _ ?_
  refine Accepts.cl _ ?_
  refine Accepts.guard d _ _ ?_
  exact Accepts.register d _ (Canonical.next (op.low d) (k := 2) (by decide)) _ (shrComputes (.inl rfl) _ _) _
    (fun v => .byte _ _ v) _ (fun t => finishNext _ _ _)

theorem Accepts.SHR_MEMb_CL (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (rm : BitVec 3) (hm : mod ≠ 3) :
    Accepts op k (Instructions.SHR_MEMb_CL (BitVec.add ip 2#64) c mod rm) := by
  unfold Instructions.SHR_MEMb_CL
  refine Accepts.effective d (BitVec.add ip 2#64) mod rm hm _ ?_
  intro o sg next rip rsp l which adv
  refine Accepts.cl _ ?_
  refine Accepts.relative rip o next _ ?_
  intro p
  obtain ⟨sa,hs⟩ := extra.segment d op.legacy which p
  refine Accepts.guard d _ _ ?_
  exact Accepts.memory d extra _ (Canonical.afterModRM (op.low d) adv) hs (.inl rfl) _ _
    (fun x => shrComputes (.inl rfl) x _) (fun x t => finishNext _ _ _)

theorem Accepts.SHL_GPR8_CL_D2r6 (d : DecoderState inst i s) (rm : BitVec 3) :
    Accepts op k (Instructions.SHL_GPR8_CL_D2r6 (BitVec.add ip 2#64) c rm) := by
  unfold Instructions.SHL_GPR8_CL_D2r6
  refine Accepts.byte d _ _ _ ?_
  refine Accepts.cl _ ?_
  refine Accepts.guard d _ _ ?_
  exact Accepts.register d _ (Canonical.next (op.low d) (k := 2) (by decide)) _ (shlComputes (.inl rfl) _ _) _
    (fun v => .byte _ _ v) _ (fun t => finishNext _ _ _)

theorem Accepts.SHL_MEMb_CL_D2r6 (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (rm : BitVec 3) (hm : mod ≠ 3) :
    Accepts op k (Instructions.SHL_MEMb_CL_D2r6 (BitVec.add ip 2#64) c mod rm) := by
  unfold Instructions.SHL_MEMb_CL_D2r6
  refine Accepts.effective d (BitVec.add ip 2#64) mod rm hm _ ?_
  intro o sg next rip rsp l which adv
  refine Accepts.cl _ ?_
  refine Accepts.relative rip o next _ ?_
  intro p
  obtain ⟨sa,hs⟩ := extra.segment d op.legacy which p
  refine Accepts.guard d _ _ ?_
  exact Accepts.memory d extra _ (Canonical.afterModRM (op.low d) adv) hs (.inl rfl) _ _
    (fun x => shlComputes (.inl rfl) x _) (fun x t => finishNext _ _ _)

theorem Accepts.SAR_GPR8_CL (d : DecoderState inst i s) (rm : BitVec 3) :
    Accepts op k (Instructions.SAR_GPR8_CL (BitVec.add ip 2#64) c rm) := by
  unfold Instructions.SAR_GPR8_CL
  refine Accepts.byte d _ _ _ ?_
  refine Accepts.cl _ ?_
  refine Accepts.guard d _ _ ?_
  exact Accepts.register d _ (Canonical.next (op.low d) (k := 2) (by decide)) _ (sarComputes (.inl rfl) _ _) _
    (fun v => .byte _ _ v) _ (fun t => finishNext _ _ _)

theorem Accepts.SAR_MEMb_CL (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (rm : BitVec 3) (hm : mod ≠ 3) :
    Accepts op k (Instructions.SAR_MEMb_CL (BitVec.add ip 2#64) c mod rm) := by
  unfold Instructions.SAR_MEMb_CL
  refine Accepts.effective d (BitVec.add ip 2#64) mod rm hm _ ?_
  intro o sg next rip rsp l which adv
  refine Accepts.cl _ ?_
  refine Accepts.relative rip o next _ ?_
  intro p
  obtain ⟨sa,hs⟩ := extra.segment d op.legacy which p
  refine Accepts.guard d _ _ ?_
  exact Accepts.memory d extra _ (Canonical.afterModRM (op.low d) adv) hs (.inl rfl) _ _
    (fun x => sarComputes (.inl rfl) x _) (fun x t => finishNext _ _ _)

end Kernel.Proofs.Direct.UserInstr.GroupTwo
