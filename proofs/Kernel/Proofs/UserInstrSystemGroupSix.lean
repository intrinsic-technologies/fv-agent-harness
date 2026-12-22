import Kernel.Proofs.UserInstrSystemGroupLslDecode
import Kernel.Proofs.UserInstrPrivilege
import X86Proofs.Step.Umip
import X86Proofs.Instructions.Str.Operation
import X86Proofs.Instructions.Sldt.Operation

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Statement
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

namespace Six

theorem getFix {t : BusCpu} (hv : t.VMX_Operation_Mode = .Outside_VMX_Operation)
    (hc : t.CPL = 3) : (get : Prefix.SM BusCpu).run t =
      (.ok {t with VMX_Operation_Mode := .Outside_VMX_Operation, CPL := 3},t) := by
  rw [← hv,← hc]
  rfl

theorem umip {t : BusCpu} (hc : t.CR4 = 0x620#64) :
    (CR4.UMIP : Prefix.SM Runtime.Bit).run t = (.ok 0,t) := by
  rw [cr4UMIP_run,hc]
  rfl

theorem checkLTR {c : Instruction_Context} {t : BusCpu} (lock : c.lock_prefix_present = false)
    (hm : (Current_Mode : Prefix.SM Execution_Mode).run t = (.ok .IA32e_Mode,t))
    (hv : t.VMX_Operation_Mode = .Outside_VMX_Operation) (hc : t.CPL = 3) :
    (Check_LTR c : Prefix.SM Unit).run t = (.error gp0,t) := by
  unfold Check_LTR
  simp only [lock,Bool.false_eq_true,↓reduceIte]
  refine (specM_bind_run _ _ (s := t) (t := t) (value := false) ?_).trans ?_
  · rw [specM_bind_run _ _ hm]
    rfl
  simp only [Bool.false_eq_true,↓reduceIte]
  spec_run_until [MonadState.get => getFix hv hc]
  all_goals rfl

theorem checkLTRLocked {c : Instruction_Context} {t : BusCpu} (lock : c.lock_prefix_present = true) :
    (Check_LTR c : Prefix.SM Unit).run t = (.error Prefix.ud,t) := by
  unfold Check_LTR
  rw [lock]
  rfl

theorem checkSTR {c : Instruction_Context} {t : BusCpu} (lock : c.lock_prefix_present = false)
    (hm : (Current_Mode : Prefix.SM Execution_Mode).run t = (.ok .IA32e_Mode,t))
    (hv : t.VMX_Operation_Mode = .Outside_VMX_Operation) (hc : t.CPL = 3)
    (hu : t.CR4 = 0x620#64) :
    (Check_STR c : Prefix.SM Unit).run t = (.ok (),t) := by
  unfold Check_STR
  simp only [lock,Bool.false_eq_true,↓reduceIte]
  refine (specM_bind_run _ _ (s := t) (t := t) (value := false) ?_).trans ?_
  · rw [specM_bind_run _ _ hm]
    rfl
  simp only [Bool.false_eq_true,↓reduceIte]
  spec_run_until [MonadState.get => getFix hv hc, CR4.UMIP => umip hu]
  all_goals rfl

theorem checkSTRLocked {c : Instruction_Context} {t : BusCpu} (lock : c.lock_prefix_present = true) :
    (Check_STR c : Prefix.SM Unit).run t = (.error Prefix.ud,t) := by
  unfold Check_STR
  rw [lock]
  rfl

end Six

variable [inst : Bindings] {i : Fin 16} {s : BusCpu} {c : Instruction_Context}
  {ip : Addr} {x : BitVec 8} {n j : Nat} {keep : Bool}

theorem Opcode.gp0At (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s) (k : Nat)
    (run : ∀ z, Prefix.Variant i s z →
      (decoder true ip c).run (afterFetches z n) = some (.error gp0,afterFetches z k)) :
    PathReplay i s :=
  (FullReplay.fault d.ready k ⟨GP_Exception,0,0⟩ (.inl rfl) fun z v => op.error v (run z v)).path

theorem Opcode.lldtRegister (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (gap : WordAt s.external.ram 0x1200018 0x00cf13000000ffff) (k : Nat) (rm : BitVec 3)
    (form : op.RunsForm k (Instructions.LLDT_GPR16 (BitVec.add ip 2#64) c rm)) : PathReplay i s := by
  have src : Selector.Source inst i s := ⟨d.hardware,d.ldtr,gap⟩
  have here (z : BusCpu) (v : Prefix.Variant i s z) (m : Nat) :
      Selector.Source inst i (afterFetches z m) :=
    (src.variant v).transfer rfl rfl
  have vm (z : BusCpu) (v : Prefix.Variant i s z) (m : Nat) :
      (afterFetches z m).VMX_Operation_Mode = .Outside_VMX_Operation := by
    obtain ⟨_,_,_,_,rfl⟩ := v
    exact d.vm
  cases lock : c.lock_prefix_present
  · refine op.gp0At d k ?_
    intro z v
    rw [form z v]
    apply congrArg some
    unfold Instructions.LLDT_GPR16
    rw [lock]
    spec_run_until [Read_GPR => readGPR_run _ _ _ (by decide) (by decide) (d.mode.after v k),
      Current_Mode => Selector.mode (here z v k).hw,
      MonadState.get => Six.getFix (vm z v k) (here z v k).hw.cpl]
    all_goals rfl
  · refine op.locked d k ?_
    intro z v
    rw [form z v]
    apply congrArg some
    unfold Instructions.LLDT_GPR16
    rw [lock]
    spec_run_until [Read_GPR => readGPR_run _ _ _ (by decide) (by decide) (d.mode.after v k)]
    all_goals rfl

theorem Opcode.ltrRegister (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (gap : WordAt s.external.ram 0x1200018 0x00cf13000000ffff) (k : Nat) (rm : BitVec 3)
    (form : op.RunsForm k (Instructions.LTR_GPR16 (BitVec.add ip 2#64) c rm)) : PathReplay i s := by
  have src : Selector.Source inst i s := ⟨d.hardware,d.ldtr,gap⟩
  have here (z : BusCpu) (v : Prefix.Variant i s z) (m : Nat) :
      Selector.Source inst i (afterFetches z m) :=
    (src.variant v).transfer rfl rfl
  have vm (z : BusCpu) (v : Prefix.Variant i s z) (m : Nat) :
      (afterFetches z m).VMX_Operation_Mode = .Outside_VMX_Operation := by
    obtain ⟨_,_,_,_,rfl⟩ := v
    exact d.vm
  cases lock : c.lock_prefix_present
  · refine op.gp0At d k ?_
    intro z v
    rw [form z v]
    apply congrArg some
    unfold Instructions.LTR_GPR16
    spec_bind_with (readGPR_run _ _ _ (by decide) (by decide) (d.mode.after v k))
    exact specM_bind_run_error _ _ (Six.checkLTR lock (Selector.mode (here z v k).hw) (vm z v k)
      (here z v k).hw.cpl)
  · refine op.locked d k ?_
    intro z v
    rw [form z v]
    apply congrArg some
    unfold Instructions.LTR_GPR16
    spec_bind_with (readGPR_run _ _ _ (by decide) (by decide) (d.mode.after v k))
    exact specM_bind_run_error _ _ (Six.checkLTRLocked lock)

theorem Opcode.lldtMemory (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (gap : WordAt s.external.ram 0x1200018 0x00cf13000000ffff) (k : Nat) (md : BitVec 2)
    (rm : BitVec 3) (hm : md ≠ 3)
    (form : op.RunsForm k (Instructions.LLDT_MEMw (BitVec.add ip 2#64) c md rm)) : PathReplay i s := by
  have src : Selector.Source inst i s := ⟨d.hardware,d.ldtr,gap⟩
  have here (z : BusCpu) (v : Prefix.Variant i s z) (m : Nat) :
      Selector.Source inst i (afterFetches z m) :=
    (src.variant v).transfer rfl rfl
  have vm (z : BusCpu) (v : Prefix.Variant i s z) (m : Nat) :
      (afterFetches z m).VMX_Operation_Mode = .Outside_VMX_Operation := by
    obtain ⟨_,_,_,_,rfl⟩ := v
    exact d.vm
  obtain ⟨out,l,fault,ok,run⟩ := d.address op.legacy k (BitVec.add ip 2#64) md rm 1 hm
  cases out with
  | error err =>
    refine op.fetchError d l (fault err rfl) ?_
    intro z v
    rw [form z v]
    unfold Instructions.LLDT_MEMw
    exact congrArg some (specM_bind_run_error _ _ (run z v))
  | ok args =>
    obtain ⟨off,seg,next,rip,rsp⟩ := args
    obtain ⟨p,rel⟩ := op.legacy.relative rip off next
    cases lock : c.lock_prefix_present
    · refine op.gp0At d l ?_
      intro z v
      rw [form z v]
      apply congrArg some
      unfold Instructions.LLDT_MEMw
      spec_bind_with (run z v)
      spec_bind_with (liftM_run_of_ok rel _)
      rw [lock]
      spec_run_until [Current_Mode => Selector.mode (here z v l).hw,
        MonadState.get => Six.getFix (vm z v l) (here z v l).hw.cpl]
      all_goals rfl
    · refine op.locked d l ?_
      intro z v
      rw [form z v]
      apply congrArg some
      unfold Instructions.LLDT_MEMw
      spec_bind_with (run z v)
      spec_bind_with (liftM_run_of_ok rel _)
      rw [lock]
      all_goals rfl

theorem Opcode.ltrMemory (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (gap : WordAt s.external.ram 0x1200018 0x00cf13000000ffff) (k : Nat) (md : BitVec 2)
    (rm : BitVec 3) (hm : md ≠ 3)
    (form : op.RunsForm k (Instructions.LTR_MEMw (BitVec.add ip 2#64) c md rm)) : PathReplay i s := by
  have src : Selector.Source inst i s := ⟨d.hardware,d.ldtr,gap⟩
  have here (z : BusCpu) (v : Prefix.Variant i s z) (m : Nat) :
      Selector.Source inst i (afterFetches z m) :=
    (src.variant v).transfer rfl rfl
  have vm (z : BusCpu) (v : Prefix.Variant i s z) (m : Nat) :
      (afterFetches z m).VMX_Operation_Mode = .Outside_VMX_Operation := by
    obtain ⟨_,_,_,_,rfl⟩ := v
    exact d.vm
  obtain ⟨out,l,fault,ok,run⟩ := d.address op.legacy k (BitVec.add ip 2#64) md rm 1 hm
  cases out with
  | error err =>
    refine op.fetchError d l (fault err rfl) ?_
    intro z v
    rw [form z v]
    unfold Instructions.LTR_MEMw
    exact congrArg some (specM_bind_run_error _ _ (run z v))
  | ok args =>
    obtain ⟨off,seg,next,rip,rsp⟩ := args
    obtain ⟨p,rel⟩ := op.legacy.relative rip off next
    cases lock : c.lock_prefix_present
    · refine op.gp0At d l ?_
      intro z v
      rw [form z v]
      apply congrArg some
      unfold Instructions.LTR_MEMw
      spec_bind_with (run z v)
      spec_bind_with (liftM_run_of_ok rel _)
      exact specM_bind_run_error _ _ (Six.checkLTR lock (Selector.mode (here z v l).hw) (vm z v l)
        (here z v l).hw.cpl)
    · refine op.locked d l ?_
      intro z v
      rw [form z v]
      apply congrArg some
      unfold Instructions.LTR_MEMw
      spec_bind_with (run z v)
      spec_bind_with (liftM_run_of_ok rel _)
      exact specM_bind_run_error _ _ (Six.checkLTRLocked lock)

theorem Opcode.sldtRegister (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (gap : WordAt s.external.ram 0x1200018 0x00cf13000000ffff) (k : Nat) (rm : BitVec 3)
    (form : op.RunsForm k (Instructions.SLDT_GPRv (BitVec.add ip 2#64) c rm)) : PathReplay i s := by
  have src : Selector.Source inst i s := ⟨d.hardware,d.ldtr,gap⟩
  have here (z : BusCpu) (v : Prefix.Variant i s z) (m : Nat) :
      Selector.Source inst i (afterFetches z m) :=
    (src.variant v).transfer rfl rfl
  have vm (z : BusCpu) (v : Prefix.Variant i s z) (m : Nat) :
      (afterFetches z m).VMX_Operation_Mode = .Outside_VMX_Operation := by
    obtain ⟨_,_,_,_,rfl⟩ := v
    exact d.vm
  have next : Canonical (BitVec.add ip 2#64) := Canonical.next (op.low d) (k := 2) (by decide)
  cases lock : c.lock_prefix_present
  · rcases op.legacy.operand with h | h | h
    · refine op.wrote d k _ next (.reg (Runtime.concatBits (leftSize := 2) (rightSize := 3)
        (Runtime.concatBits (leftSize := 1) (rightSize := 1) c.rex_b4 c.rex_b3) rm) : Operand 16) ⟨_,.inl rfl⟩
        (sldtSpec 16 s.LDTR.selector) ?_
      intro z v
      rw [form z v]
      apply congrArg some
      unfold Instructions.SLDT_GPRv
      rw [lock,h]
      spec_run_until [Current_Mode => Selector.mode (here z v k).hw,
        MonadState.get => Six.getFix (vm z v k) (here z v k).hw.cpl,
        CR4.UMIP => Six.umip (here z v k).hw.machine.cr4,
        Instructions.Operations.SLDT => sldt_operation _ 16 (by decide)]
      refine (writeGPR_run {afterFetches z k with Next_IP := BitVec.add ip 2#64} _ 16 (by decide) _
        ((d.mode.after v k).of_cs_lma_eq rfl rfl)).trans ?_
      obtain ⟨_,_,_,_,rfl⟩ := v
      rfl
    · refine op.wrote d k _ next (.reg (Runtime.concatBits (leftSize := 2) (rightSize := 3)
        (Runtime.concatBits (leftSize := 1) (rightSize := 1) c.rex_b4 c.rex_b3) rm) : Operand 32) ⟨_,.inl rfl⟩
        (sldtSpec 32 s.LDTR.selector) ?_
      intro z v
      rw [form z v]
      apply congrArg some
      unfold Instructions.SLDT_GPRv
      rw [lock,h]
      spec_run_until [Current_Mode => Selector.mode (here z v k).hw,
        MonadState.get => Six.getFix (vm z v k) (here z v k).hw.cpl,
        CR4.UMIP => Six.umip (here z v k).hw.machine.cr4,
        Instructions.Operations.SLDT => sldt_operation _ 32 (by decide)]
      refine (writeGPR_run {afterFetches z k with Next_IP := BitVec.add ip 2#64} _ 32 (by decide) _
        ((d.mode.after v k).of_cs_lma_eq rfl rfl)).trans ?_
      obtain ⟨_,_,_,_,rfl⟩ := v
      rfl
    · refine op.wrote d k _ next (.reg (Runtime.concatBits (leftSize := 2) (rightSize := 3)
        (Runtime.concatBits (leftSize := 1) (rightSize := 1) c.rex_b4 c.rex_b3) rm) : Operand 64) ⟨_,.inl rfl⟩
        (sldtSpec 64 s.LDTR.selector) ?_
      intro z v
      rw [form z v]
      apply congrArg some
      unfold Instructions.SLDT_GPRv
      rw [lock,h]
      spec_run_until [Current_Mode => Selector.mode (here z v k).hw,
        MonadState.get => Six.getFix (vm z v k) (here z v k).hw.cpl,
        CR4.UMIP => Six.umip (here z v k).hw.machine.cr4,
        Instructions.Operations.SLDT => sldt_operation _ 64 (by decide)]
      refine (writeGPR_run {afterFetches z k with Next_IP := BitVec.add ip 2#64} _ 64 (by decide) _
        ((d.mode.after v k).of_cs_lma_eq rfl rfl)).trans ?_
      obtain ⟨_,_,_,_,rfl⟩ := v
      rfl
  · refine op.locked d k ?_
    intro z v
    rw [form z v]
    apply congrArg some
    unfold Instructions.SLDT_GPRv
    rw [lock]
    all_goals rfl

theorem Opcode.strRegister (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (gap : WordAt s.external.ram 0x1200018 0x00cf13000000ffff) (k : Nat) (rm : BitVec 3)
    (form : op.RunsForm k (Instructions.STR_GPRv (BitVec.add ip 2#64) c rm)) : PathReplay i s := by
  have src : Selector.Source inst i s := ⟨d.hardware,d.ldtr,gap⟩
  have here (z : BusCpu) (v : Prefix.Variant i s z) (m : Nat) :
      Selector.Source inst i (afterFetches z m) :=
    (src.variant v).transfer rfl rfl
  have vm (z : BusCpu) (v : Prefix.Variant i s z) (m : Nat) :
      (afterFetches z m).VMX_Operation_Mode = .Outside_VMX_Operation := by
    obtain ⟨_,_,_,_,rfl⟩ := v
    exact d.vm
  have next : Canonical (BitVec.add ip 2#64) := Canonical.next (op.low d) (k := 2) (by decide)
  cases lock : c.lock_prefix_present
  · rcases op.legacy.operand with h | h | h
    · refine op.wrote d k _ next (.reg (Runtime.concatBits (leftSize := 2) (rightSize := 3)
        (Runtime.concatBits (leftSize := 1) (rightSize := 1) c.rex_b4 c.rex_b3) rm) : Operand 16) ⟨_,.inl rfl⟩
        (strSpec 16 s.TR.selector) ?_
      intro z v
      rw [form z v]
      apply congrArg some
      unfold Instructions.STR_GPRv
      rw [h]
      spec_run_until [Check_STR => Six.checkSTR lock (Selector.mode (here z v k).hw) (vm z v k)
          (here z v k).hw.cpl (here z v k).hw.machine.cr4,
        Instructions.Operations.STR => str_operation _ 16 (by decide)]
      refine (writeGPR_run {afterFetches z k with Next_IP := BitVec.add ip 2#64} _ 16 (by decide) _
        ((d.mode.after v k).of_cs_lma_eq rfl rfl)).trans ?_
      obtain ⟨_,_,_,_,rfl⟩ := v
      rfl
    · refine op.wrote d k _ next (.reg (Runtime.concatBits (leftSize := 2) (rightSize := 3)
        (Runtime.concatBits (leftSize := 1) (rightSize := 1) c.rex_b4 c.rex_b3) rm) : Operand 32) ⟨_,.inl rfl⟩
        (strSpec 32 s.TR.selector) ?_
      intro z v
      rw [form z v]
      apply congrArg some
      unfold Instructions.STR_GPRv
      rw [h]
      spec_run_until [Check_STR => Six.checkSTR lock (Selector.mode (here z v k).hw) (vm z v k)
          (here z v k).hw.cpl (here z v k).hw.machine.cr4,
        Instructions.Operations.STR => str_operation _ 32 (by decide)]
      refine (writeGPR_run {afterFetches z k with Next_IP := BitVec.add ip 2#64} _ 32 (by decide) _
        ((d.mode.after v k).of_cs_lma_eq rfl rfl)).trans ?_
      obtain ⟨_,_,_,_,rfl⟩ := v
      rfl
    · refine op.wrote d k _ next (.reg (Runtime.concatBits (leftSize := 2) (rightSize := 3)
        (Runtime.concatBits (leftSize := 1) (rightSize := 1) c.rex_b4 c.rex_b3) rm) : Operand 64) ⟨_,.inl rfl⟩
        (strSpec 64 s.TR.selector) ?_
      intro z v
      rw [form z v]
      apply congrArg some
      unfold Instructions.STR_GPRv
      rw [h]
      spec_run_until [Check_STR => Six.checkSTR lock (Selector.mode (here z v k).hw) (vm z v k)
          (here z v k).hw.cpl (here z v k).hw.machine.cr4,
        Instructions.Operations.STR => str_operation _ 64 (by decide)]
      refine (writeGPR_run {afterFetches z k with Next_IP := BitVec.add ip 2#64} _ 64 (by decide) _
        ((d.mode.after v k).of_cs_lma_eq rfl rfl)).trans ?_
      obtain ⟨_,_,_,_,rfl⟩ := v
      rfl
  · refine op.locked d k ?_
    intro z v
    rw [form z v]
    apply congrArg some
    unfold Instructions.STR_GPRv
    exact specM_bind_run_error _ _ (Six.checkSTRLocked lock)

end Kernel.Proofs.Direct.UserInstr
