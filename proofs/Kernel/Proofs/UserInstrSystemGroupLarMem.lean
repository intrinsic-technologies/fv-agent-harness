import Kernel.Proofs.UserInstrSystemGroupLarForm
import Kernel.Proofs.UserInstrHint

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Statement
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

namespace Lar

theorem failedHere (b : Branch.Before) (w : Int) (z s : BusCpu) (hf : z.RFLAGS = s.RFLAGS)
    (hr : z.RIP = s.RIP) (hb : z.Branch_Taken = s.Branch_Taken) (hg : z.GPR = s.GPR) :
    failed (b.start z) w =
      Regs.apply ⟨Runtime.setSlice s.RFLAGS 6 1 0,b.endIP,s.RIP,s.Branch_Taken,s.GPR⟩
        ((MemEffect.mk (b.oracle.take w.toNat).2 b.events []).apply z) := by
  rw [← hf,← hr,← hb,← hg]
  rfl

end Lar

variable [inst : Bindings] {i : Fin 16} {s : BusCpu} {c : Instruction_Context}
  {ip : Addr} {x : BitVec 8} {n j : Nat} {keep : Bool}

private theorem memNull (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (gap : WordAt s.external.ram 0x1200018 0x00cf13000000ffff) (k l : Nat) (md : BitVec 2)
    (reg rm : BitVec 3)
    (form : op.RunsForm k (Instructions.LAR_GPRv_MEMw (BitVec.add ip 2#64) c md reg rm))
    (lock : c.lock_prefix_present = false) {off next p : Addr} {seg : Segment} {rip rsp : Bool}
    (ea : ∀ z, Prefix.Variant i s z →
      (Effective_Address c.address_size c md rm 1 (BitVec.add ip 2#64)).run (afterFetches z k) =
        (.ok (off,seg,next,rip,rsp),afterFetches z l))
    (rel : Handle_RIP_Relative_Address c.address_size rip off next = .ok p)
    (can : Canonical next) (val : BitVec 16)
    (good : ∀ z, Prefix.Variant i s z →
      (Logical_Mem_Read seg p 16 .Memory_Read .Normal_Alignment false).run (afterFetches z l) =
        (.ok val,dataAccess (afterFetches z l) "load"))
    (hn : Is_Null_Segment_Selector ((val : Runtime.Bits 16)[0 +: 16]) = .ok true) :
    PathReplay i s := by
  have src : Selector.Source inst i s := ⟨d.hardware,d.ldtr,gap⟩
  have hw := op.legacy.operand
  have here (z : BusCpu) (hz : Prefix.Variant i s z) : Selector.Source inst i (afterFetches z l) :=
    (src.variant hz).transfer rfl rfl
  have srcAt (z : BusCpu) (hz : Prefix.Variant i s z) :
      Selector.Source inst i {dataAccess (afterFetches z l) "load" with Next_IP := next} :=
    (((here z hz).transfer rfl rfl : Selector.Source inst i (dataAccess (afterFetches z l) "load"))).transfer
      rfl rfl
  let b : Branch.Before := ⟨next,(dataAccess (afterFetches s l) "load").oracle,["load"]⟩
  have stay (z : BusCpu) (hz : Prefix.Variant i s z) : {dataAccess (afterFetches z l) "load" with Next_IP := next} = b.start z := by
    obtain ⟨_,_,_,_,rfl⟩ := hz
    rfl
  have same (z : BusCpu) (hz : Prefix.Variant i s z) :
      z.RFLAGS = s.RFLAGS ∧ z.Branch_Taken = s.Branch_Taken ∧ z.GPR = s.GPR := by
    obtain ⟨_,_,_,_,rfl⟩ := hz
    exact ⟨rfl,rfl,rfl⟩
  refine op.zeroFlag d b.endIP can (b.oracle.take c.operand_size.toNat).2 b.events 0 s.GPR ?_
  intro z hz
  rw [form z hz]
  apply congrArg some
  obtain ⟨_,hr⟩ := Lar.null (t := {dataAccess (afterFetches z l) "load" with Next_IP := next}) hw (.inr rfl) (val : Runtime.Bits 16) hn
  unfold Instructions.LAR_GPRv_MEMw
  spec_bind_with (ea z hz)
  spec_bind_with (liftM_run_of_ok rel _)
  rw [lock]
  spec_run [Current_Mode => Selector.mode (here z hz).hw, Logical_Mem_Read => good z hz,
    Instructions.Operations.LAR => hr]
  refine congrArg (Prod.mk _) ?_
  refine (congrArg (fun t => Lar.failed t c.operand_size) (stay z hz)).trans ?_
  obtain ⟨hf,hb,hg⟩ := same z hz
  exact Lar.failedHere b c.operand_size z s hf hz.rip hb hg

private theorem memLdt (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (gap : WordAt s.external.ram 0x1200018 0x00cf13000000ffff) (k l : Nat) (md : BitVec 2)
    (reg rm : BitVec 3)
    (form : op.RunsForm k (Instructions.LAR_GPRv_MEMw (BitVec.add ip 2#64) c md reg rm))
    (lock : c.lock_prefix_present = false) {off next p : Addr} {seg : Segment} {rip rsp : Bool}
    (ea : ∀ z, Prefix.Variant i s z →
      (Effective_Address c.address_size c md rm 1 (BitVec.add ip 2#64)).run (afterFetches z k) =
        (.ok (off,seg,next,rip,rsp),afterFetches z l))
    (rel : Handle_RIP_Relative_Address c.address_size rip off next = .ok p)
    (can : Canonical next) (val : BitVec 16)
    (good : ∀ z, Prefix.Variant i s z →
      (Logical_Mem_Read seg p 16 .Memory_Read .Normal_Alignment false).run (afterFetches z l) =
        (.ok val,dataAccess (afterFetches z l) "load"))
    (hn : Is_Null_Segment_Selector ((val : Runtime.Bits 16)[0 +: 16]) = .ok false)
    (hl : Is_Local_Segment_Selector ((val : Runtime.Bits 16)[0 +: 16]) = .ok true) :
    PathReplay i s := by
  have src : Selector.Source inst i s := ⟨d.hardware,d.ldtr,gap⟩
  have hw := op.legacy.operand
  have here (z : BusCpu) (hz : Prefix.Variant i s z) : Selector.Source inst i (afterFetches z l) :=
    (src.variant hz).transfer rfl rfl
  have srcAt (z : BusCpu) (hz : Prefix.Variant i s z) :
      Selector.Source inst i {dataAccess (afterFetches z l) "load" with Next_IP := next} :=
    (((here z hz).transfer rfl rfl : Selector.Source inst i (dataAccess (afterFetches z l) "load"))).transfer
      rfl rfl
  let b : Branch.Before := ⟨next,(dataAccess (afterFetches s l) "load").oracle,["load"]⟩
  have stay (z : BusCpu) (hz : Prefix.Variant i s z) : {dataAccess (afterFetches z l) "load" with Next_IP := next} = b.start z := by
    obtain ⟨_,_,_,_,rfl⟩ := hz
    rfl
  have same (z : BusCpu) (hz : Prefix.Variant i s z) :
      z.RFLAGS = s.RFLAGS ∧ z.Branch_Taken = s.Branch_Taken ∧ z.GPR = s.GPR := by
    obtain ⟨_,_,_,_,rfl⟩ := hz
    exact ⟨rfl,rfl,rfl⟩
  refine op.zeroFlag d b.endIP can (b.oracle.take c.operand_size.toNat).2 b.events 0 s.GPR ?_
  intro z hz
  rw [form z hz]
  apply congrArg some
  obtain ⟨_,hr⟩ := Lar.ldt hw (.inr rfl) (val : Runtime.Bits 16) (srcAt z hz) hn hl
  unfold Instructions.LAR_GPRv_MEMw
  spec_bind_with (ea z hz)
  spec_bind_with (liftM_run_of_ok rel _)
  rw [lock]
  spec_run [Current_Mode => Selector.mode (here z hz).hw, Logical_Mem_Read => good z hz,
    Instructions.Operations.LAR => hr]
  refine congrArg (Prod.mk _) ?_
  refine (congrArg (fun t => Lar.failed t c.operand_size) (stay z hz)).trans ?_
  obtain ⟨hf,hb,hg⟩ := same z hz
  exact Lar.failedHere b c.operand_size z s hf hz.rip hb hg

private theorem memOutside (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (gap : WordAt s.external.ram 0x1200018 0x00cf13000000ffff) (k l : Nat) (md : BitVec 2)
    (reg rm : BitVec 3)
    (form : op.RunsForm k (Instructions.LAR_GPRv_MEMw (BitVec.add ip 2#64) c md reg rm))
    (lock : c.lock_prefix_present = false) {off next p : Addr} {seg : Segment} {rip rsp : Bool}
    (ea : ∀ z, Prefix.Variant i s z →
      (Effective_Address c.address_size c md rm 1 (BitVec.add ip 2#64)).run (afterFetches z k) =
        (.ok (off,seg,next,rip,rsp),afterFetches z l))
    (rel : Handle_RIP_Relative_Address c.address_size rip off next = .ok p)
    (can : Canonical next) (val : BitVec 16)
    (good : ∀ z, Prefix.Variant i s z →
      (Logical_Mem_Read seg p 16 .Memory_Read .Normal_Alignment false).run (afterFetches z l) =
        (.ok val,dataAccess (afterFetches z l) "load"))
    (hn : Is_Null_Segment_Selector ((val : Runtime.Bits 16)[0 +: 16]) = .ok false)
    (hl : Is_Local_Segment_Selector ((val : Runtime.Bits 16)[0 +: 16]) = .ok false)
    (out : ¬ DescriptorRead.descriptorOffset ((val : Runtime.Bits 16)[0 +: 16]) + 8 ≤ 64) :
    PathReplay i s := by
  have src : Selector.Source inst i s := ⟨d.hardware,d.ldtr,gap⟩
  have hw := op.legacy.operand
  have here (z : BusCpu) (hz : Prefix.Variant i s z) : Selector.Source inst i (afterFetches z l) :=
    (src.variant hz).transfer rfl rfl
  have srcAt (z : BusCpu) (hz : Prefix.Variant i s z) :
      Selector.Source inst i {dataAccess (afterFetches z l) "load" with Next_IP := next} :=
    (((here z hz).transfer rfl rfl : Selector.Source inst i (dataAccess (afterFetches z l) "load"))).transfer
      rfl rfl
  let b : Branch.Before := ⟨next,(dataAccess (afterFetches s l) "load").oracle,["load"]⟩
  have stay (z : BusCpu) (hz : Prefix.Variant i s z) : {dataAccess (afterFetches z l) "load" with Next_IP := next} = b.start z := by
    obtain ⟨_,_,_,_,rfl⟩ := hz
    rfl
  have same (z : BusCpu) (hz : Prefix.Variant i s z) :
      z.RFLAGS = s.RFLAGS ∧ z.Branch_Taken = s.Branch_Taken ∧ z.GPR = s.GPR := by
    obtain ⟨_,_,_,_,rfl⟩ := hz
    exact ⟨rfl,rfl,rfl⟩
  refine op.zeroFlag d b.endIP can (b.oracle.take c.operand_size.toNat).2 b.events 0 s.GPR ?_
  intro z hz
  rw [form z hz]
  apply congrArg some
  obtain ⟨_,hr⟩ := Lar.outside hw (.inr rfl) (val : Runtime.Bits 16) (srcAt z hz) hn hl out
  unfold Instructions.LAR_GPRv_MEMw
  spec_bind_with (ea z hz)
  spec_bind_with (liftM_run_of_ok rel _)
  rw [lock]
  spec_run [Current_Mode => Selector.mode (here z hz).hw, Logical_Mem_Read => good z hz,
    Instructions.Operations.LAR => hr]
  refine congrArg (Prod.mk _) ?_
  refine (congrArg (fun t => Lar.failed t c.operand_size) (stay z hz)).trans ?_
  obtain ⟨hf,hb,hg⟩ := same z hz
  exact Lar.failedHere b c.operand_size z s hf hz.rip hb hg

private theorem mem_kernelCode (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (gap : WordAt s.external.ram 0x1200018 0x00cf13000000ffff) (k l : Nat) (md : BitVec 2)
    (reg rm : BitVec 3)
    (form : op.RunsForm k (Instructions.LAR_GPRv_MEMw (BitVec.add ip 2#64) c md reg rm))
    (lock : c.lock_prefix_present = false) {off next p : Addr} {seg : Segment} {rip rsp : Bool}
    (ea : ∀ z, Prefix.Variant i s z →
      (Effective_Address c.address_size c md rm 1 (BitVec.add ip 2#64)).run (afterFetches z k) =
        (.ok (off,seg,next,rip,rsp),afterFetches z l))
    (rel : Handle_RIP_Relative_Address c.address_size rip off next = .ok p)
    (can : Canonical next) (val : BitVec 16)
    (good : ∀ z, Prefix.Variant i s z →
      (Logical_Mem_Read seg p 16 .Memory_Read .Normal_Alignment false).run (afterFetches z l) =
        (.ok val,dataAccess (afterFetches z l) "load"))
    (hn : Is_Null_Segment_Selector ((val : Runtime.Bits 16)[0 +: 16]) = .ok false)
    (hl : Is_Local_Segment_Selector ((val : Runtime.Bits 16)[0 +: 16]) = .ok false)
    (hidx : Segment_Selector.Index ((val : Runtime.Bits 16)[0 +: 16]) = 1) :
    PathReplay i s := by
  have src : Selector.Source inst i s := ⟨d.hardware,d.ldtr,gap⟩
  have hw := op.legacy.operand
  have here (z : BusCpu) (hz : Prefix.Variant i s z) : Selector.Source inst i (afterFetches z l) :=
    (src.variant hz).transfer rfl rfl
  have srcAt (z : BusCpu) (hz : Prefix.Variant i s z) :
      Selector.Source inst i {dataAccess (afterFetches z l) "load" with Next_IP := next} :=
    (((here z hz).transfer rfl rfl : Selector.Source inst i (dataAccess (afterFetches z l) "load"))).transfer
      rfl rfl
  let b : Branch.Before := ⟨next,(dataAccess (afterFetches s l) "load").oracle,["load"]⟩
  have stay (z : BusCpu) (hz : Prefix.Variant i s z) : {dataAccess (afterFetches z l) "load" with Next_IP := next} = b.start z := by
    obtain ⟨_,_,_,_,rfl⟩ := hz
    rfl
  have same (z : BusCpu) (hz : Prefix.Variant i s z) :
      z.RFLAGS = s.RFLAGS ∧ z.Branch_Taken = s.Branch_Taken ∧ z.GPR = s.GPR := by
    obtain ⟨_,_,_,_,rfl⟩ := hz
    exact ⟨rfl,rfl,rfl⟩
  refine op.zeroFlag d b.endIP can ((oracleSkip b.oracle 336).take c.operand_size.toNat).2
    ("load" :: b.events) 0 s.GPR ?_
  intro z hz
  rw [form z hz]
  apply congrArg some
  obtain ⟨_,hr⟩ := Lar.kernelCode hw (.inr rfl) (val : Runtime.Bits 16) (srcAt z hz) hn hl hidx
  unfold Instructions.LAR_GPRv_MEMw
  spec_bind_with (ea z hz)
  spec_bind_with (liftM_run_of_ok rel _)
  rw [lock]
  spec_run [Current_Mode => Selector.mode (here z hz).hw, Logical_Mem_Read => good z hz,
    Instructions.Operations.LAR => hr]
  refine congrArg (Prod.mk _) ?_
  refine (congrArg (fun t => Lar.failed (DescriptorRead.afterLinear t) c.operand_size)
    (stay z hz)).trans ?_
  obtain ⟨hf,hb,hg⟩ := same z hz
  exact Lar.failedRead b c.operand_size z s hf hz.rip hb hg

private theorem mem_kernelData (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (gap : WordAt s.external.ram 0x1200018 0x00cf13000000ffff) (k l : Nat) (md : BitVec 2)
    (reg rm : BitVec 3)
    (form : op.RunsForm k (Instructions.LAR_GPRv_MEMw (BitVec.add ip 2#64) c md reg rm))
    (lock : c.lock_prefix_present = false) {off next p : Addr} {seg : Segment} {rip rsp : Bool}
    (ea : ∀ z, Prefix.Variant i s z →
      (Effective_Address c.address_size c md rm 1 (BitVec.add ip 2#64)).run (afterFetches z k) =
        (.ok (off,seg,next,rip,rsp),afterFetches z l))
    (rel : Handle_RIP_Relative_Address c.address_size rip off next = .ok p)
    (can : Canonical next) (val : BitVec 16)
    (good : ∀ z, Prefix.Variant i s z →
      (Logical_Mem_Read seg p 16 .Memory_Read .Normal_Alignment false).run (afterFetches z l) =
        (.ok val,dataAccess (afterFetches z l) "load"))
    (hn : Is_Null_Segment_Selector ((val : Runtime.Bits 16)[0 +: 16]) = .ok false)
    (hl : Is_Local_Segment_Selector ((val : Runtime.Bits 16)[0 +: 16]) = .ok false)
    (hidx : Segment_Selector.Index ((val : Runtime.Bits 16)[0 +: 16]) = 2) :
    PathReplay i s := by
  have src : Selector.Source inst i s := ⟨d.hardware,d.ldtr,gap⟩
  have hw := op.legacy.operand
  have here (z : BusCpu) (hz : Prefix.Variant i s z) : Selector.Source inst i (afterFetches z l) :=
    (src.variant hz).transfer rfl rfl
  have srcAt (z : BusCpu) (hz : Prefix.Variant i s z) :
      Selector.Source inst i {dataAccess (afterFetches z l) "load" with Next_IP := next} :=
    (((here z hz).transfer rfl rfl : Selector.Source inst i (dataAccess (afterFetches z l) "load"))).transfer
      rfl rfl
  let b : Branch.Before := ⟨next,(dataAccess (afterFetches s l) "load").oracle,["load"]⟩
  have stay (z : BusCpu) (hz : Prefix.Variant i s z) : {dataAccess (afterFetches z l) "load" with Next_IP := next} = b.start z := by
    obtain ⟨_,_,_,_,rfl⟩ := hz
    rfl
  have same (z : BusCpu) (hz : Prefix.Variant i s z) :
      z.RFLAGS = s.RFLAGS ∧ z.Branch_Taken = s.Branch_Taken ∧ z.GPR = s.GPR := by
    obtain ⟨_,_,_,_,rfl⟩ := hz
    exact ⟨rfl,rfl,rfl⟩
  refine op.zeroFlag d b.endIP can ((oracleSkip b.oracle 336).take c.operand_size.toNat).2
    ("load" :: b.events) 0 s.GPR ?_
  intro z hz
  rw [form z hz]
  apply congrArg some
  obtain ⟨_,hr⟩ := Lar.kernelData hw (.inr rfl) (val : Runtime.Bits 16) (srcAt z hz) hn hl hidx
  unfold Instructions.LAR_GPRv_MEMw
  spec_bind_with (ea z hz)
  spec_bind_with (liftM_run_of_ok rel _)
  rw [lock]
  spec_run [Current_Mode => Selector.mode (here z hz).hw, Logical_Mem_Read => good z hz,
    Instructions.Operations.LAR => hr]
  refine congrArg (Prod.mk _) ?_
  refine (congrArg (fun t => Lar.failed (DescriptorRead.afterLinear t) c.operand_size)
    (stay z hz)).trans ?_
  obtain ⟨hf,hb,hg⟩ := same z hz
  exact Lar.failedRead b c.operand_size z s hf hz.rip hb hg

private theorem mem_absentData (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (gap : WordAt s.external.ram 0x1200018 0x00cf13000000ffff) (k l : Nat) (md : BitVec 2)
    (reg rm : BitVec 3)
    (form : op.RunsForm k (Instructions.LAR_GPRv_MEMw (BitVec.add ip 2#64) c md reg rm))
    (lock : c.lock_prefix_present = false) {off next p : Addr} {seg : Segment} {rip rsp : Bool}
    (ea : ∀ z, Prefix.Variant i s z →
      (Effective_Address c.address_size c md rm 1 (BitVec.add ip 2#64)).run (afterFetches z k) =
        (.ok (off,seg,next,rip,rsp),afterFetches z l))
    (rel : Handle_RIP_Relative_Address c.address_size rip off next = .ok p)
    (can : Canonical next) (val : BitVec 16)
    (good : ∀ z, Prefix.Variant i s z →
      (Logical_Mem_Read seg p 16 .Memory_Read .Normal_Alignment false).run (afterFetches z l) =
        (.ok val,dataAccess (afterFetches z l) "load"))
    (hn : Is_Null_Segment_Selector ((val : Runtime.Bits 16)[0 +: 16]) = .ok false)
    (hl : Is_Local_Segment_Selector ((val : Runtime.Bits 16)[0 +: 16]) = .ok false)
    (hidx : Segment_Selector.Index ((val : Runtime.Bits 16)[0 +: 16]) = 3) :
    PathReplay i s := by
  have src : Selector.Source inst i s := ⟨d.hardware,d.ldtr,gap⟩
  have hw := op.legacy.operand
  have here (z : BusCpu) (hz : Prefix.Variant i s z) : Selector.Source inst i (afterFetches z l) :=
    (src.variant hz).transfer rfl rfl
  have srcAt (z : BusCpu) (hz : Prefix.Variant i s z) :
      Selector.Source inst i {dataAccess (afterFetches z l) "load" with Next_IP := next} :=
    (((here z hz).transfer rfl rfl : Selector.Source inst i (dataAccess (afterFetches z l) "load"))).transfer
      rfl rfl
  let b : Branch.Before := ⟨next,(dataAccess (afterFetches s l) "load").oracle,["load"]⟩
  have stay (z : BusCpu) (hz : Prefix.Variant i s z) : {dataAccess (afterFetches z l) "load" with Next_IP := next} = b.start z := by
    obtain ⟨_,_,_,_,rfl⟩ := hz
    rfl
  have same (z : BusCpu) (hz : Prefix.Variant i s z) :
      z.RFLAGS = s.RFLAGS ∧ z.Branch_Taken = s.Branch_Taken ∧ z.GPR = s.GPR := by
    obtain ⟨_,_,_,_,rfl⟩ := hz
    exact ⟨rfl,rfl,rfl⟩
  refine op.zeroFlag d b.endIP can ((oracleSkip b.oracle 336).take c.operand_size.toNat).2
    ("load" :: b.events) 0 s.GPR ?_
  intro z hz
  rw [form z hz]
  apply congrArg some
  obtain ⟨_,hr⟩ := Lar.absentData hw (.inr rfl) (val : Runtime.Bits 16) (srcAt z hz) hn hl hidx
  unfold Instructions.LAR_GPRv_MEMw
  spec_bind_with (ea z hz)
  spec_bind_with (liftM_run_of_ok rel _)
  rw [lock]
  spec_run [Current_Mode => Selector.mode (here z hz).hw, Logical_Mem_Read => good z hz,
    Instructions.Operations.LAR => hr]
  refine congrArg (Prod.mk _) ?_
  refine (congrArg (fun t => Lar.failed (DescriptorRead.afterLinear t) c.operand_size)
    (stay z hz)).trans ?_
  obtain ⟨hf,hb,hg⟩ := same z hz
  exact Lar.failedRead b c.operand_size z s hf hz.rip hb hg

private theorem mem_busyTask (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (gap : WordAt s.external.ram 0x1200018 0x00cf13000000ffff) (k l : Nat) (md : BitVec 2)
    (reg rm : BitVec 3)
    (form : op.RunsForm k (Instructions.LAR_GPRv_MEMw (BitVec.add ip 2#64) c md reg rm))
    (lock : c.lock_prefix_present = false) {off next p : Addr} {seg : Segment} {rip rsp : Bool}
    (ea : ∀ z, Prefix.Variant i s z →
      (Effective_Address c.address_size c md rm 1 (BitVec.add ip 2#64)).run (afterFetches z k) =
        (.ok (off,seg,next,rip,rsp),afterFetches z l))
    (rel : Handle_RIP_Relative_Address c.address_size rip off next = .ok p)
    (can : Canonical next) (val : BitVec 16)
    (good : ∀ z, Prefix.Variant i s z →
      (Logical_Mem_Read seg p 16 .Memory_Read .Normal_Alignment false).run (afterFetches z l) =
        (.ok val,dataAccess (afterFetches z l) "load"))
    (hn : Is_Null_Segment_Selector ((val : Runtime.Bits 16)[0 +: 16]) = .ok false)
    (hl : Is_Local_Segment_Selector ((val : Runtime.Bits 16)[0 +: 16]) = .ok false)
    (hidx : Segment_Selector.Index ((val : Runtime.Bits 16)[0 +: 16]) = 6) :
    PathReplay i s := by
  have src : Selector.Source inst i s := ⟨d.hardware,d.ldtr,gap⟩
  have hw := op.legacy.operand
  have here (z : BusCpu) (hz : Prefix.Variant i s z) : Selector.Source inst i (afterFetches z l) :=
    (src.variant hz).transfer rfl rfl
  have srcAt (z : BusCpu) (hz : Prefix.Variant i s z) :
      Selector.Source inst i {dataAccess (afterFetches z l) "load" with Next_IP := next} :=
    (((here z hz).transfer rfl rfl : Selector.Source inst i (dataAccess (afterFetches z l) "load"))).transfer
      rfl rfl
  let b : Branch.Before := ⟨next,(dataAccess (afterFetches s l) "load").oracle,["load"]⟩
  have stay (z : BusCpu) (hz : Prefix.Variant i s z) : {dataAccess (afterFetches z l) "load" with Next_IP := next} = b.start z := by
    obtain ⟨_,_,_,_,rfl⟩ := hz
    rfl
  have same (z : BusCpu) (hz : Prefix.Variant i s z) :
      z.RFLAGS = s.RFLAGS ∧ z.Branch_Taken = s.Branch_Taken ∧ z.GPR = s.GPR := by
    obtain ⟨_,_,_,_,rfl⟩ := hz
    exact ⟨rfl,rfl,rfl⟩
  refine op.zeroFlag d b.endIP can ((oracleSkip b.oracle 336).take c.operand_size.toNat).2
    ("load" :: b.events) 0 s.GPR ?_
  intro z hz
  rw [form z hz]
  apply congrArg some
  obtain ⟨_,hr⟩ := Lar.busyTask hw (.inr rfl) (val : Runtime.Bits 16) (srcAt z hz) hn hl hidx
  unfold Instructions.LAR_GPRv_MEMw
  spec_bind_with (ea z hz)
  spec_bind_with (liftM_run_of_ok rel _)
  rw [lock]
  spec_run [Current_Mode => Selector.mode (here z hz).hw, Logical_Mem_Read => good z hz,
    Instructions.Operations.LAR => hr]
  refine congrArg (Prod.mk _) ?_
  refine (congrArg (fun t => Lar.failed (DescriptorRead.afterLinear t) c.operand_size)
    (stay z hz)).trans ?_
  obtain ⟨hf,hb,hg⟩ := same z hz
  exact Lar.failedRead b c.operand_size z s hf hz.rip hb hg

private theorem mem_reservedZero (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (gap : WordAt s.external.ram 0x1200018 0x00cf13000000ffff) (k l : Nat) (md : BitVec 2)
    (reg rm : BitVec 3)
    (form : op.RunsForm k (Instructions.LAR_GPRv_MEMw (BitVec.add ip 2#64) c md reg rm))
    (lock : c.lock_prefix_present = false) {off next p : Addr} {seg : Segment} {rip rsp : Bool}
    (ea : ∀ z, Prefix.Variant i s z →
      (Effective_Address c.address_size c md rm 1 (BitVec.add ip 2#64)).run (afterFetches z k) =
        (.ok (off,seg,next,rip,rsp),afterFetches z l))
    (rel : Handle_RIP_Relative_Address c.address_size rip off next = .ok p)
    (can : Canonical next) (val : BitVec 16)
    (good : ∀ z, Prefix.Variant i s z →
      (Logical_Mem_Read seg p 16 .Memory_Read .Normal_Alignment false).run (afterFetches z l) =
        (.ok val,dataAccess (afterFetches z l) "load"))
    (hn : Is_Null_Segment_Selector ((val : Runtime.Bits 16)[0 +: 16]) = .ok false)
    (hl : Is_Local_Segment_Selector ((val : Runtime.Bits 16)[0 +: 16]) = .ok false)
    (hidx : Segment_Selector.Index ((val : Runtime.Bits 16)[0 +: 16]) = 7) :
    PathReplay i s := by
  have src : Selector.Source inst i s := ⟨d.hardware,d.ldtr,gap⟩
  have hw := op.legacy.operand
  have here (z : BusCpu) (hz : Prefix.Variant i s z) : Selector.Source inst i (afterFetches z l) :=
    (src.variant hz).transfer rfl rfl
  have srcAt (z : BusCpu) (hz : Prefix.Variant i s z) :
      Selector.Source inst i {dataAccess (afterFetches z l) "load" with Next_IP := next} :=
    (((here z hz).transfer rfl rfl : Selector.Source inst i (dataAccess (afterFetches z l) "load"))).transfer
      rfl rfl
  let b : Branch.Before := ⟨next,(dataAccess (afterFetches s l) "load").oracle,["load"]⟩
  have stay (z : BusCpu) (hz : Prefix.Variant i s z) : {dataAccess (afterFetches z l) "load" with Next_IP := next} = b.start z := by
    obtain ⟨_,_,_,_,rfl⟩ := hz
    rfl
  have same (z : BusCpu) (hz : Prefix.Variant i s z) :
      z.RFLAGS = s.RFLAGS ∧ z.Branch_Taken = s.Branch_Taken ∧ z.GPR = s.GPR := by
    obtain ⟨_,_,_,_,rfl⟩ := hz
    exact ⟨rfl,rfl,rfl⟩
  refine op.zeroFlag d b.endIP can ((oracleSkip b.oracle 336).take c.operand_size.toNat).2
    ("load" :: b.events) 0 s.GPR ?_
  intro z hz
  rw [form z hz]
  apply congrArg some
  obtain ⟨_,hr⟩ := Lar.reservedZero hw (.inr rfl) (val : Runtime.Bits 16) (srcAt z hz) hn hl hidx
  unfold Instructions.LAR_GPRv_MEMw
  spec_bind_with (ea z hz)
  spec_bind_with (liftM_run_of_ok rel _)
  rw [lock]
  spec_run [Current_Mode => Selector.mode (here z hz).hw, Logical_Mem_Read => good z hz,
    Instructions.Operations.LAR => hr]
  refine congrArg (Prod.mk _) ?_
  refine (congrArg (fun t => Lar.failed (DescriptorRead.afterLinear t) c.operand_size)
    (stay z hz)).trans ?_
  obtain ⟨hf,hb,hg⟩ := same z hz
  exact Lar.failedRead b c.operand_size z s hf hz.rip hb hg

private theorem mem_userData (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (gap : WordAt s.external.ram 0x1200018 0x00cf13000000ffff) (k l : Nat) (md : BitVec 2)
    (reg rm : BitVec 3)
    (form : op.RunsForm k (Instructions.LAR_GPRv_MEMw (BitVec.add ip 2#64) c md reg rm))
    (lock : c.lock_prefix_present = false) {off next p : Addr} {seg : Segment} {rip rsp : Bool}
    (ea : ∀ z, Prefix.Variant i s z →
      (Effective_Address c.address_size c md rm 1 (BitVec.add ip 2#64)).run (afterFetches z k) =
        (.ok (off,seg,next,rip,rsp),afterFetches z l))
    (rel : Handle_RIP_Relative_Address c.address_size rip off next = .ok p)
    (can : Canonical next) (val : BitVec 16)
    (good : ∀ z, Prefix.Variant i s z →
      (Logical_Mem_Read seg p 16 .Memory_Read .Normal_Alignment false).run (afterFetches z l) =
        (.ok val,dataAccess (afterFetches z l) "load"))
    (hn : Is_Null_Segment_Selector ((val : Runtime.Bits 16)[0 +: 16]) = .ok false)
    (hl : Is_Local_Segment_Selector ((val : Runtime.Bits 16)[0 +: 16]) = .ok false)
    (hidx : Segment_Selector.Index ((val : Runtime.Bits 16)[0 +: 16]) = 4) :
    PathReplay i s := by
  have src : Selector.Source inst i s := ⟨d.hardware,d.ldtr,gap⟩
  have hw := op.legacy.operand
  have here (z : BusCpu) (hz : Prefix.Variant i s z) : Selector.Source inst i (afterFetches z l) :=
    (src.variant hz).transfer rfl rfl
  have srcAt (z : BusCpu) (hz : Prefix.Variant i s z) :
      Selector.Source inst i {dataAccess (afterFetches z l) "load" with Next_IP := next} :=
    (((here z hz).transfer rfl rfl : Selector.Source inst i (dataAccess (afterFetches z l) "load"))).transfer
      rfl rfl
  let b : Branch.Before := ⟨next,(dataAccess (afterFetches s l) "load").oracle,["load"]⟩
  have stay (z : BusCpu) (hz : Prefix.Variant i s z) : {dataAccess (afterFetches z l) "load" with Next_IP := next} = b.start z := by
    obtain ⟨_,_,_,_,rfl⟩ := hz
    rfl
  have same (z : BusCpu) (hz : Prefix.Variant i s z) :
      z.RFLAGS = s.RFLAGS ∧ z.Branch_Taken = s.Branch_Taken ∧ z.GPR = s.GPR := by
    obtain ⟨_,_,_,_,rfl⟩ := hz
    exact ⟨rfl,rfl,rfl⟩
  refine op.zeroFlag d b.endIP can
    (if c.operand_size = 16 then oracleSkip b.oracle 336 else ((oracleSkip b.oracle 336).take 4).2)
    ("load" :: b.events) 1 (Vector.set s.GPR (gprIndex (Runtime.concatBits (leftSize := 2) (rightSize := 3)
      (Runtime.concatBits (leftSize := 1) (rightSize := 1) c.rex_r4 c.rex_r3) reg)) (mergeGPR c.operand_size.toNat
      (Lar.larValue 0x00cff3000000ffff c.operand_size (oracleSkip b.oracle 336)) s.GPR[gprIndex (Runtime.concatBits (leftSize := 2) (rightSize := 3)
      (Runtime.concatBits (leftSize := 1) (rightSize := 1) c.rex_r4 c.rex_r3) reg)])) ?_
  intro z hz
  rw [form z hz]
  apply congrArg some
  unfold Instructions.LAR_GPRv_MEMw
  spec_bind_with (ea z hz)
  spec_bind_with (liftM_run_of_ok rel _)
  rw [lock]
  spec_run [Current_Mode => Selector.mode (here z hz).hw, Logical_Mem_Read => good z hz,
    Instructions.Operations.LAR => Lar.userData hw (.inr rfl) (val : Runtime.Bits 16) (srcAt z hz) hn hl hidx]
  refine (writeGPR_run
    (Lar.accepted (DescriptorRead.afterLinear {dataAccess (afterFetches z l) "load" with Next_IP := next}) c.operand_size) _ _ (.inr hw) _
      ((d.mode.after hz l).of_cs_lma_eq rfl rfl)).trans ?_
  refine congrArg (Prod.mk _) ?_
  refine (congrArg (fun t => {Lar.accepted (DescriptorRead.afterLinear t) c.operand_size with
      GPR := (Vector.set (Lar.accepted (DescriptorRead.afterLinear t) c.operand_size).GPR
        (gprIndex (Runtime.concatBits (leftSize := 2) (rightSize := 3)
      (Runtime.concatBits (leftSize := 1) (rightSize := 1) c.rex_r4 c.rex_r3) reg))
        (mergeGPR c.operand_size.toNat
          (Lar.larValue 0x00cff3000000ffff c.operand_size (DescriptorRead.afterLinear t).oracle)
          (Lar.accepted (DescriptorRead.afterLinear t) c.operand_size).GPR[gprIndex (Runtime.concatBits (leftSize := 2) (rightSize := 3)
      (Runtime.concatBits (leftSize := 1) (rightSize := 1) c.rex_r4 c.rex_r3) reg)]))})
    (stay z hz)).trans ?_
  obtain ⟨hf,hb,hg⟩ := same z hz
  exact Lar.acceptedWrite b c.operand_size z s hf hz.rip hb hg (Runtime.concatBits (leftSize := 2) (rightSize := 3)
      (Runtime.concatBits (leftSize := 1) (rightSize := 1) c.rex_r4 c.rex_r3) reg)
    (Lar.larValue 0x00cff3000000ffff c.operand_size (oracleSkip b.oracle 336))

private theorem mem_userCode (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (gap : WordAt s.external.ram 0x1200018 0x00cf13000000ffff) (k l : Nat) (md : BitVec 2)
    (reg rm : BitVec 3)
    (form : op.RunsForm k (Instructions.LAR_GPRv_MEMw (BitVec.add ip 2#64) c md reg rm))
    (lock : c.lock_prefix_present = false) {off next p : Addr} {seg : Segment} {rip rsp : Bool}
    (ea : ∀ z, Prefix.Variant i s z →
      (Effective_Address c.address_size c md rm 1 (BitVec.add ip 2#64)).run (afterFetches z k) =
        (.ok (off,seg,next,rip,rsp),afterFetches z l))
    (rel : Handle_RIP_Relative_Address c.address_size rip off next = .ok p)
    (can : Canonical next) (val : BitVec 16)
    (good : ∀ z, Prefix.Variant i s z →
      (Logical_Mem_Read seg p 16 .Memory_Read .Normal_Alignment false).run (afterFetches z l) =
        (.ok val,dataAccess (afterFetches z l) "load"))
    (hn : Is_Null_Segment_Selector ((val : Runtime.Bits 16)[0 +: 16]) = .ok false)
    (hl : Is_Local_Segment_Selector ((val : Runtime.Bits 16)[0 +: 16]) = .ok false)
    (hidx : Segment_Selector.Index ((val : Runtime.Bits 16)[0 +: 16]) = 5) :
    PathReplay i s := by
  have src : Selector.Source inst i s := ⟨d.hardware,d.ldtr,gap⟩
  have hw := op.legacy.operand
  have here (z : BusCpu) (hz : Prefix.Variant i s z) : Selector.Source inst i (afterFetches z l) :=
    (src.variant hz).transfer rfl rfl
  have srcAt (z : BusCpu) (hz : Prefix.Variant i s z) :
      Selector.Source inst i {dataAccess (afterFetches z l) "load" with Next_IP := next} :=
    (((here z hz).transfer rfl rfl : Selector.Source inst i (dataAccess (afterFetches z l) "load"))).transfer
      rfl rfl
  let b : Branch.Before := ⟨next,(dataAccess (afterFetches s l) "load").oracle,["load"]⟩
  have stay (z : BusCpu) (hz : Prefix.Variant i s z) : {dataAccess (afterFetches z l) "load" with Next_IP := next} = b.start z := by
    obtain ⟨_,_,_,_,rfl⟩ := hz
    rfl
  have same (z : BusCpu) (hz : Prefix.Variant i s z) :
      z.RFLAGS = s.RFLAGS ∧ z.Branch_Taken = s.Branch_Taken ∧ z.GPR = s.GPR := by
    obtain ⟨_,_,_,_,rfl⟩ := hz
    exact ⟨rfl,rfl,rfl⟩
  refine op.zeroFlag d b.endIP can
    (if c.operand_size = 16 then oracleSkip b.oracle 336 else ((oracleSkip b.oracle 336).take 4).2)
    ("load" :: b.events) 1 (Vector.set s.GPR (gprIndex (Runtime.concatBits (leftSize := 2) (rightSize := 3)
      (Runtime.concatBits (leftSize := 1) (rightSize := 1) c.rex_r4 c.rex_r3) reg)) (mergeGPR c.operand_size.toNat
      (Lar.larValue 0x00affb000000ffff c.operand_size (oracleSkip b.oracle 336)) s.GPR[gprIndex (Runtime.concatBits (leftSize := 2) (rightSize := 3)
      (Runtime.concatBits (leftSize := 1) (rightSize := 1) c.rex_r4 c.rex_r3) reg)])) ?_
  intro z hz
  rw [form z hz]
  apply congrArg some
  unfold Instructions.LAR_GPRv_MEMw
  spec_bind_with (ea z hz)
  spec_bind_with (liftM_run_of_ok rel _)
  rw [lock]
  spec_run [Current_Mode => Selector.mode (here z hz).hw, Logical_Mem_Read => good z hz,
    Instructions.Operations.LAR => Lar.userCode hw (.inr rfl) (val : Runtime.Bits 16) (srcAt z hz) hn hl hidx]
  refine (writeGPR_run
    (Lar.accepted (DescriptorRead.afterLinear {dataAccess (afterFetches z l) "load" with Next_IP := next}) c.operand_size) _ _ (.inr hw) _
      ((d.mode.after hz l).of_cs_lma_eq rfl rfl)).trans ?_
  refine congrArg (Prod.mk _) ?_
  refine (congrArg (fun t => {Lar.accepted (DescriptorRead.afterLinear t) c.operand_size with
      GPR := (Vector.set (Lar.accepted (DescriptorRead.afterLinear t) c.operand_size).GPR
        (gprIndex (Runtime.concatBits (leftSize := 2) (rightSize := 3)
      (Runtime.concatBits (leftSize := 1) (rightSize := 1) c.rex_r4 c.rex_r3) reg))
        (mergeGPR c.operand_size.toNat
          (Lar.larValue 0x00affb000000ffff c.operand_size (DescriptorRead.afterLinear t).oracle)
          (Lar.accepted (DescriptorRead.afterLinear t) c.operand_size).GPR[gprIndex (Runtime.concatBits (leftSize := 2) (rightSize := 3)
      (Runtime.concatBits (leftSize := 1) (rightSize := 1) c.rex_r4 c.rex_r3) reg)]))})
    (stay z hz)).trans ?_
  obtain ⟨hf,hb,hg⟩ := same z hz
  exact Lar.acceptedWrite b c.operand_size z s hf hz.rip hb hg (Runtime.concatBits (leftSize := 2) (rightSize := 3)
      (Runtime.concatBits (leftSize := 1) (rightSize := 1) c.rex_r4 c.rex_r3) reg)
    (Lar.larValue 0x00affb000000ffff c.operand_size (oracleSkip b.oracle 336))

private theorem read16 (h : UserAccess.AccessState inst i s)
    {seg : Segment} {off addr : Addr} (hs : UserAccess.SegmentOK seg off addr) :
    (∃ err, UserAccess.DataFault err ∧ ∀ z, Prefix.Variant i s z →
      (Logical_Mem_Read seg off 16 .Memory_Read .Normal_Alignment false).run z =
        (.error err,afterFetches z 1)) ∨
    (∃ v : BitVec 16, ∀ z, Prefix.Variant i s z →
      (Logical_Mem_Read seg off 16 .Memory_Read .Normal_Alignment false).run z =
        (.ok v,dataAccess z "load")) := by
  have hw : UserAccess.Width 16 := by unfold UserAccess.Width; omega
  exact UserAccess.read h.hardware h.holes h.backed hs hw .Normal_Alignment
    .Memory_Read (.inl rfl) false (by simp) (by simp)

theorem Opcode.larMemory (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (gap : WordAt s.external.ram 0x1200018 0x00cf13000000ffff)
    (k : Nat) (md : BitVec 2) (reg rm : BitVec 3) (hm : md ≠ 3)
    (form : op.RunsForm k (Instructions.LAR_GPRv_MEMw (BitVec.add ip 2#64) c md reg rm)) :
    PathReplay i s := by
  obtain ⟨out,l,fault,ok,run⟩ := d.address op.legacy k (BitVec.add ip 2#64) md rm 1 hm
  cases out with
  | error err =>
    refine op.fetchError d l (fault err rfl) ?_
    intro z hz
    rw [form z hz]
    unfold Instructions.LAR_GPRv_MEMw
    exact congrArg some (specM_bind_run_error _ _ (run z hz))
  | ok args =>
    obtain ⟨off,seg,next,rip,rsp⟩ := args
    obtain ⟨which,adv⟩ := ok off seg next rip rsp rfl
    obtain ⟨p,rel⟩ := op.legacy.relative rip off next
    have can : Canonical next := .afterModRM (op.low d) adv
    cases lock : c.lock_prefix_present
    case true =>
      refine op.locked d l ?_
      intro z hz
      rw [form z hz]
      apply congrArg some
      unfold Instructions.LAR_GPRv_MEMw
      spec_bind_with (run z hz)
      spec_bind_with (liftM_run_of_ok rel _)
      rw [lock]
      rfl
    case false =>
      obtain ⟨_,hs⟩ := extra.segment d op.legacy which p
      have access : UserAccess.AccessState inst i s := ⟨d.hardware,d.memory.holes,d.memory.slots i⟩
      have src : Selector.Source inst i s := ⟨d.hardware,d.ldtr,gap⟩
      rcases read16 (access.after l) hs with ⟨err,bad,fail⟩ | ⟨val,good⟩
      · let e := MemEffect.mk (afterFetches (afterFetches s l) 1).oracle [] []
        have hc : UserAccess.Confined i e.stores := by
          intro _ hit
          contradiction
        refine (op.memoryFault d (Regs.linear s s.Next_IP s.RFLAGS) (.refl _) e hc bad ?_).path
        intro z hz
        rw [form z hz]
        apply congrArg some
        unfold Instructions.LAR_GPRv_MEMw
        spec_bind_with (run z hz)
        spec_bind_with (liftM_run_of_ok rel _)
        rw [lock]
        spec_run_until [Current_Mode => Selector.mode ((src.variant hz).transfer rfl rfl :
          Selector.Source inst i (afterFetches z l)).hw]
        refine (specM_bind_run_error _ _ (fail _ (UserAccess.variantAfter hz l))).trans ?_
        obtain ⟨_,_,_,_,rfl⟩ := hz
        rfl
      · have good' (z : BusCpu) (hz : Prefix.Variant i s z) := good _ (UserAccess.variantAfter hz l)
        rcases Lar.classify ((val : Runtime.Bits 16)[0 +: 16]) with
          hn | ⟨hn,hl⟩ | ⟨hn,hl,out⟩ | ⟨hn,hl,hidx|hidx|hidx|hidx|hidx|hidx|hidx⟩
        · exact memNull op d gap k l md reg rm form lock run rel can val good' hn
        · exact memLdt op d gap k l md reg rm form lock run rel can val good' hn hl
        · exact memOutside op d gap k l md reg rm form lock run rel can val good' hn hl out
        · exact mem_kernelCode op d gap k l md reg rm form lock run rel can val good' hn hl hidx
        · exact mem_kernelData op d gap k l md reg rm form lock run rel can val good' hn hl hidx
        · exact mem_absentData op d gap k l md reg rm form lock run rel can val good' hn hl hidx
        · exact mem_userData op d gap k l md reg rm form lock run rel can val good' hn hl hidx
        · exact mem_userCode op d gap k l md reg rm form lock run rel can val good' hn hl hidx
        · exact mem_busyTask op d gap k l md reg rm form lock run rel can val good' hn hl hidx
        · exact mem_reservedZero op d gap k l md reg rm form lock run rel can val good' hn hl hidx

end Kernel.Proofs.Direct.UserInstr
