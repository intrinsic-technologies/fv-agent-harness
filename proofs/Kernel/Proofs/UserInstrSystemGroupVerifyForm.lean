import Kernel.Proofs.UserInstrSystemGroupVerify
import Kernel.Proofs.UserInstrSystemGroupLarMem

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Statement
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

namespace Verify

theorem zfHere (b : Branch.Before) (zf : BitVec 1) (z s : BusCpu) (hf : z.RFLAGS = s.RFLAGS)
    (hr : z.RIP = s.RIP) (hb : z.Branch_Taken = s.Branch_Taken) (hg : z.GPR = s.GPR) :
    flagged (b.start z) zf =
      Regs.apply ⟨Runtime.setSlice s.RFLAGS 6 1 zf,b.endIP,s.RIP,s.Branch_Taken,s.GPR⟩
        ((MemEffect.mk b.oracle b.events []).apply z) := by
  rw [← hf,← hr,← hb,← hg]
  rfl

theorem zfRead (b : Branch.Before) (zf : BitVec 1) (z s : BusCpu) (hf : z.RFLAGS = s.RFLAGS)
    (hr : z.RIP = s.RIP) (hb : z.Branch_Taken = s.Branch_Taken) (hg : z.GPR = s.GPR) :
    flagged (DescriptorRead.afterLinear (b.start z)) zf =
      Regs.apply ⟨Runtime.setSlice s.RFLAGS 6 1 zf,b.endIP,s.RIP,s.Branch_Taken,s.GPR⟩
        ((MemEffect.mk (oracleSkip b.oracle 336) ("load" :: b.events) []).apply z) := by
  rw [← hf,← hr,← hb,← hg]
  rfl

end Verify

variable [inst : Bindings] {i : Fin 16} {s : BusCpu} {c : Instruction_Context}
  {ip : Addr} {x : BitVec 8} {n j : Nat} {keep : Bool}

private theorem verRRegNull (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (gap : WordAt s.external.ram 0x1200018 0x00cf13000000ffff) (k : Nat) (rm : BitVec 3)
    (form : op.RunsForm k (Instructions.VERR_GPR16 (BitVec.add ip 2#64) c rm))
    (lock : c.lock_prefix_present = false)
    (hn : Is_Null_Segment_Selector (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (16 : Int).toNat : Runtime.Bits 16) = .ok true) :
    PathReplay i s := by
  have src : Selector.Source inst i s := ⟨d.hardware,d.ldtr,gap⟩
  have here (z : BusCpu) (hz : Prefix.Variant i s z) : Selector.Source inst i (afterFetches z k) :=
    (src.variant hz).transfer rfl rfl
  have srcAt (z : BusCpu) (hz : Prefix.Variant i s z) : Selector.Source inst i {afterFetches z k with Next_IP := BitVec.add ip 2#64} :=
    (here z hz).transfer rfl rfl
  have next : Canonical (BitVec.add ip 2#64) := Canonical.next (op.low d) (k := 2) (by decide)
  have read (z : BusCpu) (hz : Prefix.Variant i s z) :
      (Read_GPR (gprNumber c.rex_b4 c.rex_b3 rm) 16).run (afterFetches z k) =
        (.ok (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (16 : Int).toNat : Runtime.Bits 16),afterFetches z k) := by
    rw [readGPR_run _ _ _ (by decide) (by decide) (d.mode.after hz k),hz.gpr k]
  let b : Branch.Before := ⟨BitVec.add ip 2#64,(afterFetches s k).oracle,[]⟩
  have stay (z : BusCpu) (hz : Prefix.Variant i s z) : {afterFetches z k with Next_IP := BitVec.add ip 2#64} = b.start z := by
    obtain ⟨_,_,_,_,rfl⟩ := hz
    rfl
  have same (z : BusCpu) (hz : Prefix.Variant i s z) :
      z.RFLAGS = s.RFLAGS ∧ z.Branch_Taken = s.Branch_Taken ∧ z.GPR = s.GPR := by
    obtain ⟨_,_,_,_,rfl⟩ := hz
    exact ⟨rfl,rfl,rfl⟩
  refine op.zeroFlag d b.endIP next b.oracle b.events 0 s.GPR ?_
  intro z hz
  rw [form z hz]
  apply congrArg some
  unfold Instructions.VERR_GPR16
  rw [lock]
  spec_run_until [Read_GPR => read z hz, Current_Mode => Selector.mode (here z hz).hw]
  refine (Verify.null (srcAt z hz) true (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (16 : Int).toNat : Runtime.Bits 16) hn).trans ?_
  refine congrArg (Prod.mk _) ?_
  refine (congrArg (fun t => Verify.flagged t 0) (stay z hz)).trans ?_
  obtain ⟨hf,hb,hg⟩ := same z hz
  exact Verify.zfHere b 0 z s hf hz.rip hb hg

private theorem verRRegLdt (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (gap : WordAt s.external.ram 0x1200018 0x00cf13000000ffff) (k : Nat) (rm : BitVec 3)
    (form : op.RunsForm k (Instructions.VERR_GPR16 (BitVec.add ip 2#64) c rm))
    (lock : c.lock_prefix_present = false)
    (hn : Is_Null_Segment_Selector (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (16 : Int).toNat : Runtime.Bits 16) = .ok false)
    (hl : Is_Local_Segment_Selector (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (16 : Int).toNat : Runtime.Bits 16) = .ok true) :
    PathReplay i s := by
  have src : Selector.Source inst i s := ⟨d.hardware,d.ldtr,gap⟩
  have here (z : BusCpu) (hz : Prefix.Variant i s z) : Selector.Source inst i (afterFetches z k) :=
    (src.variant hz).transfer rfl rfl
  have srcAt (z : BusCpu) (hz : Prefix.Variant i s z) : Selector.Source inst i {afterFetches z k with Next_IP := BitVec.add ip 2#64} :=
    (here z hz).transfer rfl rfl
  have next : Canonical (BitVec.add ip 2#64) := Canonical.next (op.low d) (k := 2) (by decide)
  have read (z : BusCpu) (hz : Prefix.Variant i s z) :
      (Read_GPR (gprNumber c.rex_b4 c.rex_b3 rm) 16).run (afterFetches z k) =
        (.ok (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (16 : Int).toNat : Runtime.Bits 16),afterFetches z k) := by
    rw [readGPR_run _ _ _ (by decide) (by decide) (d.mode.after hz k),hz.gpr k]
  let b : Branch.Before := ⟨BitVec.add ip 2#64,(afterFetches s k).oracle,[]⟩
  have stay (z : BusCpu) (hz : Prefix.Variant i s z) : {afterFetches z k with Next_IP := BitVec.add ip 2#64} = b.start z := by
    obtain ⟨_,_,_,_,rfl⟩ := hz
    rfl
  have same (z : BusCpu) (hz : Prefix.Variant i s z) :
      z.RFLAGS = s.RFLAGS ∧ z.Branch_Taken = s.Branch_Taken ∧ z.GPR = s.GPR := by
    obtain ⟨_,_,_,_,rfl⟩ := hz
    exact ⟨rfl,rfl,rfl⟩
  refine op.zeroFlag d b.endIP next b.oracle b.events 0 s.GPR ?_
  intro z hz
  rw [form z hz]
  apply congrArg some
  unfold Instructions.VERR_GPR16
  rw [lock]
  spec_run_until [Read_GPR => read z hz, Current_Mode => Selector.mode (here z hz).hw]
  refine (Verify.ldt (srcAt z hz) true (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (16 : Int).toNat : Runtime.Bits 16) hn hl).trans ?_
  refine congrArg (Prod.mk _) ?_
  refine (congrArg (fun t => Verify.flagged t 0) (stay z hz)).trans ?_
  obtain ⟨hf,hb,hg⟩ := same z hz
  exact Verify.zfHere b 0 z s hf hz.rip hb hg

private theorem verRRegOutside (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (gap : WordAt s.external.ram 0x1200018 0x00cf13000000ffff) (k : Nat) (rm : BitVec 3)
    (form : op.RunsForm k (Instructions.VERR_GPR16 (BitVec.add ip 2#64) c rm))
    (lock : c.lock_prefix_present = false)
    (hn : Is_Null_Segment_Selector (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (16 : Int).toNat : Runtime.Bits 16) = .ok false)
    (hl : Is_Local_Segment_Selector (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (16 : Int).toNat : Runtime.Bits 16) = .ok false)
    (out : ¬ DescriptorRead.descriptorOffset (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (16 : Int).toNat : Runtime.Bits 16) + 8 ≤ 64) :
    PathReplay i s := by
  have src : Selector.Source inst i s := ⟨d.hardware,d.ldtr,gap⟩
  have here (z : BusCpu) (hz : Prefix.Variant i s z) : Selector.Source inst i (afterFetches z k) :=
    (src.variant hz).transfer rfl rfl
  have srcAt (z : BusCpu) (hz : Prefix.Variant i s z) : Selector.Source inst i {afterFetches z k with Next_IP := BitVec.add ip 2#64} :=
    (here z hz).transfer rfl rfl
  have next : Canonical (BitVec.add ip 2#64) := Canonical.next (op.low d) (k := 2) (by decide)
  have read (z : BusCpu) (hz : Prefix.Variant i s z) :
      (Read_GPR (gprNumber c.rex_b4 c.rex_b3 rm) 16).run (afterFetches z k) =
        (.ok (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (16 : Int).toNat : Runtime.Bits 16),afterFetches z k) := by
    rw [readGPR_run _ _ _ (by decide) (by decide) (d.mode.after hz k),hz.gpr k]
  let b : Branch.Before := ⟨BitVec.add ip 2#64,(afterFetches s k).oracle,[]⟩
  have stay (z : BusCpu) (hz : Prefix.Variant i s z) : {afterFetches z k with Next_IP := BitVec.add ip 2#64} = b.start z := by
    obtain ⟨_,_,_,_,rfl⟩ := hz
    rfl
  have same (z : BusCpu) (hz : Prefix.Variant i s z) :
      z.RFLAGS = s.RFLAGS ∧ z.Branch_Taken = s.Branch_Taken ∧ z.GPR = s.GPR := by
    obtain ⟨_,_,_,_,rfl⟩ := hz
    exact ⟨rfl,rfl,rfl⟩
  refine op.zeroFlag d b.endIP next b.oracle b.events 0 s.GPR ?_
  intro z hz
  rw [form z hz]
  apply congrArg some
  unfold Instructions.VERR_GPR16
  rw [lock]
  spec_run_until [Read_GPR => read z hz, Current_Mode => Selector.mode (here z hz).hw]
  refine (Verify.outside (srcAt z hz) true (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (16 : Int).toNat : Runtime.Bits 16) hn hl out).trans ?_
  refine congrArg (Prod.mk _) ?_
  refine (congrArg (fun t => Verify.flagged t 0) (stay z hz)).trans ?_
  obtain ⟨hf,hb,hg⟩ := same z hz
  exact Verify.zfHere b 0 z s hf hz.rip hb hg

private theorem verRRegE1 (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (gap : WordAt s.external.ram 0x1200018 0x00cf13000000ffff) (k : Nat) (rm : BitVec 3)
    (form : op.RunsForm k (Instructions.VERR_GPR16 (BitVec.add ip 2#64) c rm))
    (lock : c.lock_prefix_present = false)
    (hn : Is_Null_Segment_Selector (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (16 : Int).toNat : Runtime.Bits 16) = .ok false)
    (hl : Is_Local_Segment_Selector (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (16 : Int).toNat : Runtime.Bits 16) = .ok false)
    (hidx : Segment_Selector.Index (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (16 : Int).toNat : Runtime.Bits 16) = 1) :
    PathReplay i s := by
  have src : Selector.Source inst i s := ⟨d.hardware,d.ldtr,gap⟩
  have here (z : BusCpu) (hz : Prefix.Variant i s z) : Selector.Source inst i (afterFetches z k) :=
    (src.variant hz).transfer rfl rfl
  have srcAt (z : BusCpu) (hz : Prefix.Variant i s z) : Selector.Source inst i {afterFetches z k with Next_IP := BitVec.add ip 2#64} :=
    (here z hz).transfer rfl rfl
  have next : Canonical (BitVec.add ip 2#64) := Canonical.next (op.low d) (k := 2) (by decide)
  have read (z : BusCpu) (hz : Prefix.Variant i s z) :
      (Read_GPR (gprNumber c.rex_b4 c.rex_b3 rm) 16).run (afterFetches z k) =
        (.ok (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (16 : Int).toNat : Runtime.Bits 16),afterFetches z k) := by
    rw [readGPR_run _ _ _ (by decide) (by decide) (d.mode.after hz k),hz.gpr k]
  let b : Branch.Before := ⟨BitVec.add ip 2#64,(afterFetches s k).oracle,[]⟩
  have stay (z : BusCpu) (hz : Prefix.Variant i s z) : {afterFetches z k with Next_IP := BitVec.add ip 2#64} = b.start z := by
    obtain ⟨_,_,_,_,rfl⟩ := hz
    rfl
  have same (z : BusCpu) (hz : Prefix.Variant i s z) :
      z.RFLAGS = s.RFLAGS ∧ z.Branch_Taken = s.Branch_Taken ∧ z.GPR = s.GPR := by
    obtain ⟨_,_,_,_,rfl⟩ := hz
    exact ⟨rfl,rfl,rfl⟩
  refine op.zeroFlag d b.endIP next (oracleSkip b.oracle 336) ("load" :: b.events) 0 s.GPR ?_
  intro z hz
  rw [form z hz]
  apply congrArg some
  unfold Instructions.VERR_GPR16
  rw [lock]
  spec_run_until [Read_GPR => read z hz, Current_Mode => Selector.mode (here z hz).hw]
  refine (Verify.entry1R (srcAt z hz) (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (16 : Int).toNat : Runtime.Bits 16) hn hl hidx).trans ?_
  refine congrArg (Prod.mk _) ?_
  refine (congrArg (fun t => Verify.flagged (DescriptorRead.afterLinear t) 0) (stay z hz)).trans ?_
  obtain ⟨hf,hb,hg⟩ := same z hz
  exact Verify.zfRead b 0 z s hf hz.rip hb hg

private theorem verRRegE2 (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (gap : WordAt s.external.ram 0x1200018 0x00cf13000000ffff) (k : Nat) (rm : BitVec 3)
    (form : op.RunsForm k (Instructions.VERR_GPR16 (BitVec.add ip 2#64) c rm))
    (lock : c.lock_prefix_present = false)
    (hn : Is_Null_Segment_Selector (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (16 : Int).toNat : Runtime.Bits 16) = .ok false)
    (hl : Is_Local_Segment_Selector (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (16 : Int).toNat : Runtime.Bits 16) = .ok false)
    (hidx : Segment_Selector.Index (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (16 : Int).toNat : Runtime.Bits 16) = 2) :
    PathReplay i s := by
  have src : Selector.Source inst i s := ⟨d.hardware,d.ldtr,gap⟩
  have here (z : BusCpu) (hz : Prefix.Variant i s z) : Selector.Source inst i (afterFetches z k) :=
    (src.variant hz).transfer rfl rfl
  have srcAt (z : BusCpu) (hz : Prefix.Variant i s z) : Selector.Source inst i {afterFetches z k with Next_IP := BitVec.add ip 2#64} :=
    (here z hz).transfer rfl rfl
  have next : Canonical (BitVec.add ip 2#64) := Canonical.next (op.low d) (k := 2) (by decide)
  have read (z : BusCpu) (hz : Prefix.Variant i s z) :
      (Read_GPR (gprNumber c.rex_b4 c.rex_b3 rm) 16).run (afterFetches z k) =
        (.ok (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (16 : Int).toNat : Runtime.Bits 16),afterFetches z k) := by
    rw [readGPR_run _ _ _ (by decide) (by decide) (d.mode.after hz k),hz.gpr k]
  let b : Branch.Before := ⟨BitVec.add ip 2#64,(afterFetches s k).oracle,[]⟩
  have stay (z : BusCpu) (hz : Prefix.Variant i s z) : {afterFetches z k with Next_IP := BitVec.add ip 2#64} = b.start z := by
    obtain ⟨_,_,_,_,rfl⟩ := hz
    rfl
  have same (z : BusCpu) (hz : Prefix.Variant i s z) :
      z.RFLAGS = s.RFLAGS ∧ z.Branch_Taken = s.Branch_Taken ∧ z.GPR = s.GPR := by
    obtain ⟨_,_,_,_,rfl⟩ := hz
    exact ⟨rfl,rfl,rfl⟩
  refine op.zeroFlag d b.endIP next (oracleSkip b.oracle 336) ("load" :: b.events) 0 s.GPR ?_
  intro z hz
  rw [form z hz]
  apply congrArg some
  unfold Instructions.VERR_GPR16
  rw [lock]
  spec_run_until [Read_GPR => read z hz, Current_Mode => Selector.mode (here z hz).hw]
  refine (Verify.entry2R (srcAt z hz) (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (16 : Int).toNat : Runtime.Bits 16) hn hl hidx).trans ?_
  refine congrArg (Prod.mk _) ?_
  refine (congrArg (fun t => Verify.flagged (DescriptorRead.afterLinear t) 0) (stay z hz)).trans ?_
  obtain ⟨hf,hb,hg⟩ := same z hz
  exact Verify.zfRead b 0 z s hf hz.rip hb hg

private theorem verRRegE3 (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (gap : WordAt s.external.ram 0x1200018 0x00cf13000000ffff) (k : Nat) (rm : BitVec 3)
    (form : op.RunsForm k (Instructions.VERR_GPR16 (BitVec.add ip 2#64) c rm))
    (lock : c.lock_prefix_present = false)
    (hn : Is_Null_Segment_Selector (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (16 : Int).toNat : Runtime.Bits 16) = .ok false)
    (hl : Is_Local_Segment_Selector (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (16 : Int).toNat : Runtime.Bits 16) = .ok false)
    (hidx : Segment_Selector.Index (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (16 : Int).toNat : Runtime.Bits 16) = 3) :
    PathReplay i s := by
  have src : Selector.Source inst i s := ⟨d.hardware,d.ldtr,gap⟩
  have here (z : BusCpu) (hz : Prefix.Variant i s z) : Selector.Source inst i (afterFetches z k) :=
    (src.variant hz).transfer rfl rfl
  have srcAt (z : BusCpu) (hz : Prefix.Variant i s z) : Selector.Source inst i {afterFetches z k with Next_IP := BitVec.add ip 2#64} :=
    (here z hz).transfer rfl rfl
  have next : Canonical (BitVec.add ip 2#64) := Canonical.next (op.low d) (k := 2) (by decide)
  have read (z : BusCpu) (hz : Prefix.Variant i s z) :
      (Read_GPR (gprNumber c.rex_b4 c.rex_b3 rm) 16).run (afterFetches z k) =
        (.ok (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (16 : Int).toNat : Runtime.Bits 16),afterFetches z k) := by
    rw [readGPR_run _ _ _ (by decide) (by decide) (d.mode.after hz k),hz.gpr k]
  let b : Branch.Before := ⟨BitVec.add ip 2#64,(afterFetches s k).oracle,[]⟩
  have stay (z : BusCpu) (hz : Prefix.Variant i s z) : {afterFetches z k with Next_IP := BitVec.add ip 2#64} = b.start z := by
    obtain ⟨_,_,_,_,rfl⟩ := hz
    rfl
  have same (z : BusCpu) (hz : Prefix.Variant i s z) :
      z.RFLAGS = s.RFLAGS ∧ z.Branch_Taken = s.Branch_Taken ∧ z.GPR = s.GPR := by
    obtain ⟨_,_,_,_,rfl⟩ := hz
    exact ⟨rfl,rfl,rfl⟩
  refine op.zeroFlag d b.endIP next (oracleSkip b.oracle 336) ("load" :: b.events) 0 s.GPR ?_
  intro z hz
  rw [form z hz]
  apply congrArg some
  unfold Instructions.VERR_GPR16
  rw [lock]
  spec_run_until [Read_GPR => read z hz, Current_Mode => Selector.mode (here z hz).hw]
  refine (Verify.entry3R (srcAt z hz) (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (16 : Int).toNat : Runtime.Bits 16) hn hl hidx).trans ?_
  refine congrArg (Prod.mk _) ?_
  refine (congrArg (fun t => Verify.flagged (DescriptorRead.afterLinear t) 0) (stay z hz)).trans ?_
  obtain ⟨hf,hb,hg⟩ := same z hz
  exact Verify.zfRead b 0 z s hf hz.rip hb hg

private theorem verRRegE4 (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (gap : WordAt s.external.ram 0x1200018 0x00cf13000000ffff) (k : Nat) (rm : BitVec 3)
    (form : op.RunsForm k (Instructions.VERR_GPR16 (BitVec.add ip 2#64) c rm))
    (lock : c.lock_prefix_present = false)
    (hn : Is_Null_Segment_Selector (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (16 : Int).toNat : Runtime.Bits 16) = .ok false)
    (hl : Is_Local_Segment_Selector (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (16 : Int).toNat : Runtime.Bits 16) = .ok false)
    (hidx : Segment_Selector.Index (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (16 : Int).toNat : Runtime.Bits 16) = 4) :
    PathReplay i s := by
  have src : Selector.Source inst i s := ⟨d.hardware,d.ldtr,gap⟩
  have here (z : BusCpu) (hz : Prefix.Variant i s z) : Selector.Source inst i (afterFetches z k) :=
    (src.variant hz).transfer rfl rfl
  have srcAt (z : BusCpu) (hz : Prefix.Variant i s z) : Selector.Source inst i {afterFetches z k with Next_IP := BitVec.add ip 2#64} :=
    (here z hz).transfer rfl rfl
  have next : Canonical (BitVec.add ip 2#64) := Canonical.next (op.low d) (k := 2) (by decide)
  have read (z : BusCpu) (hz : Prefix.Variant i s z) :
      (Read_GPR (gprNumber c.rex_b4 c.rex_b3 rm) 16).run (afterFetches z k) =
        (.ok (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (16 : Int).toNat : Runtime.Bits 16),afterFetches z k) := by
    rw [readGPR_run _ _ _ (by decide) (by decide) (d.mode.after hz k),hz.gpr k]
  let b : Branch.Before := ⟨BitVec.add ip 2#64,(afterFetches s k).oracle,[]⟩
  have stay (z : BusCpu) (hz : Prefix.Variant i s z) : {afterFetches z k with Next_IP := BitVec.add ip 2#64} = b.start z := by
    obtain ⟨_,_,_,_,rfl⟩ := hz
    rfl
  have same (z : BusCpu) (hz : Prefix.Variant i s z) :
      z.RFLAGS = s.RFLAGS ∧ z.Branch_Taken = s.Branch_Taken ∧ z.GPR = s.GPR := by
    obtain ⟨_,_,_,_,rfl⟩ := hz
    exact ⟨rfl,rfl,rfl⟩
  refine op.zeroFlag d b.endIP next (oracleSkip b.oracle 336) ("load" :: b.events) 1 s.GPR ?_
  intro z hz
  rw [form z hz]
  apply congrArg some
  unfold Instructions.VERR_GPR16
  rw [lock]
  spec_run_until [Read_GPR => read z hz, Current_Mode => Selector.mode (here z hz).hw]
  refine (Verify.entry4R (srcAt z hz) (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (16 : Int).toNat : Runtime.Bits 16) hn hl hidx).trans ?_
  refine congrArg (Prod.mk _) ?_
  refine (congrArg (fun t => Verify.flagged (DescriptorRead.afterLinear t) 1) (stay z hz)).trans ?_
  obtain ⟨hf,hb,hg⟩ := same z hz
  exact Verify.zfRead b 1 z s hf hz.rip hb hg

private theorem verRRegE5 (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (gap : WordAt s.external.ram 0x1200018 0x00cf13000000ffff) (k : Nat) (rm : BitVec 3)
    (form : op.RunsForm k (Instructions.VERR_GPR16 (BitVec.add ip 2#64) c rm))
    (lock : c.lock_prefix_present = false)
    (hn : Is_Null_Segment_Selector (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (16 : Int).toNat : Runtime.Bits 16) = .ok false)
    (hl : Is_Local_Segment_Selector (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (16 : Int).toNat : Runtime.Bits 16) = .ok false)
    (hidx : Segment_Selector.Index (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (16 : Int).toNat : Runtime.Bits 16) = 5) :
    PathReplay i s := by
  have src : Selector.Source inst i s := ⟨d.hardware,d.ldtr,gap⟩
  have here (z : BusCpu) (hz : Prefix.Variant i s z) : Selector.Source inst i (afterFetches z k) :=
    (src.variant hz).transfer rfl rfl
  have srcAt (z : BusCpu) (hz : Prefix.Variant i s z) : Selector.Source inst i {afterFetches z k with Next_IP := BitVec.add ip 2#64} :=
    (here z hz).transfer rfl rfl
  have next : Canonical (BitVec.add ip 2#64) := Canonical.next (op.low d) (k := 2) (by decide)
  have read (z : BusCpu) (hz : Prefix.Variant i s z) :
      (Read_GPR (gprNumber c.rex_b4 c.rex_b3 rm) 16).run (afterFetches z k) =
        (.ok (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (16 : Int).toNat : Runtime.Bits 16),afterFetches z k) := by
    rw [readGPR_run _ _ _ (by decide) (by decide) (d.mode.after hz k),hz.gpr k]
  let b : Branch.Before := ⟨BitVec.add ip 2#64,(afterFetches s k).oracle,[]⟩
  have stay (z : BusCpu) (hz : Prefix.Variant i s z) : {afterFetches z k with Next_IP := BitVec.add ip 2#64} = b.start z := by
    obtain ⟨_,_,_,_,rfl⟩ := hz
    rfl
  have same (z : BusCpu) (hz : Prefix.Variant i s z) :
      z.RFLAGS = s.RFLAGS ∧ z.Branch_Taken = s.Branch_Taken ∧ z.GPR = s.GPR := by
    obtain ⟨_,_,_,_,rfl⟩ := hz
    exact ⟨rfl,rfl,rfl⟩
  refine op.zeroFlag d b.endIP next (oracleSkip b.oracle 336) ("load" :: b.events) 1 s.GPR ?_
  intro z hz
  rw [form z hz]
  apply congrArg some
  unfold Instructions.VERR_GPR16
  rw [lock]
  spec_run_until [Read_GPR => read z hz, Current_Mode => Selector.mode (here z hz).hw]
  refine (Verify.entry5R (srcAt z hz) (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (16 : Int).toNat : Runtime.Bits 16) hn hl hidx).trans ?_
  refine congrArg (Prod.mk _) ?_
  refine (congrArg (fun t => Verify.flagged (DescriptorRead.afterLinear t) 1) (stay z hz)).trans ?_
  obtain ⟨hf,hb,hg⟩ := same z hz
  exact Verify.zfRead b 1 z s hf hz.rip hb hg

private theorem verRRegE6 (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (gap : WordAt s.external.ram 0x1200018 0x00cf13000000ffff) (k : Nat) (rm : BitVec 3)
    (form : op.RunsForm k (Instructions.VERR_GPR16 (BitVec.add ip 2#64) c rm))
    (lock : c.lock_prefix_present = false)
    (hn : Is_Null_Segment_Selector (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (16 : Int).toNat : Runtime.Bits 16) = .ok false)
    (hl : Is_Local_Segment_Selector (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (16 : Int).toNat : Runtime.Bits 16) = .ok false)
    (hidx : Segment_Selector.Index (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (16 : Int).toNat : Runtime.Bits 16) = 6) :
    PathReplay i s := by
  have src : Selector.Source inst i s := ⟨d.hardware,d.ldtr,gap⟩
  have here (z : BusCpu) (hz : Prefix.Variant i s z) : Selector.Source inst i (afterFetches z k) :=
    (src.variant hz).transfer rfl rfl
  have srcAt (z : BusCpu) (hz : Prefix.Variant i s z) : Selector.Source inst i {afterFetches z k with Next_IP := BitVec.add ip 2#64} :=
    (here z hz).transfer rfl rfl
  have next : Canonical (BitVec.add ip 2#64) := Canonical.next (op.low d) (k := 2) (by decide)
  have read (z : BusCpu) (hz : Prefix.Variant i s z) :
      (Read_GPR (gprNumber c.rex_b4 c.rex_b3 rm) 16).run (afterFetches z k) =
        (.ok (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (16 : Int).toNat : Runtime.Bits 16),afterFetches z k) := by
    rw [readGPR_run _ _ _ (by decide) (by decide) (d.mode.after hz k),hz.gpr k]
  let b : Branch.Before := ⟨BitVec.add ip 2#64,(afterFetches s k).oracle,[]⟩
  have stay (z : BusCpu) (hz : Prefix.Variant i s z) : {afterFetches z k with Next_IP := BitVec.add ip 2#64} = b.start z := by
    obtain ⟨_,_,_,_,rfl⟩ := hz
    rfl
  have same (z : BusCpu) (hz : Prefix.Variant i s z) :
      z.RFLAGS = s.RFLAGS ∧ z.Branch_Taken = s.Branch_Taken ∧ z.GPR = s.GPR := by
    obtain ⟨_,_,_,_,rfl⟩ := hz
    exact ⟨rfl,rfl,rfl⟩
  refine op.zeroFlag d b.endIP next (oracleSkip b.oracle 336) ("load" :: b.events) 0 s.GPR ?_
  intro z hz
  rw [form z hz]
  apply congrArg some
  unfold Instructions.VERR_GPR16
  rw [lock]
  spec_run_until [Read_GPR => read z hz, Current_Mode => Selector.mode (here z hz).hw]
  refine (Verify.entry6R (srcAt z hz) (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (16 : Int).toNat : Runtime.Bits 16) hn hl hidx).trans ?_
  refine congrArg (Prod.mk _) ?_
  refine (congrArg (fun t => Verify.flagged (DescriptorRead.afterLinear t) 0) (stay z hz)).trans ?_
  obtain ⟨hf,hb,hg⟩ := same z hz
  exact Verify.zfRead b 0 z s hf hz.rip hb hg

private theorem verRRegE7 (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (gap : WordAt s.external.ram 0x1200018 0x00cf13000000ffff) (k : Nat) (rm : BitVec 3)
    (form : op.RunsForm k (Instructions.VERR_GPR16 (BitVec.add ip 2#64) c rm))
    (lock : c.lock_prefix_present = false)
    (hn : Is_Null_Segment_Selector (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (16 : Int).toNat : Runtime.Bits 16) = .ok false)
    (hl : Is_Local_Segment_Selector (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (16 : Int).toNat : Runtime.Bits 16) = .ok false)
    (hidx : Segment_Selector.Index (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (16 : Int).toNat : Runtime.Bits 16) = 7) :
    PathReplay i s := by
  have src : Selector.Source inst i s := ⟨d.hardware,d.ldtr,gap⟩
  have here (z : BusCpu) (hz : Prefix.Variant i s z) : Selector.Source inst i (afterFetches z k) :=
    (src.variant hz).transfer rfl rfl
  have srcAt (z : BusCpu) (hz : Prefix.Variant i s z) : Selector.Source inst i {afterFetches z k with Next_IP := BitVec.add ip 2#64} :=
    (here z hz).transfer rfl rfl
  have next : Canonical (BitVec.add ip 2#64) := Canonical.next (op.low d) (k := 2) (by decide)
  have read (z : BusCpu) (hz : Prefix.Variant i s z) :
      (Read_GPR (gprNumber c.rex_b4 c.rex_b3 rm) 16).run (afterFetches z k) =
        (.ok (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (16 : Int).toNat : Runtime.Bits 16),afterFetches z k) := by
    rw [readGPR_run _ _ _ (by decide) (by decide) (d.mode.after hz k),hz.gpr k]
  let b : Branch.Before := ⟨BitVec.add ip 2#64,(afterFetches s k).oracle,[]⟩
  have stay (z : BusCpu) (hz : Prefix.Variant i s z) : {afterFetches z k with Next_IP := BitVec.add ip 2#64} = b.start z := by
    obtain ⟨_,_,_,_,rfl⟩ := hz
    rfl
  have same (z : BusCpu) (hz : Prefix.Variant i s z) :
      z.RFLAGS = s.RFLAGS ∧ z.Branch_Taken = s.Branch_Taken ∧ z.GPR = s.GPR := by
    obtain ⟨_,_,_,_,rfl⟩ := hz
    exact ⟨rfl,rfl,rfl⟩
  refine op.zeroFlag d b.endIP next (oracleSkip b.oracle 336) ("load" :: b.events) 0 s.GPR ?_
  intro z hz
  rw [form z hz]
  apply congrArg some
  unfold Instructions.VERR_GPR16
  rw [lock]
  spec_run_until [Read_GPR => read z hz, Current_Mode => Selector.mode (here z hz).hw]
  refine (Verify.entry7R (srcAt z hz) (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (16 : Int).toNat : Runtime.Bits 16) hn hl hidx).trans ?_
  refine congrArg (Prod.mk _) ?_
  refine (congrArg (fun t => Verify.flagged (DescriptorRead.afterLinear t) 0) (stay z hz)).trans ?_
  obtain ⟨hf,hb,hg⟩ := same z hz
  exact Verify.zfRead b 0 z s hf hz.rip hb hg

theorem Opcode.verRRegister (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (gap : WordAt s.external.ram 0x1200018 0x00cf13000000ffff) (k : Nat) (rm : BitVec 3)
    (form : op.RunsForm k (Instructions.VERR_GPR16 (BitVec.add ip 2#64) c rm)) : PathReplay i s := by
  have read (z : BusCpu) (hz : Prefix.Variant i s z) :
      (Read_GPR (gprNumber c.rex_b4 c.rex_b3 rm) 16).run (afterFetches z k) =
        (.ok (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (16 : Int).toNat : Runtime.Bits 16),afterFetches z k) := by
    rw [readGPR_run _ _ _ (by decide) (by decide) (d.mode.after hz k),hz.gpr k]
  cases lock : c.lock_prefix_present
  case true =>
    refine op.locked d k ?_
    intro z hz
    rw [form z hz]
    apply congrArg some
    unfold Instructions.VERR_GPR16
    rw [lock]
    spec_run_until [Read_GPR => read z hz]
  case false =>
    rcases Lar.classify (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (16 : Int).toNat : Runtime.Bits 16) with
      hn | ⟨hn,hl⟩ | ⟨hn,hl,out⟩ | ⟨hn,hl,hidx|hidx|hidx|hidx|hidx|hidx|hidx⟩
    · exact verRRegNull op d gap k rm form lock hn
    · exact verRRegLdt op d gap k rm form lock hn hl
    · exact verRRegOutside op d gap k rm form lock hn hl out
    · exact verRRegE1 op d gap k rm form lock hn hl hidx
    · exact verRRegE2 op d gap k rm form lock hn hl hidx
    · exact verRRegE3 op d gap k rm form lock hn hl hidx
    · exact verRRegE4 op d gap k rm form lock hn hl hidx
    · exact verRRegE5 op d gap k rm form lock hn hl hidx
    · exact verRRegE6 op d gap k rm form lock hn hl hidx
    · exact verRRegE7 op d gap k rm form lock hn hl hidx

private theorem verWRegNull (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (gap : WordAt s.external.ram 0x1200018 0x00cf13000000ffff) (k : Nat) (rm : BitVec 3)
    (form : op.RunsForm k (Instructions.VERW_GPR16 (BitVec.add ip 2#64) c rm))
    (lock : c.lock_prefix_present = false)
    (hn : Is_Null_Segment_Selector (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (16 : Int).toNat : Runtime.Bits 16) = .ok true) :
    PathReplay i s := by
  have src : Selector.Source inst i s := ⟨d.hardware,d.ldtr,gap⟩
  have here (z : BusCpu) (hz : Prefix.Variant i s z) : Selector.Source inst i (afterFetches z k) :=
    (src.variant hz).transfer rfl rfl
  have srcAt (z : BusCpu) (hz : Prefix.Variant i s z) : Selector.Source inst i {afterFetches z k with Next_IP := BitVec.add ip 2#64} :=
    (here z hz).transfer rfl rfl
  have next : Canonical (BitVec.add ip 2#64) := Canonical.next (op.low d) (k := 2) (by decide)
  have read (z : BusCpu) (hz : Prefix.Variant i s z) :
      (Read_GPR (gprNumber c.rex_b4 c.rex_b3 rm) 16).run (afterFetches z k) =
        (.ok (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (16 : Int).toNat : Runtime.Bits 16),afterFetches z k) := by
    rw [readGPR_run _ _ _ (by decide) (by decide) (d.mode.after hz k),hz.gpr k]
  let b : Branch.Before := ⟨BitVec.add ip 2#64,(afterFetches s k).oracle,[]⟩
  have stay (z : BusCpu) (hz : Prefix.Variant i s z) : {afterFetches z k with Next_IP := BitVec.add ip 2#64} = b.start z := by
    obtain ⟨_,_,_,_,rfl⟩ := hz
    rfl
  have same (z : BusCpu) (hz : Prefix.Variant i s z) :
      z.RFLAGS = s.RFLAGS ∧ z.Branch_Taken = s.Branch_Taken ∧ z.GPR = s.GPR := by
    obtain ⟨_,_,_,_,rfl⟩ := hz
    exact ⟨rfl,rfl,rfl⟩
  refine op.zeroFlag d b.endIP next b.oracle b.events 0 s.GPR ?_
  intro z hz
  rw [form z hz]
  apply congrArg some
  unfold Instructions.VERW_GPR16
  rw [lock]
  spec_run [Read_GPR => read z hz, Current_Mode => Selector.mode (here z hz).hw]
  refine (Verify.null (srcAt z hz) false (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (16 : Int).toNat : Runtime.Bits 16) hn).trans ?_
  refine congrArg (Prod.mk _) ?_
  refine (congrArg (fun t => Verify.flagged t 0) (stay z hz)).trans ?_
  obtain ⟨hf,hb,hg⟩ := same z hz
  exact Verify.zfHere b 0 z s hf hz.rip hb hg

private theorem verWRegLdt (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (gap : WordAt s.external.ram 0x1200018 0x00cf13000000ffff) (k : Nat) (rm : BitVec 3)
    (form : op.RunsForm k (Instructions.VERW_GPR16 (BitVec.add ip 2#64) c rm))
    (lock : c.lock_prefix_present = false)
    (hn : Is_Null_Segment_Selector (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (16 : Int).toNat : Runtime.Bits 16) = .ok false)
    (hl : Is_Local_Segment_Selector (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (16 : Int).toNat : Runtime.Bits 16) = .ok true) :
    PathReplay i s := by
  have src : Selector.Source inst i s := ⟨d.hardware,d.ldtr,gap⟩
  have here (z : BusCpu) (hz : Prefix.Variant i s z) : Selector.Source inst i (afterFetches z k) :=
    (src.variant hz).transfer rfl rfl
  have srcAt (z : BusCpu) (hz : Prefix.Variant i s z) : Selector.Source inst i {afterFetches z k with Next_IP := BitVec.add ip 2#64} :=
    (here z hz).transfer rfl rfl
  have next : Canonical (BitVec.add ip 2#64) := Canonical.next (op.low d) (k := 2) (by decide)
  have read (z : BusCpu) (hz : Prefix.Variant i s z) :
      (Read_GPR (gprNumber c.rex_b4 c.rex_b3 rm) 16).run (afterFetches z k) =
        (.ok (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (16 : Int).toNat : Runtime.Bits 16),afterFetches z k) := by
    rw [readGPR_run _ _ _ (by decide) (by decide) (d.mode.after hz k),hz.gpr k]
  let b : Branch.Before := ⟨BitVec.add ip 2#64,(afterFetches s k).oracle,[]⟩
  have stay (z : BusCpu) (hz : Prefix.Variant i s z) : {afterFetches z k with Next_IP := BitVec.add ip 2#64} = b.start z := by
    obtain ⟨_,_,_,_,rfl⟩ := hz
    rfl
  have same (z : BusCpu) (hz : Prefix.Variant i s z) :
      z.RFLAGS = s.RFLAGS ∧ z.Branch_Taken = s.Branch_Taken ∧ z.GPR = s.GPR := by
    obtain ⟨_,_,_,_,rfl⟩ := hz
    exact ⟨rfl,rfl,rfl⟩
  refine op.zeroFlag d b.endIP next b.oracle b.events 0 s.GPR ?_
  intro z hz
  rw [form z hz]
  apply congrArg some
  unfold Instructions.VERW_GPR16
  rw [lock]
  spec_run_until [Read_GPR => read z hz, Current_Mode => Selector.mode (here z hz).hw]
  refine (Verify.ldt (srcAt z hz) false (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (16 : Int).toNat : Runtime.Bits 16) hn hl).trans ?_
  refine congrArg (Prod.mk _) ?_
  refine (congrArg (fun t => Verify.flagged t 0) (stay z hz)).trans ?_
  obtain ⟨hf,hb,hg⟩ := same z hz
  exact Verify.zfHere b 0 z s hf hz.rip hb hg

private theorem verWRegOutside (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (gap : WordAt s.external.ram 0x1200018 0x00cf13000000ffff) (k : Nat) (rm : BitVec 3)
    (form : op.RunsForm k (Instructions.VERW_GPR16 (BitVec.add ip 2#64) c rm))
    (lock : c.lock_prefix_present = false)
    (hn : Is_Null_Segment_Selector (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (16 : Int).toNat : Runtime.Bits 16) = .ok false)
    (hl : Is_Local_Segment_Selector (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (16 : Int).toNat : Runtime.Bits 16) = .ok false)
    (out : ¬ DescriptorRead.descriptorOffset (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (16 : Int).toNat : Runtime.Bits 16) + 8 ≤ 64) :
    PathReplay i s := by
  have src : Selector.Source inst i s := ⟨d.hardware,d.ldtr,gap⟩
  have here (z : BusCpu) (hz : Prefix.Variant i s z) : Selector.Source inst i (afterFetches z k) :=
    (src.variant hz).transfer rfl rfl
  have srcAt (z : BusCpu) (hz : Prefix.Variant i s z) : Selector.Source inst i {afterFetches z k with Next_IP := BitVec.add ip 2#64} :=
    (here z hz).transfer rfl rfl
  have next : Canonical (BitVec.add ip 2#64) := Canonical.next (op.low d) (k := 2) (by decide)
  have read (z : BusCpu) (hz : Prefix.Variant i s z) :
      (Read_GPR (gprNumber c.rex_b4 c.rex_b3 rm) 16).run (afterFetches z k) =
        (.ok (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (16 : Int).toNat : Runtime.Bits 16),afterFetches z k) := by
    rw [readGPR_run _ _ _ (by decide) (by decide) (d.mode.after hz k),hz.gpr k]
  let b : Branch.Before := ⟨BitVec.add ip 2#64,(afterFetches s k).oracle,[]⟩
  have stay (z : BusCpu) (hz : Prefix.Variant i s z) : {afterFetches z k with Next_IP := BitVec.add ip 2#64} = b.start z := by
    obtain ⟨_,_,_,_,rfl⟩ := hz
    rfl
  have same (z : BusCpu) (hz : Prefix.Variant i s z) :
      z.RFLAGS = s.RFLAGS ∧ z.Branch_Taken = s.Branch_Taken ∧ z.GPR = s.GPR := by
    obtain ⟨_,_,_,_,rfl⟩ := hz
    exact ⟨rfl,rfl,rfl⟩
  refine op.zeroFlag d b.endIP next b.oracle b.events 0 s.GPR ?_
  intro z hz
  rw [form z hz]
  apply congrArg some
  unfold Instructions.VERW_GPR16
  rw [lock]
  spec_run_until [Read_GPR => read z hz, Current_Mode => Selector.mode (here z hz).hw]
  refine (Verify.outside (srcAt z hz) false (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (16 : Int).toNat : Runtime.Bits 16) hn hl out).trans ?_
  refine congrArg (Prod.mk _) ?_
  refine (congrArg (fun t => Verify.flagged t 0) (stay z hz)).trans ?_
  obtain ⟨hf,hb,hg⟩ := same z hz
  exact Verify.zfHere b 0 z s hf hz.rip hb hg

private theorem verWRegE1 (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (gap : WordAt s.external.ram 0x1200018 0x00cf13000000ffff) (k : Nat) (rm : BitVec 3)
    (form : op.RunsForm k (Instructions.VERW_GPR16 (BitVec.add ip 2#64) c rm))
    (lock : c.lock_prefix_present = false)
    (hn : Is_Null_Segment_Selector (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (16 : Int).toNat : Runtime.Bits 16) = .ok false)
    (hl : Is_Local_Segment_Selector (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (16 : Int).toNat : Runtime.Bits 16) = .ok false)
    (hidx : Segment_Selector.Index (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (16 : Int).toNat : Runtime.Bits 16) = 1) :
    PathReplay i s := by
  have src : Selector.Source inst i s := ⟨d.hardware,d.ldtr,gap⟩
  have here (z : BusCpu) (hz : Prefix.Variant i s z) : Selector.Source inst i (afterFetches z k) :=
    (src.variant hz).transfer rfl rfl
  have srcAt (z : BusCpu) (hz : Prefix.Variant i s z) : Selector.Source inst i {afterFetches z k with Next_IP := BitVec.add ip 2#64} :=
    (here z hz).transfer rfl rfl
  have next : Canonical (BitVec.add ip 2#64) := Canonical.next (op.low d) (k := 2) (by decide)
  have read (z : BusCpu) (hz : Prefix.Variant i s z) :
      (Read_GPR (gprNumber c.rex_b4 c.rex_b3 rm) 16).run (afterFetches z k) =
        (.ok (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (16 : Int).toNat : Runtime.Bits 16),afterFetches z k) := by
    rw [readGPR_run _ _ _ (by decide) (by decide) (d.mode.after hz k),hz.gpr k]
  let b : Branch.Before := ⟨BitVec.add ip 2#64,(afterFetches s k).oracle,[]⟩
  have stay (z : BusCpu) (hz : Prefix.Variant i s z) : {afterFetches z k with Next_IP := BitVec.add ip 2#64} = b.start z := by
    obtain ⟨_,_,_,_,rfl⟩ := hz
    rfl
  have same (z : BusCpu) (hz : Prefix.Variant i s z) :
      z.RFLAGS = s.RFLAGS ∧ z.Branch_Taken = s.Branch_Taken ∧ z.GPR = s.GPR := by
    obtain ⟨_,_,_,_,rfl⟩ := hz
    exact ⟨rfl,rfl,rfl⟩
  refine op.zeroFlag d b.endIP next (oracleSkip b.oracle 336) ("load" :: b.events) 0 s.GPR ?_
  intro z hz
  rw [form z hz]
  apply congrArg some
  unfold Instructions.VERW_GPR16
  rw [lock]
  spec_run_until [Read_GPR => read z hz, Current_Mode => Selector.mode (here z hz).hw]
  refine (Verify.entry1W (srcAt z hz) (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (16 : Int).toNat : Runtime.Bits 16) hn hl hidx).trans ?_
  refine congrArg (Prod.mk _) ?_
  refine (congrArg (fun t => Verify.flagged (DescriptorRead.afterLinear t) 0) (stay z hz)).trans ?_
  obtain ⟨hf,hb,hg⟩ := same z hz
  exact Verify.zfRead b 0 z s hf hz.rip hb hg

private theorem verWRegE2 (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (gap : WordAt s.external.ram 0x1200018 0x00cf13000000ffff) (k : Nat) (rm : BitVec 3)
    (form : op.RunsForm k (Instructions.VERW_GPR16 (BitVec.add ip 2#64) c rm))
    (lock : c.lock_prefix_present = false)
    (hn : Is_Null_Segment_Selector (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (16 : Int).toNat : Runtime.Bits 16) = .ok false)
    (hl : Is_Local_Segment_Selector (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (16 : Int).toNat : Runtime.Bits 16) = .ok false)
    (hidx : Segment_Selector.Index (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (16 : Int).toNat : Runtime.Bits 16) = 2) :
    PathReplay i s := by
  have src : Selector.Source inst i s := ⟨d.hardware,d.ldtr,gap⟩
  have here (z : BusCpu) (hz : Prefix.Variant i s z) : Selector.Source inst i (afterFetches z k) :=
    (src.variant hz).transfer rfl rfl
  have srcAt (z : BusCpu) (hz : Prefix.Variant i s z) : Selector.Source inst i {afterFetches z k with Next_IP := BitVec.add ip 2#64} :=
    (here z hz).transfer rfl rfl
  have next : Canonical (BitVec.add ip 2#64) := Canonical.next (op.low d) (k := 2) (by decide)
  have read (z : BusCpu) (hz : Prefix.Variant i s z) :
      (Read_GPR (gprNumber c.rex_b4 c.rex_b3 rm) 16).run (afterFetches z k) =
        (.ok (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (16 : Int).toNat : Runtime.Bits 16),afterFetches z k) := by
    rw [readGPR_run _ _ _ (by decide) (by decide) (d.mode.after hz k),hz.gpr k]
  let b : Branch.Before := ⟨BitVec.add ip 2#64,(afterFetches s k).oracle,[]⟩
  have stay (z : BusCpu) (hz : Prefix.Variant i s z) : {afterFetches z k with Next_IP := BitVec.add ip 2#64} = b.start z := by
    obtain ⟨_,_,_,_,rfl⟩ := hz
    rfl
  have same (z : BusCpu) (hz : Prefix.Variant i s z) :
      z.RFLAGS = s.RFLAGS ∧ z.Branch_Taken = s.Branch_Taken ∧ z.GPR = s.GPR := by
    obtain ⟨_,_,_,_,rfl⟩ := hz
    exact ⟨rfl,rfl,rfl⟩
  refine op.zeroFlag d b.endIP next (oracleSkip b.oracle 336) ("load" :: b.events) 0 s.GPR ?_
  intro z hz
  rw [form z hz]
  apply congrArg some
  unfold Instructions.VERW_GPR16
  rw [lock]
  spec_run_until [Read_GPR => read z hz, Current_Mode => Selector.mode (here z hz).hw]
  refine (Verify.entry2W (srcAt z hz) (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (16 : Int).toNat : Runtime.Bits 16) hn hl hidx).trans ?_
  refine congrArg (Prod.mk _) ?_
  refine (congrArg (fun t => Verify.flagged (DescriptorRead.afterLinear t) 0) (stay z hz)).trans ?_
  obtain ⟨hf,hb,hg⟩ := same z hz
  exact Verify.zfRead b 0 z s hf hz.rip hb hg

private theorem verWRegE3 (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (gap : WordAt s.external.ram 0x1200018 0x00cf13000000ffff) (k : Nat) (rm : BitVec 3)
    (form : op.RunsForm k (Instructions.VERW_GPR16 (BitVec.add ip 2#64) c rm))
    (lock : c.lock_prefix_present = false)
    (hn : Is_Null_Segment_Selector (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (16 : Int).toNat : Runtime.Bits 16) = .ok false)
    (hl : Is_Local_Segment_Selector (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (16 : Int).toNat : Runtime.Bits 16) = .ok false)
    (hidx : Segment_Selector.Index (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (16 : Int).toNat : Runtime.Bits 16) = 3) :
    PathReplay i s := by
  have src : Selector.Source inst i s := ⟨d.hardware,d.ldtr,gap⟩
  have here (z : BusCpu) (hz : Prefix.Variant i s z) : Selector.Source inst i (afterFetches z k) :=
    (src.variant hz).transfer rfl rfl
  have srcAt (z : BusCpu) (hz : Prefix.Variant i s z) : Selector.Source inst i {afterFetches z k with Next_IP := BitVec.add ip 2#64} :=
    (here z hz).transfer rfl rfl
  have next : Canonical (BitVec.add ip 2#64) := Canonical.next (op.low d) (k := 2) (by decide)
  have read (z : BusCpu) (hz : Prefix.Variant i s z) :
      (Read_GPR (gprNumber c.rex_b4 c.rex_b3 rm) 16).run (afterFetches z k) =
        (.ok (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (16 : Int).toNat : Runtime.Bits 16),afterFetches z k) := by
    rw [readGPR_run _ _ _ (by decide) (by decide) (d.mode.after hz k),hz.gpr k]
  let b : Branch.Before := ⟨BitVec.add ip 2#64,(afterFetches s k).oracle,[]⟩
  have stay (z : BusCpu) (hz : Prefix.Variant i s z) : {afterFetches z k with Next_IP := BitVec.add ip 2#64} = b.start z := by
    obtain ⟨_,_,_,_,rfl⟩ := hz
    rfl
  have same (z : BusCpu) (hz : Prefix.Variant i s z) :
      z.RFLAGS = s.RFLAGS ∧ z.Branch_Taken = s.Branch_Taken ∧ z.GPR = s.GPR := by
    obtain ⟨_,_,_,_,rfl⟩ := hz
    exact ⟨rfl,rfl,rfl⟩
  refine op.zeroFlag d b.endIP next (oracleSkip b.oracle 336) ("load" :: b.events) 0 s.GPR ?_
  intro z hz
  rw [form z hz]
  apply congrArg some
  unfold Instructions.VERW_GPR16
  rw [lock]
  spec_run_until [Read_GPR => read z hz, Current_Mode => Selector.mode (here z hz).hw]
  refine (Verify.entry3W (srcAt z hz) (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (16 : Int).toNat : Runtime.Bits 16) hn hl hidx).trans ?_
  refine congrArg (Prod.mk _) ?_
  refine (congrArg (fun t => Verify.flagged (DescriptorRead.afterLinear t) 0) (stay z hz)).trans ?_
  obtain ⟨hf,hb,hg⟩ := same z hz
  exact Verify.zfRead b 0 z s hf hz.rip hb hg

private theorem verWRegE4 (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (gap : WordAt s.external.ram 0x1200018 0x00cf13000000ffff) (k : Nat) (rm : BitVec 3)
    (form : op.RunsForm k (Instructions.VERW_GPR16 (BitVec.add ip 2#64) c rm))
    (lock : c.lock_prefix_present = false)
    (hn : Is_Null_Segment_Selector (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (16 : Int).toNat : Runtime.Bits 16) = .ok false)
    (hl : Is_Local_Segment_Selector (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (16 : Int).toNat : Runtime.Bits 16) = .ok false)
    (hidx : Segment_Selector.Index (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (16 : Int).toNat : Runtime.Bits 16) = 4) :
    PathReplay i s := by
  have src : Selector.Source inst i s := ⟨d.hardware,d.ldtr,gap⟩
  have here (z : BusCpu) (hz : Prefix.Variant i s z) : Selector.Source inst i (afterFetches z k) :=
    (src.variant hz).transfer rfl rfl
  have srcAt (z : BusCpu) (hz : Prefix.Variant i s z) : Selector.Source inst i {afterFetches z k with Next_IP := BitVec.add ip 2#64} :=
    (here z hz).transfer rfl rfl
  have next : Canonical (BitVec.add ip 2#64) := Canonical.next (op.low d) (k := 2) (by decide)
  have read (z : BusCpu) (hz : Prefix.Variant i s z) :
      (Read_GPR (gprNumber c.rex_b4 c.rex_b3 rm) 16).run (afterFetches z k) =
        (.ok (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (16 : Int).toNat : Runtime.Bits 16),afterFetches z k) := by
    rw [readGPR_run _ _ _ (by decide) (by decide) (d.mode.after hz k),hz.gpr k]
  let b : Branch.Before := ⟨BitVec.add ip 2#64,(afterFetches s k).oracle,[]⟩
  have stay (z : BusCpu) (hz : Prefix.Variant i s z) : {afterFetches z k with Next_IP := BitVec.add ip 2#64} = b.start z := by
    obtain ⟨_,_,_,_,rfl⟩ := hz
    rfl
  have same (z : BusCpu) (hz : Prefix.Variant i s z) :
      z.RFLAGS = s.RFLAGS ∧ z.Branch_Taken = s.Branch_Taken ∧ z.GPR = s.GPR := by
    obtain ⟨_,_,_,_,rfl⟩ := hz
    exact ⟨rfl,rfl,rfl⟩
  refine op.zeroFlag d b.endIP next (oracleSkip b.oracle 336) ("load" :: b.events) 1 s.GPR ?_
  intro z hz
  rw [form z hz]
  apply congrArg some
  unfold Instructions.VERW_GPR16
  rw [lock]
  spec_run_until [Read_GPR => read z hz, Current_Mode => Selector.mode (here z hz).hw]
  refine (Verify.entry4W (srcAt z hz) (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (16 : Int).toNat : Runtime.Bits 16) hn hl hidx).trans ?_
  refine congrArg (Prod.mk _) ?_
  refine (congrArg (fun t => Verify.flagged (DescriptorRead.afterLinear t) 1) (stay z hz)).trans ?_
  obtain ⟨hf,hb,hg⟩ := same z hz
  exact Verify.zfRead b 1 z s hf hz.rip hb hg

private theorem verWRegE5 (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (gap : WordAt s.external.ram 0x1200018 0x00cf13000000ffff) (k : Nat) (rm : BitVec 3)
    (form : op.RunsForm k (Instructions.VERW_GPR16 (BitVec.add ip 2#64) c rm))
    (lock : c.lock_prefix_present = false)
    (hn : Is_Null_Segment_Selector (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (16 : Int).toNat : Runtime.Bits 16) = .ok false)
    (hl : Is_Local_Segment_Selector (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (16 : Int).toNat : Runtime.Bits 16) = .ok false)
    (hidx : Segment_Selector.Index (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (16 : Int).toNat : Runtime.Bits 16) = 5) :
    PathReplay i s := by
  have src : Selector.Source inst i s := ⟨d.hardware,d.ldtr,gap⟩
  have here (z : BusCpu) (hz : Prefix.Variant i s z) : Selector.Source inst i (afterFetches z k) :=
    (src.variant hz).transfer rfl rfl
  have srcAt (z : BusCpu) (hz : Prefix.Variant i s z) : Selector.Source inst i {afterFetches z k with Next_IP := BitVec.add ip 2#64} :=
    (here z hz).transfer rfl rfl
  have next : Canonical (BitVec.add ip 2#64) := Canonical.next (op.low d) (k := 2) (by decide)
  have read (z : BusCpu) (hz : Prefix.Variant i s z) :
      (Read_GPR (gprNumber c.rex_b4 c.rex_b3 rm) 16).run (afterFetches z k) =
        (.ok (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (16 : Int).toNat : Runtime.Bits 16),afterFetches z k) := by
    rw [readGPR_run _ _ _ (by decide) (by decide) (d.mode.after hz k),hz.gpr k]
  let b : Branch.Before := ⟨BitVec.add ip 2#64,(afterFetches s k).oracle,[]⟩
  have stay (z : BusCpu) (hz : Prefix.Variant i s z) : {afterFetches z k with Next_IP := BitVec.add ip 2#64} = b.start z := by
    obtain ⟨_,_,_,_,rfl⟩ := hz
    rfl
  have same (z : BusCpu) (hz : Prefix.Variant i s z) :
      z.RFLAGS = s.RFLAGS ∧ z.Branch_Taken = s.Branch_Taken ∧ z.GPR = s.GPR := by
    obtain ⟨_,_,_,_,rfl⟩ := hz
    exact ⟨rfl,rfl,rfl⟩
  refine op.zeroFlag d b.endIP next (oracleSkip b.oracle 336) ("load" :: b.events) 0 s.GPR ?_
  intro z hz
  rw [form z hz]
  apply congrArg some
  unfold Instructions.VERW_GPR16
  rw [lock]
  spec_run_until [Read_GPR => read z hz, Current_Mode => Selector.mode (here z hz).hw]
  refine (Verify.entry5W (srcAt z hz) (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (16 : Int).toNat : Runtime.Bits 16) hn hl hidx).trans ?_
  refine congrArg (Prod.mk _) ?_
  refine (congrArg (fun t => Verify.flagged (DescriptorRead.afterLinear t) 0) (stay z hz)).trans ?_
  obtain ⟨hf,hb,hg⟩ := same z hz
  exact Verify.zfRead b 0 z s hf hz.rip hb hg

private theorem verWRegE6 (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (gap : WordAt s.external.ram 0x1200018 0x00cf13000000ffff) (k : Nat) (rm : BitVec 3)
    (form : op.RunsForm k (Instructions.VERW_GPR16 (BitVec.add ip 2#64) c rm))
    (lock : c.lock_prefix_present = false)
    (hn : Is_Null_Segment_Selector (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (16 : Int).toNat : Runtime.Bits 16) = .ok false)
    (hl : Is_Local_Segment_Selector (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (16 : Int).toNat : Runtime.Bits 16) = .ok false)
    (hidx : Segment_Selector.Index (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (16 : Int).toNat : Runtime.Bits 16) = 6) :
    PathReplay i s := by
  have src : Selector.Source inst i s := ⟨d.hardware,d.ldtr,gap⟩
  have here (z : BusCpu) (hz : Prefix.Variant i s z) : Selector.Source inst i (afterFetches z k) :=
    (src.variant hz).transfer rfl rfl
  have srcAt (z : BusCpu) (hz : Prefix.Variant i s z) : Selector.Source inst i {afterFetches z k with Next_IP := BitVec.add ip 2#64} :=
    (here z hz).transfer rfl rfl
  have next : Canonical (BitVec.add ip 2#64) := Canonical.next (op.low d) (k := 2) (by decide)
  have read (z : BusCpu) (hz : Prefix.Variant i s z) :
      (Read_GPR (gprNumber c.rex_b4 c.rex_b3 rm) 16).run (afterFetches z k) =
        (.ok (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (16 : Int).toNat : Runtime.Bits 16),afterFetches z k) := by
    rw [readGPR_run _ _ _ (by decide) (by decide) (d.mode.after hz k),hz.gpr k]
  let b : Branch.Before := ⟨BitVec.add ip 2#64,(afterFetches s k).oracle,[]⟩
  have stay (z : BusCpu) (hz : Prefix.Variant i s z) : {afterFetches z k with Next_IP := BitVec.add ip 2#64} = b.start z := by
    obtain ⟨_,_,_,_,rfl⟩ := hz
    rfl
  have same (z : BusCpu) (hz : Prefix.Variant i s z) :
      z.RFLAGS = s.RFLAGS ∧ z.Branch_Taken = s.Branch_Taken ∧ z.GPR = s.GPR := by
    obtain ⟨_,_,_,_,rfl⟩ := hz
    exact ⟨rfl,rfl,rfl⟩
  refine op.zeroFlag d b.endIP next (oracleSkip b.oracle 336) ("load" :: b.events) 0 s.GPR ?_
  intro z hz
  rw [form z hz]
  apply congrArg some
  unfold Instructions.VERW_GPR16
  rw [lock]
  spec_run_until [Read_GPR => read z hz, Current_Mode => Selector.mode (here z hz).hw]
  refine (Verify.entry6W (srcAt z hz) (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (16 : Int).toNat : Runtime.Bits 16) hn hl hidx).trans ?_
  refine congrArg (Prod.mk _) ?_
  refine (congrArg (fun t => Verify.flagged (DescriptorRead.afterLinear t) 0) (stay z hz)).trans ?_
  obtain ⟨hf,hb,hg⟩ := same z hz
  exact Verify.zfRead b 0 z s hf hz.rip hb hg

private theorem verWRegE7 (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (gap : WordAt s.external.ram 0x1200018 0x00cf13000000ffff) (k : Nat) (rm : BitVec 3)
    (form : op.RunsForm k (Instructions.VERW_GPR16 (BitVec.add ip 2#64) c rm))
    (lock : c.lock_prefix_present = false)
    (hn : Is_Null_Segment_Selector (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (16 : Int).toNat : Runtime.Bits 16) = .ok false)
    (hl : Is_Local_Segment_Selector (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (16 : Int).toNat : Runtime.Bits 16) = .ok false)
    (hidx : Segment_Selector.Index (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (16 : Int).toNat : Runtime.Bits 16) = 7) :
    PathReplay i s := by
  have src : Selector.Source inst i s := ⟨d.hardware,d.ldtr,gap⟩
  have here (z : BusCpu) (hz : Prefix.Variant i s z) : Selector.Source inst i (afterFetches z k) :=
    (src.variant hz).transfer rfl rfl
  have srcAt (z : BusCpu) (hz : Prefix.Variant i s z) : Selector.Source inst i {afterFetches z k with Next_IP := BitVec.add ip 2#64} :=
    (here z hz).transfer rfl rfl
  have next : Canonical (BitVec.add ip 2#64) := Canonical.next (op.low d) (k := 2) (by decide)
  have read (z : BusCpu) (hz : Prefix.Variant i s z) :
      (Read_GPR (gprNumber c.rex_b4 c.rex_b3 rm) 16).run (afterFetches z k) =
        (.ok (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (16 : Int).toNat : Runtime.Bits 16),afterFetches z k) := by
    rw [readGPR_run _ _ _ (by decide) (by decide) (d.mode.after hz k),hz.gpr k]
  let b : Branch.Before := ⟨BitVec.add ip 2#64,(afterFetches s k).oracle,[]⟩
  have stay (z : BusCpu) (hz : Prefix.Variant i s z) : {afterFetches z k with Next_IP := BitVec.add ip 2#64} = b.start z := by
    obtain ⟨_,_,_,_,rfl⟩ := hz
    rfl
  have same (z : BusCpu) (hz : Prefix.Variant i s z) :
      z.RFLAGS = s.RFLAGS ∧ z.Branch_Taken = s.Branch_Taken ∧ z.GPR = s.GPR := by
    obtain ⟨_,_,_,_,rfl⟩ := hz
    exact ⟨rfl,rfl,rfl⟩
  refine op.zeroFlag d b.endIP next (oracleSkip b.oracle 336) ("load" :: b.events) 0 s.GPR ?_
  intro z hz
  rw [form z hz]
  apply congrArg some
  unfold Instructions.VERW_GPR16
  rw [lock]
  spec_run_until [Read_GPR => read z hz, Current_Mode => Selector.mode (here z hz).hw]
  refine (Verify.entry7W (srcAt z hz) (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (16 : Int).toNat : Runtime.Bits 16) hn hl hidx).trans ?_
  refine congrArg (Prod.mk _) ?_
  refine (congrArg (fun t => Verify.flagged (DescriptorRead.afterLinear t) 0) (stay z hz)).trans ?_
  obtain ⟨hf,hb,hg⟩ := same z hz
  exact Verify.zfRead b 0 z s hf hz.rip hb hg

theorem Opcode.verWRegister (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (gap : WordAt s.external.ram 0x1200018 0x00cf13000000ffff) (k : Nat) (rm : BitVec 3)
    (form : op.RunsForm k (Instructions.VERW_GPR16 (BitVec.add ip 2#64) c rm)) : PathReplay i s := by
  have read (z : BusCpu) (hz : Prefix.Variant i s z) :
      (Read_GPR (gprNumber c.rex_b4 c.rex_b3 rm) 16).run (afterFetches z k) =
        (.ok (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (16 : Int).toNat : Runtime.Bits 16),afterFetches z k) := by
    rw [readGPR_run _ _ _ (by decide) (by decide) (d.mode.after hz k),hz.gpr k]
  cases lock : c.lock_prefix_present
  case true =>
    refine op.locked d k ?_
    intro z hz
    rw [form z hz]
    apply congrArg some
    unfold Instructions.VERW_GPR16
    rw [lock]
    spec_run_until [Read_GPR => read z hz]
  case false =>
    rcases Lar.classify (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (16 : Int).toNat : Runtime.Bits 16) with
      hn | ⟨hn,hl⟩ | ⟨hn,hl,out⟩ | ⟨hn,hl,hidx|hidx|hidx|hidx|hidx|hidx|hidx⟩
    · exact verWRegNull op d gap k rm form lock hn
    · exact verWRegLdt op d gap k rm form lock hn hl
    · exact verWRegOutside op d gap k rm form lock hn hl out
    · exact verWRegE1 op d gap k rm form lock hn hl hidx
    · exact verWRegE2 op d gap k rm form lock hn hl hidx
    · exact verWRegE3 op d gap k rm form lock hn hl hidx
    · exact verWRegE4 op d gap k rm form lock hn hl hidx
    · exact verWRegE5 op d gap k rm form lock hn hl hidx
    · exact verWRegE6 op d gap k rm form lock hn hl hidx
    · exact verWRegE7 op d gap k rm form lock hn hl hidx

private theorem verRMemNull (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (gap : WordAt s.external.ram 0x1200018 0x00cf13000000ffff) (k l : Nat) (md : BitVec 2)
    (rm : BitVec 3)
    (form : op.RunsForm k (Instructions.VERR_MEMw (BitVec.add ip 2#64) c md rm))
    (lock : c.lock_prefix_present = false) {off next p : Addr} {seg : Segment} {rip rsp : Bool}
    (ea : ∀ z, Prefix.Variant i s z →
      (Effective_Address c.address_size c md rm 1 (BitVec.add ip 2#64)).run (afterFetches z k) =
        (.ok (off,seg,next,rip,rsp),afterFetches z l))
    (rel : Handle_RIP_Relative_Address c.address_size rip off next = .ok p)
    (can : Canonical next) (val : BitVec 16)
    (good : ∀ z, Prefix.Variant i s z →
      (Logical_Mem_Read seg p 16 .Memory_Read .Normal_Alignment false).run (afterFetches z l) =
        (.ok val,dataAccess (afterFetches z l) "load"))
    (hn : Is_Null_Segment_Selector (val : Runtime.Bits 16) = .ok true) :
    PathReplay i s := by
  have src : Selector.Source inst i s := ⟨d.hardware,d.ldtr,gap⟩
  have here (z : BusCpu) (hz : Prefix.Variant i s z) : Selector.Source inst i (afterFetches z l) :=
    (src.variant hz).transfer rfl rfl
  have srcAt (z : BusCpu) (hz : Prefix.Variant i s z) : Selector.Source inst i {dataAccess (afterFetches z l) "load" with Next_IP := next} :=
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
  refine op.zeroFlag d b.endIP can b.oracle b.events 0 s.GPR ?_
  intro z hz
  rw [form z hz]
  apply congrArg some
  unfold Instructions.VERR_MEMw
  spec_bind_with (ea z hz)
  spec_bind_with (liftM_run_of_ok rel _)
  rw [lock]
  spec_run [Current_Mode => Selector.mode (here z hz).hw, Logical_Mem_Read => good z hz]
  refine (Verify.null (srcAt z hz) true (val : Runtime.Bits 16) hn).trans ?_
  refine congrArg (Prod.mk _) ?_
  refine (congrArg (fun t => Verify.flagged t 0) (stay z hz)).trans ?_
  obtain ⟨hf,hb,hg⟩ := same z hz
  exact Verify.zfHere b 0 z s hf hz.rip hb hg

private theorem verRMemLdt (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (gap : WordAt s.external.ram 0x1200018 0x00cf13000000ffff) (k l : Nat) (md : BitVec 2)
    (rm : BitVec 3)
    (form : op.RunsForm k (Instructions.VERR_MEMw (BitVec.add ip 2#64) c md rm))
    (lock : c.lock_prefix_present = false) {off next p : Addr} {seg : Segment} {rip rsp : Bool}
    (ea : ∀ z, Prefix.Variant i s z →
      (Effective_Address c.address_size c md rm 1 (BitVec.add ip 2#64)).run (afterFetches z k) =
        (.ok (off,seg,next,rip,rsp),afterFetches z l))
    (rel : Handle_RIP_Relative_Address c.address_size rip off next = .ok p)
    (can : Canonical next) (val : BitVec 16)
    (good : ∀ z, Prefix.Variant i s z →
      (Logical_Mem_Read seg p 16 .Memory_Read .Normal_Alignment false).run (afterFetches z l) =
        (.ok val,dataAccess (afterFetches z l) "load"))
    (hn : Is_Null_Segment_Selector (val : Runtime.Bits 16) = .ok false)
    (hl : Is_Local_Segment_Selector (val : Runtime.Bits 16) = .ok true) :
    PathReplay i s := by
  have src : Selector.Source inst i s := ⟨d.hardware,d.ldtr,gap⟩
  have here (z : BusCpu) (hz : Prefix.Variant i s z) : Selector.Source inst i (afterFetches z l) :=
    (src.variant hz).transfer rfl rfl
  have srcAt (z : BusCpu) (hz : Prefix.Variant i s z) : Selector.Source inst i {dataAccess (afterFetches z l) "load" with Next_IP := next} :=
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
  refine op.zeroFlag d b.endIP can b.oracle b.events 0 s.GPR ?_
  intro z hz
  rw [form z hz]
  apply congrArg some
  unfold Instructions.VERR_MEMw
  spec_bind_with (ea z hz)
  spec_bind_with (liftM_run_of_ok rel _)
  rw [lock]
  spec_run_until [Current_Mode => Selector.mode (here z hz).hw, Logical_Mem_Read => good z hz]
  refine (Verify.ldt (srcAt z hz) true (val : Runtime.Bits 16) hn hl).trans ?_
  refine congrArg (Prod.mk _) ?_
  refine (congrArg (fun t => Verify.flagged t 0) (stay z hz)).trans ?_
  obtain ⟨hf,hb,hg⟩ := same z hz
  exact Verify.zfHere b 0 z s hf hz.rip hb hg

private theorem verRMemOutside (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (gap : WordAt s.external.ram 0x1200018 0x00cf13000000ffff) (k l : Nat) (md : BitVec 2)
    (rm : BitVec 3)
    (form : op.RunsForm k (Instructions.VERR_MEMw (BitVec.add ip 2#64) c md rm))
    (lock : c.lock_prefix_present = false) {off next p : Addr} {seg : Segment} {rip rsp : Bool}
    (ea : ∀ z, Prefix.Variant i s z →
      (Effective_Address c.address_size c md rm 1 (BitVec.add ip 2#64)).run (afterFetches z k) =
        (.ok (off,seg,next,rip,rsp),afterFetches z l))
    (rel : Handle_RIP_Relative_Address c.address_size rip off next = .ok p)
    (can : Canonical next) (val : BitVec 16)
    (good : ∀ z, Prefix.Variant i s z →
      (Logical_Mem_Read seg p 16 .Memory_Read .Normal_Alignment false).run (afterFetches z l) =
        (.ok val,dataAccess (afterFetches z l) "load"))
    (hn : Is_Null_Segment_Selector (val : Runtime.Bits 16) = .ok false)
    (hl : Is_Local_Segment_Selector (val : Runtime.Bits 16) = .ok false)
    (out : ¬ DescriptorRead.descriptorOffset (val : Runtime.Bits 16) + 8 ≤ 64) :
    PathReplay i s := by
  have src : Selector.Source inst i s := ⟨d.hardware,d.ldtr,gap⟩
  have here (z : BusCpu) (hz : Prefix.Variant i s z) : Selector.Source inst i (afterFetches z l) :=
    (src.variant hz).transfer rfl rfl
  have srcAt (z : BusCpu) (hz : Prefix.Variant i s z) : Selector.Source inst i {dataAccess (afterFetches z l) "load" with Next_IP := next} :=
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
  refine op.zeroFlag d b.endIP can b.oracle b.events 0 s.GPR ?_
  intro z hz
  rw [form z hz]
  apply congrArg some
  unfold Instructions.VERR_MEMw
  spec_bind_with (ea z hz)
  spec_bind_with (liftM_run_of_ok rel _)
  rw [lock]
  spec_run_until [Current_Mode => Selector.mode (here z hz).hw, Logical_Mem_Read => good z hz]
  refine (Verify.outside (srcAt z hz) true (val : Runtime.Bits 16) hn hl out).trans ?_
  refine congrArg (Prod.mk _) ?_
  refine (congrArg (fun t => Verify.flagged t 0) (stay z hz)).trans ?_
  obtain ⟨hf,hb,hg⟩ := same z hz
  exact Verify.zfHere b 0 z s hf hz.rip hb hg

private theorem verRMemE1 (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (gap : WordAt s.external.ram 0x1200018 0x00cf13000000ffff) (k l : Nat) (md : BitVec 2)
    (rm : BitVec 3)
    (form : op.RunsForm k (Instructions.VERR_MEMw (BitVec.add ip 2#64) c md rm))
    (lock : c.lock_prefix_present = false) {off next p : Addr} {seg : Segment} {rip rsp : Bool}
    (ea : ∀ z, Prefix.Variant i s z →
      (Effective_Address c.address_size c md rm 1 (BitVec.add ip 2#64)).run (afterFetches z k) =
        (.ok (off,seg,next,rip,rsp),afterFetches z l))
    (rel : Handle_RIP_Relative_Address c.address_size rip off next = .ok p)
    (can : Canonical next) (val : BitVec 16)
    (good : ∀ z, Prefix.Variant i s z →
      (Logical_Mem_Read seg p 16 .Memory_Read .Normal_Alignment false).run (afterFetches z l) =
        (.ok val,dataAccess (afterFetches z l) "load"))
    (hn : Is_Null_Segment_Selector (val : Runtime.Bits 16) = .ok false)
    (hl : Is_Local_Segment_Selector (val : Runtime.Bits 16) = .ok false)
    (hidx : Segment_Selector.Index (val : Runtime.Bits 16) = 1) :
    PathReplay i s := by
  have src : Selector.Source inst i s := ⟨d.hardware,d.ldtr,gap⟩
  have here (z : BusCpu) (hz : Prefix.Variant i s z) : Selector.Source inst i (afterFetches z l) :=
    (src.variant hz).transfer rfl rfl
  have srcAt (z : BusCpu) (hz : Prefix.Variant i s z) : Selector.Source inst i {dataAccess (afterFetches z l) "load" with Next_IP := next} :=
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
  refine op.zeroFlag d b.endIP can (oracleSkip b.oracle 336) ("load" :: b.events) 0 s.GPR ?_
  intro z hz
  rw [form z hz]
  apply congrArg some
  unfold Instructions.VERR_MEMw
  spec_bind_with (ea z hz)
  spec_bind_with (liftM_run_of_ok rel _)
  rw [lock]
  spec_run_until [Current_Mode => Selector.mode (here z hz).hw, Logical_Mem_Read => good z hz]
  refine (Verify.entry1R (srcAt z hz) (val : Runtime.Bits 16) hn hl hidx).trans ?_
  refine congrArg (Prod.mk _) ?_
  refine (congrArg (fun t => Verify.flagged (DescriptorRead.afterLinear t) 0) (stay z hz)).trans ?_
  obtain ⟨hf,hb,hg⟩ := same z hz
  exact Verify.zfRead b 0 z s hf hz.rip hb hg

private theorem verRMemE2 (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (gap : WordAt s.external.ram 0x1200018 0x00cf13000000ffff) (k l : Nat) (md : BitVec 2)
    (rm : BitVec 3)
    (form : op.RunsForm k (Instructions.VERR_MEMw (BitVec.add ip 2#64) c md rm))
    (lock : c.lock_prefix_present = false) {off next p : Addr} {seg : Segment} {rip rsp : Bool}
    (ea : ∀ z, Prefix.Variant i s z →
      (Effective_Address c.address_size c md rm 1 (BitVec.add ip 2#64)).run (afterFetches z k) =
        (.ok (off,seg,next,rip,rsp),afterFetches z l))
    (rel : Handle_RIP_Relative_Address c.address_size rip off next = .ok p)
    (can : Canonical next) (val : BitVec 16)
    (good : ∀ z, Prefix.Variant i s z →
      (Logical_Mem_Read seg p 16 .Memory_Read .Normal_Alignment false).run (afterFetches z l) =
        (.ok val,dataAccess (afterFetches z l) "load"))
    (hn : Is_Null_Segment_Selector (val : Runtime.Bits 16) = .ok false)
    (hl : Is_Local_Segment_Selector (val : Runtime.Bits 16) = .ok false)
    (hidx : Segment_Selector.Index (val : Runtime.Bits 16) = 2) :
    PathReplay i s := by
  have src : Selector.Source inst i s := ⟨d.hardware,d.ldtr,gap⟩
  have here (z : BusCpu) (hz : Prefix.Variant i s z) : Selector.Source inst i (afterFetches z l) :=
    (src.variant hz).transfer rfl rfl
  have srcAt (z : BusCpu) (hz : Prefix.Variant i s z) : Selector.Source inst i {dataAccess (afterFetches z l) "load" with Next_IP := next} :=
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
  refine op.zeroFlag d b.endIP can (oracleSkip b.oracle 336) ("load" :: b.events) 0 s.GPR ?_
  intro z hz
  rw [form z hz]
  apply congrArg some
  unfold Instructions.VERR_MEMw
  spec_bind_with (ea z hz)
  spec_bind_with (liftM_run_of_ok rel _)
  rw [lock]
  spec_run_until [Current_Mode => Selector.mode (here z hz).hw, Logical_Mem_Read => good z hz]
  refine (Verify.entry2R (srcAt z hz) (val : Runtime.Bits 16) hn hl hidx).trans ?_
  refine congrArg (Prod.mk _) ?_
  refine (congrArg (fun t => Verify.flagged (DescriptorRead.afterLinear t) 0) (stay z hz)).trans ?_
  obtain ⟨hf,hb,hg⟩ := same z hz
  exact Verify.zfRead b 0 z s hf hz.rip hb hg

private theorem verRMemE3 (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (gap : WordAt s.external.ram 0x1200018 0x00cf13000000ffff) (k l : Nat) (md : BitVec 2)
    (rm : BitVec 3)
    (form : op.RunsForm k (Instructions.VERR_MEMw (BitVec.add ip 2#64) c md rm))
    (lock : c.lock_prefix_present = false) {off next p : Addr} {seg : Segment} {rip rsp : Bool}
    (ea : ∀ z, Prefix.Variant i s z →
      (Effective_Address c.address_size c md rm 1 (BitVec.add ip 2#64)).run (afterFetches z k) =
        (.ok (off,seg,next,rip,rsp),afterFetches z l))
    (rel : Handle_RIP_Relative_Address c.address_size rip off next = .ok p)
    (can : Canonical next) (val : BitVec 16)
    (good : ∀ z, Prefix.Variant i s z →
      (Logical_Mem_Read seg p 16 .Memory_Read .Normal_Alignment false).run (afterFetches z l) =
        (.ok val,dataAccess (afterFetches z l) "load"))
    (hn : Is_Null_Segment_Selector (val : Runtime.Bits 16) = .ok false)
    (hl : Is_Local_Segment_Selector (val : Runtime.Bits 16) = .ok false)
    (hidx : Segment_Selector.Index (val : Runtime.Bits 16) = 3) :
    PathReplay i s := by
  have src : Selector.Source inst i s := ⟨d.hardware,d.ldtr,gap⟩
  have here (z : BusCpu) (hz : Prefix.Variant i s z) : Selector.Source inst i (afterFetches z l) :=
    (src.variant hz).transfer rfl rfl
  have srcAt (z : BusCpu) (hz : Prefix.Variant i s z) : Selector.Source inst i {dataAccess (afterFetches z l) "load" with Next_IP := next} :=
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
  refine op.zeroFlag d b.endIP can (oracleSkip b.oracle 336) ("load" :: b.events) 0 s.GPR ?_
  intro z hz
  rw [form z hz]
  apply congrArg some
  unfold Instructions.VERR_MEMw
  spec_bind_with (ea z hz)
  spec_bind_with (liftM_run_of_ok rel _)
  rw [lock]
  spec_run_until [Current_Mode => Selector.mode (here z hz).hw, Logical_Mem_Read => good z hz]
  refine (Verify.entry3R (srcAt z hz) (val : Runtime.Bits 16) hn hl hidx).trans ?_
  refine congrArg (Prod.mk _) ?_
  refine (congrArg (fun t => Verify.flagged (DescriptorRead.afterLinear t) 0) (stay z hz)).trans ?_
  obtain ⟨hf,hb,hg⟩ := same z hz
  exact Verify.zfRead b 0 z s hf hz.rip hb hg

private theorem verRMemE4 (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (gap : WordAt s.external.ram 0x1200018 0x00cf13000000ffff) (k l : Nat) (md : BitVec 2)
    (rm : BitVec 3)
    (form : op.RunsForm k (Instructions.VERR_MEMw (BitVec.add ip 2#64) c md rm))
    (lock : c.lock_prefix_present = false) {off next p : Addr} {seg : Segment} {rip rsp : Bool}
    (ea : ∀ z, Prefix.Variant i s z →
      (Effective_Address c.address_size c md rm 1 (BitVec.add ip 2#64)).run (afterFetches z k) =
        (.ok (off,seg,next,rip,rsp),afterFetches z l))
    (rel : Handle_RIP_Relative_Address c.address_size rip off next = .ok p)
    (can : Canonical next) (val : BitVec 16)
    (good : ∀ z, Prefix.Variant i s z →
      (Logical_Mem_Read seg p 16 .Memory_Read .Normal_Alignment false).run (afterFetches z l) =
        (.ok val,dataAccess (afterFetches z l) "load"))
    (hn : Is_Null_Segment_Selector (val : Runtime.Bits 16) = .ok false)
    (hl : Is_Local_Segment_Selector (val : Runtime.Bits 16) = .ok false)
    (hidx : Segment_Selector.Index (val : Runtime.Bits 16) = 4) :
    PathReplay i s := by
  have src : Selector.Source inst i s := ⟨d.hardware,d.ldtr,gap⟩
  have here (z : BusCpu) (hz : Prefix.Variant i s z) : Selector.Source inst i (afterFetches z l) :=
    (src.variant hz).transfer rfl rfl
  have srcAt (z : BusCpu) (hz : Prefix.Variant i s z) : Selector.Source inst i {dataAccess (afterFetches z l) "load" with Next_IP := next} :=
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
  refine op.zeroFlag d b.endIP can (oracleSkip b.oracle 336) ("load" :: b.events) 1 s.GPR ?_
  intro z hz
  rw [form z hz]
  apply congrArg some
  unfold Instructions.VERR_MEMw
  spec_bind_with (ea z hz)
  spec_bind_with (liftM_run_of_ok rel _)
  rw [lock]
  spec_run_until [Current_Mode => Selector.mode (here z hz).hw, Logical_Mem_Read => good z hz]
  refine (Verify.entry4R (srcAt z hz) (val : Runtime.Bits 16) hn hl hidx).trans ?_
  refine congrArg (Prod.mk _) ?_
  refine (congrArg (fun t => Verify.flagged (DescriptorRead.afterLinear t) 1) (stay z hz)).trans ?_
  obtain ⟨hf,hb,hg⟩ := same z hz
  exact Verify.zfRead b 1 z s hf hz.rip hb hg

private theorem verRMemE5 (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (gap : WordAt s.external.ram 0x1200018 0x00cf13000000ffff) (k l : Nat) (md : BitVec 2)
    (rm : BitVec 3)
    (form : op.RunsForm k (Instructions.VERR_MEMw (BitVec.add ip 2#64) c md rm))
    (lock : c.lock_prefix_present = false) {off next p : Addr} {seg : Segment} {rip rsp : Bool}
    (ea : ∀ z, Prefix.Variant i s z →
      (Effective_Address c.address_size c md rm 1 (BitVec.add ip 2#64)).run (afterFetches z k) =
        (.ok (off,seg,next,rip,rsp),afterFetches z l))
    (rel : Handle_RIP_Relative_Address c.address_size rip off next = .ok p)
    (can : Canonical next) (val : BitVec 16)
    (good : ∀ z, Prefix.Variant i s z →
      (Logical_Mem_Read seg p 16 .Memory_Read .Normal_Alignment false).run (afterFetches z l) =
        (.ok val,dataAccess (afterFetches z l) "load"))
    (hn : Is_Null_Segment_Selector (val : Runtime.Bits 16) = .ok false)
    (hl : Is_Local_Segment_Selector (val : Runtime.Bits 16) = .ok false)
    (hidx : Segment_Selector.Index (val : Runtime.Bits 16) = 5) :
    PathReplay i s := by
  have src : Selector.Source inst i s := ⟨d.hardware,d.ldtr,gap⟩
  have here (z : BusCpu) (hz : Prefix.Variant i s z) : Selector.Source inst i (afterFetches z l) :=
    (src.variant hz).transfer rfl rfl
  have srcAt (z : BusCpu) (hz : Prefix.Variant i s z) : Selector.Source inst i {dataAccess (afterFetches z l) "load" with Next_IP := next} :=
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
  refine op.zeroFlag d b.endIP can (oracleSkip b.oracle 336) ("load" :: b.events) 1 s.GPR ?_
  intro z hz
  rw [form z hz]
  apply congrArg some
  unfold Instructions.VERR_MEMw
  spec_bind_with (ea z hz)
  spec_bind_with (liftM_run_of_ok rel _)
  rw [lock]
  spec_run_until [Current_Mode => Selector.mode (here z hz).hw, Logical_Mem_Read => good z hz]
  refine (Verify.entry5R (srcAt z hz) (val : Runtime.Bits 16) hn hl hidx).trans ?_
  refine congrArg (Prod.mk _) ?_
  refine (congrArg (fun t => Verify.flagged (DescriptorRead.afterLinear t) 1) (stay z hz)).trans ?_
  obtain ⟨hf,hb,hg⟩ := same z hz
  exact Verify.zfRead b 1 z s hf hz.rip hb hg

private theorem verRMemE6 (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (gap : WordAt s.external.ram 0x1200018 0x00cf13000000ffff) (k l : Nat) (md : BitVec 2)
    (rm : BitVec 3)
    (form : op.RunsForm k (Instructions.VERR_MEMw (BitVec.add ip 2#64) c md rm))
    (lock : c.lock_prefix_present = false) {off next p : Addr} {seg : Segment} {rip rsp : Bool}
    (ea : ∀ z, Prefix.Variant i s z →
      (Effective_Address c.address_size c md rm 1 (BitVec.add ip 2#64)).run (afterFetches z k) =
        (.ok (off,seg,next,rip,rsp),afterFetches z l))
    (rel : Handle_RIP_Relative_Address c.address_size rip off next = .ok p)
    (can : Canonical next) (val : BitVec 16)
    (good : ∀ z, Prefix.Variant i s z →
      (Logical_Mem_Read seg p 16 .Memory_Read .Normal_Alignment false).run (afterFetches z l) =
        (.ok val,dataAccess (afterFetches z l) "load"))
    (hn : Is_Null_Segment_Selector (val : Runtime.Bits 16) = .ok false)
    (hl : Is_Local_Segment_Selector (val : Runtime.Bits 16) = .ok false)
    (hidx : Segment_Selector.Index (val : Runtime.Bits 16) = 6) :
    PathReplay i s := by
  have src : Selector.Source inst i s := ⟨d.hardware,d.ldtr,gap⟩
  have here (z : BusCpu) (hz : Prefix.Variant i s z) : Selector.Source inst i (afterFetches z l) :=
    (src.variant hz).transfer rfl rfl
  have srcAt (z : BusCpu) (hz : Prefix.Variant i s z) : Selector.Source inst i {dataAccess (afterFetches z l) "load" with Next_IP := next} :=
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
  refine op.zeroFlag d b.endIP can (oracleSkip b.oracle 336) ("load" :: b.events) 0 s.GPR ?_
  intro z hz
  rw [form z hz]
  apply congrArg some
  unfold Instructions.VERR_MEMw
  spec_bind_with (ea z hz)
  spec_bind_with (liftM_run_of_ok rel _)
  rw [lock]
  spec_run_until [Current_Mode => Selector.mode (here z hz).hw, Logical_Mem_Read => good z hz]
  refine (Verify.entry6R (srcAt z hz) (val : Runtime.Bits 16) hn hl hidx).trans ?_
  refine congrArg (Prod.mk _) ?_
  refine (congrArg (fun t => Verify.flagged (DescriptorRead.afterLinear t) 0) (stay z hz)).trans ?_
  obtain ⟨hf,hb,hg⟩ := same z hz
  exact Verify.zfRead b 0 z s hf hz.rip hb hg

private theorem verRMemE7 (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (gap : WordAt s.external.ram 0x1200018 0x00cf13000000ffff) (k l : Nat) (md : BitVec 2)
    (rm : BitVec 3)
    (form : op.RunsForm k (Instructions.VERR_MEMw (BitVec.add ip 2#64) c md rm))
    (lock : c.lock_prefix_present = false) {off next p : Addr} {seg : Segment} {rip rsp : Bool}
    (ea : ∀ z, Prefix.Variant i s z →
      (Effective_Address c.address_size c md rm 1 (BitVec.add ip 2#64)).run (afterFetches z k) =
        (.ok (off,seg,next,rip,rsp),afterFetches z l))
    (rel : Handle_RIP_Relative_Address c.address_size rip off next = .ok p)
    (can : Canonical next) (val : BitVec 16)
    (good : ∀ z, Prefix.Variant i s z →
      (Logical_Mem_Read seg p 16 .Memory_Read .Normal_Alignment false).run (afterFetches z l) =
        (.ok val,dataAccess (afterFetches z l) "load"))
    (hn : Is_Null_Segment_Selector (val : Runtime.Bits 16) = .ok false)
    (hl : Is_Local_Segment_Selector (val : Runtime.Bits 16) = .ok false)
    (hidx : Segment_Selector.Index (val : Runtime.Bits 16) = 7) :
    PathReplay i s := by
  have src : Selector.Source inst i s := ⟨d.hardware,d.ldtr,gap⟩
  have here (z : BusCpu) (hz : Prefix.Variant i s z) : Selector.Source inst i (afterFetches z l) :=
    (src.variant hz).transfer rfl rfl
  have srcAt (z : BusCpu) (hz : Prefix.Variant i s z) : Selector.Source inst i {dataAccess (afterFetches z l) "load" with Next_IP := next} :=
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
  refine op.zeroFlag d b.endIP can (oracleSkip b.oracle 336) ("load" :: b.events) 0 s.GPR ?_
  intro z hz
  rw [form z hz]
  apply congrArg some
  unfold Instructions.VERR_MEMw
  spec_bind_with (ea z hz)
  spec_bind_with (liftM_run_of_ok rel _)
  rw [lock]
  spec_run_until [Current_Mode => Selector.mode (here z hz).hw, Logical_Mem_Read => good z hz]
  refine (Verify.entry7R (srcAt z hz) (val : Runtime.Bits 16) hn hl hidx).trans ?_
  refine congrArg (Prod.mk _) ?_
  refine (congrArg (fun t => Verify.flagged (DescriptorRead.afterLinear t) 0) (stay z hz)).trans ?_
  obtain ⟨hf,hb,hg⟩ := same z hz
  exact Verify.zfRead b 0 z s hf hz.rip hb hg

theorem Opcode.verRMemory (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (gap : WordAt s.external.ram 0x1200018 0x00cf13000000ffff)
    (k : Nat) (md : BitVec 2) (rm : BitVec 3) (hm : md ≠ 3)
    (form : op.RunsForm k (Instructions.VERR_MEMw (BitVec.add ip 2#64) c md rm)) : PathReplay i s := by
  obtain ⟨out,l,fault,ok,run⟩ := d.address op.legacy k (BitVec.add ip 2#64) md rm 1 hm
  cases out with
  | error err =>
    refine op.fetchError d l (fault err rfl) ?_
    intro z hz
    rw [form z hz]
    unfold Instructions.VERR_MEMw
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
      unfold Instructions.VERR_MEMw
      spec_bind_with (run z hz)
      spec_bind_with (liftM_run_of_ok rel _)
      rw [lock]
      rfl
    case false =>
      obtain ⟨_,hs⟩ := extra.segment d op.legacy which p
      have access : UserAccess.AccessState inst i s := ⟨d.hardware,d.memory.holes,d.memory.slots i⟩
      have src : Selector.Source inst i s := ⟨d.hardware,d.ldtr,gap⟩
      have w16 : UserAccess.Width 16 := by unfold UserAccess.Width; omega
      rcases UserAccess.read (access.after l).hardware (access.after l).holes (access.after l).backed hs
          w16 .Normal_Alignment .Memory_Read (.inl rfl) false (by simp) (by simp) with
        ⟨err,bad,fail⟩ | ⟨val,good⟩
      · let e := MemEffect.mk (afterFetches (afterFetches s l) 1).oracle [] []
        have hc : UserAccess.Confined i e.stores := by
          intro _ hit
          contradiction
        refine (op.memoryFault d (Regs.linear s s.Next_IP s.RFLAGS) (.refl _) e hc bad ?_).path
        intro z hz
        rw [form z hz]
        apply congrArg some
        unfold Instructions.VERR_MEMw
        spec_bind_with (run z hz)
        spec_bind_with (liftM_run_of_ok rel _)
        rw [lock]
        spec_run_until [Current_Mode => Selector.mode ((src.variant hz).transfer rfl rfl :
          Selector.Source inst i (afterFetches z l)).hw]
        refine (specM_bind_run_error _ _ (fail _ (UserAccess.variantAfter hz l))).trans ?_
        obtain ⟨_,_,_,_,rfl⟩ := hz
        rfl
      · have good' (z : BusCpu) (hz : Prefix.Variant i s z) := good _ (UserAccess.variantAfter hz l)
        rcases Lar.classify ((val : Runtime.Bits 16)) with
          hn | ⟨hn,hl⟩ | ⟨hn,hl,out⟩ | ⟨hn,hl,hidx|hidx|hidx|hidx|hidx|hidx|hidx⟩
        · exact verRMemNull op d gap k l md rm form lock run rel can val good' hn
        · exact verRMemLdt op d gap k l md rm form lock run rel can val good' hn hl
        · exact verRMemOutside op d gap k l md rm form lock run rel can val good' hn hl out
        · exact verRMemE1 op d gap k l md rm form lock run rel can val good' hn hl hidx
        · exact verRMemE2 op d gap k l md rm form lock run rel can val good' hn hl hidx
        · exact verRMemE3 op d gap k l md rm form lock run rel can val good' hn hl hidx
        · exact verRMemE4 op d gap k l md rm form lock run rel can val good' hn hl hidx
        · exact verRMemE5 op d gap k l md rm form lock run rel can val good' hn hl hidx
        · exact verRMemE6 op d gap k l md rm form lock run rel can val good' hn hl hidx
        · exact verRMemE7 op d gap k l md rm form lock run rel can val good' hn hl hidx

private theorem verWMemNull (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (gap : WordAt s.external.ram 0x1200018 0x00cf13000000ffff) (k l : Nat) (md : BitVec 2)
    (rm : BitVec 3)
    (form : op.RunsForm k (Instructions.VERW_MEMw (BitVec.add ip 2#64) c md rm))
    (lock : c.lock_prefix_present = false) {off next p : Addr} {seg : Segment} {rip rsp : Bool}
    (ea : ∀ z, Prefix.Variant i s z →
      (Effective_Address c.address_size c md rm 1 (BitVec.add ip 2#64)).run (afterFetches z k) =
        (.ok (off,seg,next,rip,rsp),afterFetches z l))
    (rel : Handle_RIP_Relative_Address c.address_size rip off next = .ok p)
    (can : Canonical next) (val : BitVec 16)
    (good : ∀ z, Prefix.Variant i s z →
      (Logical_Mem_Read seg p 16 .Memory_Read .Normal_Alignment false).run (afterFetches z l) =
        (.ok val,dataAccess (afterFetches z l) "load"))
    (hn : Is_Null_Segment_Selector (val : Runtime.Bits 16) = .ok true) :
    PathReplay i s := by
  have src : Selector.Source inst i s := ⟨d.hardware,d.ldtr,gap⟩
  have here (z : BusCpu) (hz : Prefix.Variant i s z) : Selector.Source inst i (afterFetches z l) :=
    (src.variant hz).transfer rfl rfl
  have srcAt (z : BusCpu) (hz : Prefix.Variant i s z) : Selector.Source inst i {dataAccess (afterFetches z l) "load" with Next_IP := next} :=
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
  refine op.zeroFlag d b.endIP can b.oracle b.events 0 s.GPR ?_
  intro z hz
  rw [form z hz]
  apply congrArg some
  unfold Instructions.VERW_MEMw
  spec_bind_with (ea z hz)
  spec_bind_with (liftM_run_of_ok rel _)
  rw [lock]
  spec_run_until [Current_Mode => Selector.mode (here z hz).hw, Logical_Mem_Read => good z hz]
  refine (Verify.null (srcAt z hz) false (val : Runtime.Bits 16) hn).trans ?_
  refine congrArg (Prod.mk _) ?_
  refine (congrArg (fun t => Verify.flagged t 0) (stay z hz)).trans ?_
  obtain ⟨hf,hb,hg⟩ := same z hz
  exact Verify.zfHere b 0 z s hf hz.rip hb hg

private theorem verWMemLdt (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (gap : WordAt s.external.ram 0x1200018 0x00cf13000000ffff) (k l : Nat) (md : BitVec 2)
    (rm : BitVec 3)
    (form : op.RunsForm k (Instructions.VERW_MEMw (BitVec.add ip 2#64) c md rm))
    (lock : c.lock_prefix_present = false) {off next p : Addr} {seg : Segment} {rip rsp : Bool}
    (ea : ∀ z, Prefix.Variant i s z →
      (Effective_Address c.address_size c md rm 1 (BitVec.add ip 2#64)).run (afterFetches z k) =
        (.ok (off,seg,next,rip,rsp),afterFetches z l))
    (rel : Handle_RIP_Relative_Address c.address_size rip off next = .ok p)
    (can : Canonical next) (val : BitVec 16)
    (good : ∀ z, Prefix.Variant i s z →
      (Logical_Mem_Read seg p 16 .Memory_Read .Normal_Alignment false).run (afterFetches z l) =
        (.ok val,dataAccess (afterFetches z l) "load"))
    (hn : Is_Null_Segment_Selector (val : Runtime.Bits 16) = .ok false)
    (hl : Is_Local_Segment_Selector (val : Runtime.Bits 16) = .ok true) :
    PathReplay i s := by
  have src : Selector.Source inst i s := ⟨d.hardware,d.ldtr,gap⟩
  have here (z : BusCpu) (hz : Prefix.Variant i s z) : Selector.Source inst i (afterFetches z l) :=
    (src.variant hz).transfer rfl rfl
  have srcAt (z : BusCpu) (hz : Prefix.Variant i s z) : Selector.Source inst i {dataAccess (afterFetches z l) "load" with Next_IP := next} :=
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
  refine op.zeroFlag d b.endIP can b.oracle b.events 0 s.GPR ?_
  intro z hz
  rw [form z hz]
  apply congrArg some
  unfold Instructions.VERW_MEMw
  spec_bind_with (ea z hz)
  spec_bind_with (liftM_run_of_ok rel _)
  rw [lock]
  spec_run_until [Current_Mode => Selector.mode (here z hz).hw, Logical_Mem_Read => good z hz]
  refine (Verify.ldt (srcAt z hz) false (val : Runtime.Bits 16) hn hl).trans ?_
  refine congrArg (Prod.mk _) ?_
  refine (congrArg (fun t => Verify.flagged t 0) (stay z hz)).trans ?_
  obtain ⟨hf,hb,hg⟩ := same z hz
  exact Verify.zfHere b 0 z s hf hz.rip hb hg

private theorem verWMemOutside (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (gap : WordAt s.external.ram 0x1200018 0x00cf13000000ffff) (k l : Nat) (md : BitVec 2)
    (rm : BitVec 3)
    (form : op.RunsForm k (Instructions.VERW_MEMw (BitVec.add ip 2#64) c md rm))
    (lock : c.lock_prefix_present = false) {off next p : Addr} {seg : Segment} {rip rsp : Bool}
    (ea : ∀ z, Prefix.Variant i s z →
      (Effective_Address c.address_size c md rm 1 (BitVec.add ip 2#64)).run (afterFetches z k) =
        (.ok (off,seg,next,rip,rsp),afterFetches z l))
    (rel : Handle_RIP_Relative_Address c.address_size rip off next = .ok p)
    (can : Canonical next) (val : BitVec 16)
    (good : ∀ z, Prefix.Variant i s z →
      (Logical_Mem_Read seg p 16 .Memory_Read .Normal_Alignment false).run (afterFetches z l) =
        (.ok val,dataAccess (afterFetches z l) "load"))
    (hn : Is_Null_Segment_Selector (val : Runtime.Bits 16) = .ok false)
    (hl : Is_Local_Segment_Selector (val : Runtime.Bits 16) = .ok false)
    (out : ¬ DescriptorRead.descriptorOffset (val : Runtime.Bits 16) + 8 ≤ 64) :
    PathReplay i s := by
  have src : Selector.Source inst i s := ⟨d.hardware,d.ldtr,gap⟩
  have here (z : BusCpu) (hz : Prefix.Variant i s z) : Selector.Source inst i (afterFetches z l) :=
    (src.variant hz).transfer rfl rfl
  have srcAt (z : BusCpu) (hz : Prefix.Variant i s z) : Selector.Source inst i {dataAccess (afterFetches z l) "load" with Next_IP := next} :=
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
  refine op.zeroFlag d b.endIP can b.oracle b.events 0 s.GPR ?_
  intro z hz
  rw [form z hz]
  apply congrArg some
  unfold Instructions.VERW_MEMw
  spec_bind_with (ea z hz)
  spec_bind_with (liftM_run_of_ok rel _)
  rw [lock]
  spec_run_until [Current_Mode => Selector.mode (here z hz).hw, Logical_Mem_Read => good z hz]
  refine (Verify.outside (srcAt z hz) false (val : Runtime.Bits 16) hn hl out).trans ?_
  refine congrArg (Prod.mk _) ?_
  refine (congrArg (fun t => Verify.flagged t 0) (stay z hz)).trans ?_
  obtain ⟨hf,hb,hg⟩ := same z hz
  exact Verify.zfHere b 0 z s hf hz.rip hb hg

private theorem verWMemE1 (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (gap : WordAt s.external.ram 0x1200018 0x00cf13000000ffff) (k l : Nat) (md : BitVec 2)
    (rm : BitVec 3)
    (form : op.RunsForm k (Instructions.VERW_MEMw (BitVec.add ip 2#64) c md rm))
    (lock : c.lock_prefix_present = false) {off next p : Addr} {seg : Segment} {rip rsp : Bool}
    (ea : ∀ z, Prefix.Variant i s z →
      (Effective_Address c.address_size c md rm 1 (BitVec.add ip 2#64)).run (afterFetches z k) =
        (.ok (off,seg,next,rip,rsp),afterFetches z l))
    (rel : Handle_RIP_Relative_Address c.address_size rip off next = .ok p)
    (can : Canonical next) (val : BitVec 16)
    (good : ∀ z, Prefix.Variant i s z →
      (Logical_Mem_Read seg p 16 .Memory_Read .Normal_Alignment false).run (afterFetches z l) =
        (.ok val,dataAccess (afterFetches z l) "load"))
    (hn : Is_Null_Segment_Selector (val : Runtime.Bits 16) = .ok false)
    (hl : Is_Local_Segment_Selector (val : Runtime.Bits 16) = .ok false)
    (hidx : Segment_Selector.Index (val : Runtime.Bits 16) = 1) :
    PathReplay i s := by
  have src : Selector.Source inst i s := ⟨d.hardware,d.ldtr,gap⟩
  have here (z : BusCpu) (hz : Prefix.Variant i s z) : Selector.Source inst i (afterFetches z l) :=
    (src.variant hz).transfer rfl rfl
  have srcAt (z : BusCpu) (hz : Prefix.Variant i s z) : Selector.Source inst i {dataAccess (afterFetches z l) "load" with Next_IP := next} :=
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
  refine op.zeroFlag d b.endIP can (oracleSkip b.oracle 336) ("load" :: b.events) 0 s.GPR ?_
  intro z hz
  rw [form z hz]
  apply congrArg some
  unfold Instructions.VERW_MEMw
  spec_bind_with (ea z hz)
  spec_bind_with (liftM_run_of_ok rel _)
  rw [lock]
  spec_run_until [Current_Mode => Selector.mode (here z hz).hw, Logical_Mem_Read => good z hz]
  refine (Verify.entry1W (srcAt z hz) (val : Runtime.Bits 16) hn hl hidx).trans ?_
  refine congrArg (Prod.mk _) ?_
  refine (congrArg (fun t => Verify.flagged (DescriptorRead.afterLinear t) 0) (stay z hz)).trans ?_
  obtain ⟨hf,hb,hg⟩ := same z hz
  exact Verify.zfRead b 0 z s hf hz.rip hb hg

private theorem verWMemE2 (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (gap : WordAt s.external.ram 0x1200018 0x00cf13000000ffff) (k l : Nat) (md : BitVec 2)
    (rm : BitVec 3)
    (form : op.RunsForm k (Instructions.VERW_MEMw (BitVec.add ip 2#64) c md rm))
    (lock : c.lock_prefix_present = false) {off next p : Addr} {seg : Segment} {rip rsp : Bool}
    (ea : ∀ z, Prefix.Variant i s z →
      (Effective_Address c.address_size c md rm 1 (BitVec.add ip 2#64)).run (afterFetches z k) =
        (.ok (off,seg,next,rip,rsp),afterFetches z l))
    (rel : Handle_RIP_Relative_Address c.address_size rip off next = .ok p)
    (can : Canonical next) (val : BitVec 16)
    (good : ∀ z, Prefix.Variant i s z →
      (Logical_Mem_Read seg p 16 .Memory_Read .Normal_Alignment false).run (afterFetches z l) =
        (.ok val,dataAccess (afterFetches z l) "load"))
    (hn : Is_Null_Segment_Selector (val : Runtime.Bits 16) = .ok false)
    (hl : Is_Local_Segment_Selector (val : Runtime.Bits 16) = .ok false)
    (hidx : Segment_Selector.Index (val : Runtime.Bits 16) = 2) :
    PathReplay i s := by
  have src : Selector.Source inst i s := ⟨d.hardware,d.ldtr,gap⟩
  have here (z : BusCpu) (hz : Prefix.Variant i s z) : Selector.Source inst i (afterFetches z l) :=
    (src.variant hz).transfer rfl rfl
  have srcAt (z : BusCpu) (hz : Prefix.Variant i s z) : Selector.Source inst i {dataAccess (afterFetches z l) "load" with Next_IP := next} :=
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
  refine op.zeroFlag d b.endIP can (oracleSkip b.oracle 336) ("load" :: b.events) 0 s.GPR ?_
  intro z hz
  rw [form z hz]
  apply congrArg some
  unfold Instructions.VERW_MEMw
  spec_bind_with (ea z hz)
  spec_bind_with (liftM_run_of_ok rel _)
  rw [lock]
  spec_run_until [Current_Mode => Selector.mode (here z hz).hw, Logical_Mem_Read => good z hz]
  refine (Verify.entry2W (srcAt z hz) (val : Runtime.Bits 16) hn hl hidx).trans ?_
  refine congrArg (Prod.mk _) ?_
  refine (congrArg (fun t => Verify.flagged (DescriptorRead.afterLinear t) 0) (stay z hz)).trans ?_
  obtain ⟨hf,hb,hg⟩ := same z hz
  exact Verify.zfRead b 0 z s hf hz.rip hb hg

private theorem verWMemE3 (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (gap : WordAt s.external.ram 0x1200018 0x00cf13000000ffff) (k l : Nat) (md : BitVec 2)
    (rm : BitVec 3)
    (form : op.RunsForm k (Instructions.VERW_MEMw (BitVec.add ip 2#64) c md rm))
    (lock : c.lock_prefix_present = false) {off next p : Addr} {seg : Segment} {rip rsp : Bool}
    (ea : ∀ z, Prefix.Variant i s z →
      (Effective_Address c.address_size c md rm 1 (BitVec.add ip 2#64)).run (afterFetches z k) =
        (.ok (off,seg,next,rip,rsp),afterFetches z l))
    (rel : Handle_RIP_Relative_Address c.address_size rip off next = .ok p)
    (can : Canonical next) (val : BitVec 16)
    (good : ∀ z, Prefix.Variant i s z →
      (Logical_Mem_Read seg p 16 .Memory_Read .Normal_Alignment false).run (afterFetches z l) =
        (.ok val,dataAccess (afterFetches z l) "load"))
    (hn : Is_Null_Segment_Selector (val : Runtime.Bits 16) = .ok false)
    (hl : Is_Local_Segment_Selector (val : Runtime.Bits 16) = .ok false)
    (hidx : Segment_Selector.Index (val : Runtime.Bits 16) = 3) :
    PathReplay i s := by
  have src : Selector.Source inst i s := ⟨d.hardware,d.ldtr,gap⟩
  have here (z : BusCpu) (hz : Prefix.Variant i s z) : Selector.Source inst i (afterFetches z l) :=
    (src.variant hz).transfer rfl rfl
  have srcAt (z : BusCpu) (hz : Prefix.Variant i s z) : Selector.Source inst i {dataAccess (afterFetches z l) "load" with Next_IP := next} :=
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
  refine op.zeroFlag d b.endIP can (oracleSkip b.oracle 336) ("load" :: b.events) 0 s.GPR ?_
  intro z hz
  rw [form z hz]
  apply congrArg some
  unfold Instructions.VERW_MEMw
  spec_bind_with (ea z hz)
  spec_bind_with (liftM_run_of_ok rel _)
  rw [lock]
  spec_run_until [Current_Mode => Selector.mode (here z hz).hw, Logical_Mem_Read => good z hz]
  refine (Verify.entry3W (srcAt z hz) (val : Runtime.Bits 16) hn hl hidx).trans ?_
  refine congrArg (Prod.mk _) ?_
  refine (congrArg (fun t => Verify.flagged (DescriptorRead.afterLinear t) 0) (stay z hz)).trans ?_
  obtain ⟨hf,hb,hg⟩ := same z hz
  exact Verify.zfRead b 0 z s hf hz.rip hb hg

private theorem verWMemE4 (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (gap : WordAt s.external.ram 0x1200018 0x00cf13000000ffff) (k l : Nat) (md : BitVec 2)
    (rm : BitVec 3)
    (form : op.RunsForm k (Instructions.VERW_MEMw (BitVec.add ip 2#64) c md rm))
    (lock : c.lock_prefix_present = false) {off next p : Addr} {seg : Segment} {rip rsp : Bool}
    (ea : ∀ z, Prefix.Variant i s z →
      (Effective_Address c.address_size c md rm 1 (BitVec.add ip 2#64)).run (afterFetches z k) =
        (.ok (off,seg,next,rip,rsp),afterFetches z l))
    (rel : Handle_RIP_Relative_Address c.address_size rip off next = .ok p)
    (can : Canonical next) (val : BitVec 16)
    (good : ∀ z, Prefix.Variant i s z →
      (Logical_Mem_Read seg p 16 .Memory_Read .Normal_Alignment false).run (afterFetches z l) =
        (.ok val,dataAccess (afterFetches z l) "load"))
    (hn : Is_Null_Segment_Selector (val : Runtime.Bits 16) = .ok false)
    (hl : Is_Local_Segment_Selector (val : Runtime.Bits 16) = .ok false)
    (hidx : Segment_Selector.Index (val : Runtime.Bits 16) = 4) :
    PathReplay i s := by
  have src : Selector.Source inst i s := ⟨d.hardware,d.ldtr,gap⟩
  have here (z : BusCpu) (hz : Prefix.Variant i s z) : Selector.Source inst i (afterFetches z l) :=
    (src.variant hz).transfer rfl rfl
  have srcAt (z : BusCpu) (hz : Prefix.Variant i s z) : Selector.Source inst i {dataAccess (afterFetches z l) "load" with Next_IP := next} :=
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
  refine op.zeroFlag d b.endIP can (oracleSkip b.oracle 336) ("load" :: b.events) 1 s.GPR ?_
  intro z hz
  rw [form z hz]
  apply congrArg some
  unfold Instructions.VERW_MEMw
  spec_bind_with (ea z hz)
  spec_bind_with (liftM_run_of_ok rel _)
  rw [lock]
  spec_run_until [Current_Mode => Selector.mode (here z hz).hw, Logical_Mem_Read => good z hz]
  refine (Verify.entry4W (srcAt z hz) (val : Runtime.Bits 16) hn hl hidx).trans ?_
  refine congrArg (Prod.mk _) ?_
  refine (congrArg (fun t => Verify.flagged (DescriptorRead.afterLinear t) 1) (stay z hz)).trans ?_
  obtain ⟨hf,hb,hg⟩ := same z hz
  exact Verify.zfRead b 1 z s hf hz.rip hb hg

private theorem verWMemE5 (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (gap : WordAt s.external.ram 0x1200018 0x00cf13000000ffff) (k l : Nat) (md : BitVec 2)
    (rm : BitVec 3)
    (form : op.RunsForm k (Instructions.VERW_MEMw (BitVec.add ip 2#64) c md rm))
    (lock : c.lock_prefix_present = false) {off next p : Addr} {seg : Segment} {rip rsp : Bool}
    (ea : ∀ z, Prefix.Variant i s z →
      (Effective_Address c.address_size c md rm 1 (BitVec.add ip 2#64)).run (afterFetches z k) =
        (.ok (off,seg,next,rip,rsp),afterFetches z l))
    (rel : Handle_RIP_Relative_Address c.address_size rip off next = .ok p)
    (can : Canonical next) (val : BitVec 16)
    (good : ∀ z, Prefix.Variant i s z →
      (Logical_Mem_Read seg p 16 .Memory_Read .Normal_Alignment false).run (afterFetches z l) =
        (.ok val,dataAccess (afterFetches z l) "load"))
    (hn : Is_Null_Segment_Selector (val : Runtime.Bits 16) = .ok false)
    (hl : Is_Local_Segment_Selector (val : Runtime.Bits 16) = .ok false)
    (hidx : Segment_Selector.Index (val : Runtime.Bits 16) = 5) :
    PathReplay i s := by
  have src : Selector.Source inst i s := ⟨d.hardware,d.ldtr,gap⟩
  have here (z : BusCpu) (hz : Prefix.Variant i s z) : Selector.Source inst i (afterFetches z l) :=
    (src.variant hz).transfer rfl rfl
  have srcAt (z : BusCpu) (hz : Prefix.Variant i s z) : Selector.Source inst i {dataAccess (afterFetches z l) "load" with Next_IP := next} :=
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
  refine op.zeroFlag d b.endIP can (oracleSkip b.oracle 336) ("load" :: b.events) 0 s.GPR ?_
  intro z hz
  rw [form z hz]
  apply congrArg some
  unfold Instructions.VERW_MEMw
  spec_bind_with (ea z hz)
  spec_bind_with (liftM_run_of_ok rel _)
  rw [lock]
  spec_run_until [Current_Mode => Selector.mode (here z hz).hw, Logical_Mem_Read => good z hz]
  refine (Verify.entry5W (srcAt z hz) (val : Runtime.Bits 16) hn hl hidx).trans ?_
  refine congrArg (Prod.mk _) ?_
  refine (congrArg (fun t => Verify.flagged (DescriptorRead.afterLinear t) 0) (stay z hz)).trans ?_
  obtain ⟨hf,hb,hg⟩ := same z hz
  exact Verify.zfRead b 0 z s hf hz.rip hb hg

private theorem verWMemE6 (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (gap : WordAt s.external.ram 0x1200018 0x00cf13000000ffff) (k l : Nat) (md : BitVec 2)
    (rm : BitVec 3)
    (form : op.RunsForm k (Instructions.VERW_MEMw (BitVec.add ip 2#64) c md rm))
    (lock : c.lock_prefix_present = false) {off next p : Addr} {seg : Segment} {rip rsp : Bool}
    (ea : ∀ z, Prefix.Variant i s z →
      (Effective_Address c.address_size c md rm 1 (BitVec.add ip 2#64)).run (afterFetches z k) =
        (.ok (off,seg,next,rip,rsp),afterFetches z l))
    (rel : Handle_RIP_Relative_Address c.address_size rip off next = .ok p)
    (can : Canonical next) (val : BitVec 16)
    (good : ∀ z, Prefix.Variant i s z →
      (Logical_Mem_Read seg p 16 .Memory_Read .Normal_Alignment false).run (afterFetches z l) =
        (.ok val,dataAccess (afterFetches z l) "load"))
    (hn : Is_Null_Segment_Selector (val : Runtime.Bits 16) = .ok false)
    (hl : Is_Local_Segment_Selector (val : Runtime.Bits 16) = .ok false)
    (hidx : Segment_Selector.Index (val : Runtime.Bits 16) = 6) :
    PathReplay i s := by
  have src : Selector.Source inst i s := ⟨d.hardware,d.ldtr,gap⟩
  have here (z : BusCpu) (hz : Prefix.Variant i s z) : Selector.Source inst i (afterFetches z l) :=
    (src.variant hz).transfer rfl rfl
  have srcAt (z : BusCpu) (hz : Prefix.Variant i s z) : Selector.Source inst i {dataAccess (afterFetches z l) "load" with Next_IP := next} :=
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
  refine op.zeroFlag d b.endIP can (oracleSkip b.oracle 336) ("load" :: b.events) 0 s.GPR ?_
  intro z hz
  rw [form z hz]
  apply congrArg some
  unfold Instructions.VERW_MEMw
  spec_bind_with (ea z hz)
  spec_bind_with (liftM_run_of_ok rel _)
  rw [lock]
  spec_run_until [Current_Mode => Selector.mode (here z hz).hw, Logical_Mem_Read => good z hz]
  refine (Verify.entry6W (srcAt z hz) (val : Runtime.Bits 16) hn hl hidx).trans ?_
  refine congrArg (Prod.mk _) ?_
  refine (congrArg (fun t => Verify.flagged (DescriptorRead.afterLinear t) 0) (stay z hz)).trans ?_
  obtain ⟨hf,hb,hg⟩ := same z hz
  exact Verify.zfRead b 0 z s hf hz.rip hb hg

private theorem verWMemE7 (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (gap : WordAt s.external.ram 0x1200018 0x00cf13000000ffff) (k l : Nat) (md : BitVec 2)
    (rm : BitVec 3)
    (form : op.RunsForm k (Instructions.VERW_MEMw (BitVec.add ip 2#64) c md rm))
    (lock : c.lock_prefix_present = false) {off next p : Addr} {seg : Segment} {rip rsp : Bool}
    (ea : ∀ z, Prefix.Variant i s z →
      (Effective_Address c.address_size c md rm 1 (BitVec.add ip 2#64)).run (afterFetches z k) =
        (.ok (off,seg,next,rip,rsp),afterFetches z l))
    (rel : Handle_RIP_Relative_Address c.address_size rip off next = .ok p)
    (can : Canonical next) (val : BitVec 16)
    (good : ∀ z, Prefix.Variant i s z →
      (Logical_Mem_Read seg p 16 .Memory_Read .Normal_Alignment false).run (afterFetches z l) =
        (.ok val,dataAccess (afterFetches z l) "load"))
    (hn : Is_Null_Segment_Selector (val : Runtime.Bits 16) = .ok false)
    (hl : Is_Local_Segment_Selector (val : Runtime.Bits 16) = .ok false)
    (hidx : Segment_Selector.Index (val : Runtime.Bits 16) = 7) :
    PathReplay i s := by
  have src : Selector.Source inst i s := ⟨d.hardware,d.ldtr,gap⟩
  have here (z : BusCpu) (hz : Prefix.Variant i s z) : Selector.Source inst i (afterFetches z l) :=
    (src.variant hz).transfer rfl rfl
  have srcAt (z : BusCpu) (hz : Prefix.Variant i s z) : Selector.Source inst i {dataAccess (afterFetches z l) "load" with Next_IP := next} :=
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
  refine op.zeroFlag d b.endIP can (oracleSkip b.oracle 336) ("load" :: b.events) 0 s.GPR ?_
  intro z hz
  rw [form z hz]
  apply congrArg some
  unfold Instructions.VERW_MEMw
  spec_bind_with (ea z hz)
  spec_bind_with (liftM_run_of_ok rel _)
  rw [lock]
  spec_run_until [Current_Mode => Selector.mode (here z hz).hw, Logical_Mem_Read => good z hz]
  refine (Verify.entry7W (srcAt z hz) (val : Runtime.Bits 16) hn hl hidx).trans ?_
  refine congrArg (Prod.mk _) ?_
  refine (congrArg (fun t => Verify.flagged (DescriptorRead.afterLinear t) 0) (stay z hz)).trans ?_
  obtain ⟨hf,hb,hg⟩ := same z hz
  exact Verify.zfRead b 0 z s hf hz.rip hb hg

theorem Opcode.verWMemory (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (gap : WordAt s.external.ram 0x1200018 0x00cf13000000ffff)
    (k : Nat) (md : BitVec 2) (rm : BitVec 3) (hm : md ≠ 3)
    (form : op.RunsForm k (Instructions.VERW_MEMw (BitVec.add ip 2#64) c md rm)) : PathReplay i s := by
  obtain ⟨out,l,fault,ok,run⟩ := d.address op.legacy k (BitVec.add ip 2#64) md rm 1 hm
  cases out with
  | error err =>
    refine op.fetchError d l (fault err rfl) ?_
    intro z hz
    rw [form z hz]
    unfold Instructions.VERW_MEMw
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
      unfold Instructions.VERW_MEMw
      spec_bind_with (run z hz)
      spec_bind_with (liftM_run_of_ok rel _)
      rw [lock]
      rfl
    case false =>
      obtain ⟨_,hs⟩ := extra.segment d op.legacy which p
      have access : UserAccess.AccessState inst i s := ⟨d.hardware,d.memory.holes,d.memory.slots i⟩
      have src : Selector.Source inst i s := ⟨d.hardware,d.ldtr,gap⟩
      have w16 : UserAccess.Width 16 := by unfold UserAccess.Width; omega
      rcases UserAccess.read (access.after l).hardware (access.after l).holes (access.after l).backed hs
          w16 .Normal_Alignment .Memory_Read (.inl rfl) false (by simp) (by simp) with
        ⟨err,bad,fail⟩ | ⟨val,good⟩
      · let e := MemEffect.mk (afterFetches (afterFetches s l) 1).oracle [] []
        have hc : UserAccess.Confined i e.stores := by
          intro _ hit
          contradiction
        refine (op.memoryFault d (Regs.linear s s.Next_IP s.RFLAGS) (.refl _) e hc bad ?_).path
        intro z hz
        rw [form z hz]
        apply congrArg some
        unfold Instructions.VERW_MEMw
        spec_bind_with (run z hz)
        spec_bind_with (liftM_run_of_ok rel _)
        rw [lock]
        spec_run_until [Current_Mode => Selector.mode ((src.variant hz).transfer rfl rfl :
          Selector.Source inst i (afterFetches z l)).hw]
        refine (specM_bind_run_error _ _ (fail _ (UserAccess.variantAfter hz l))).trans ?_
        obtain ⟨_,_,_,_,rfl⟩ := hz
        rfl
      · have good' (z : BusCpu) (hz : Prefix.Variant i s z) := good _ (UserAccess.variantAfter hz l)
        rcases Lar.classify ((val : Runtime.Bits 16)) with
          hn | ⟨hn,hl⟩ | ⟨hn,hl,out⟩ | ⟨hn,hl,hidx|hidx|hidx|hidx|hidx|hidx|hidx⟩
        · exact verWMemNull op d gap k l md rm form lock run rel can val good' hn
        · exact verWMemLdt op d gap k l md rm form lock run rel can val good' hn hl
        · exact verWMemOutside op d gap k l md rm form lock run rel can val good' hn hl out
        · exact verWMemE1 op d gap k l md rm form lock run rel can val good' hn hl hidx
        · exact verWMemE2 op d gap k l md rm form lock run rel can val good' hn hl hidx
        · exact verWMemE3 op d gap k l md rm form lock run rel can val good' hn hl hidx
        · exact verWMemE4 op d gap k l md rm form lock run rel can val good' hn hl hidx
        · exact verWMemE5 op d gap k l md rm form lock run rel can val good' hn hl hidx
        · exact verWMemE6 op d gap k l md rm form lock run rel can val good' hn hl hidx
        · exact verWMemE7 op d gap k l md rm form lock run rel can val good' hn hl hidx

end Kernel.Proofs.Direct.UserInstr
