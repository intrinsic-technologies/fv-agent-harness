import Kernel.Proofs.UserInstrSystemGroupLsl

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Statement
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

namespace Lsl

theorem narrow {w : Int} (hw : w = 16 ∨ w = 32 ∨ w = 64) :
    Std.Integer.Min w 32 = 16 ∨ Std.Integer.Min w 32 = 32 := by
  rcases hw with rfl | rfl | rfl <;> decide

theorem acceptedRead (b : Branch.Before) (z s : BusCpu) (hf : z.RFLAGS = s.RFLAGS)
    (hr : z.RIP = s.RIP) (hb : z.Branch_Taken = s.Branch_Taken) (hg : z.GPR = s.GPR) :
    accepted (DescriptorRead.afterLinear (b.start z)) =
      Regs.apply ⟨Runtime.setSlice s.RFLAGS 6 1 1,b.endIP,s.RIP,s.Branch_Taken,s.GPR⟩
        ((MemEffect.mk (oracleSkip b.oracle 336) ("load" :: b.events) []).apply z) := by
  rw [← hf,← hr,← hb,← hg]
  rfl

theorem acceptedWrite (b : Branch.Before) (w : Int) (z s : BusCpu) (hf : z.RFLAGS = s.RFLAGS)
    (hr : z.RIP = s.RIP) (hb : z.Branch_Taken = s.Branch_Taken) (hg : z.GPR = s.GPR)
    (r : BitVec 5) (val : BitVec w.toNat) :
    {accepted (DescriptorRead.afterLinear (b.start z)) with
      GPR := (Vector.set (accepted (DescriptorRead.afterLinear (b.start z))).GPR (gprIndex r)
        (mergeGPR w.toNat val (accepted (DescriptorRead.afterLinear (b.start z))).GPR[gprIndex r]))} =
      Regs.apply ⟨Runtime.setSlice s.RFLAGS 6 1 1,b.endIP,s.RIP,s.Branch_Taken,
          Vector.set s.GPR (gprIndex r) (mergeGPR w.toNat val s.GPR[gprIndex r])⟩
        ((MemEffect.mk (oracleSkip b.oracle 336) ("load" :: b.events) []).apply z) := by
  rw [acceptedRead b z s hf hr hb hg]
  rfl

end Lsl

open Lsl
variable [inst : Bindings] {i : Fin 16} {s : BusCpu} {c : Instruction_Context}
  {ip : Addr} {x : BitVec 8} {n j : Nat} {keep : Bool}

private theorem lslRegNull (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (gap : WordAt s.external.ram 0x1200018 0x00cf13000000ffff) (k : Nat) (reg rm : BitVec 3)
    (form : op.RunsForm k (Instructions.LSL_GPRv_GPRz (BitVec.add ip 2#64) c reg rm))
    (lock : c.lock_prefix_present = false)
    (hn : Is_Null_Segment_Selector ((s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (Std.Integer.Min c.operand_size 32).toNat :
      Runtime.Bits (Std.Integer.Min c.operand_size 32))[0 +: 16]) = .ok true) :
    PathReplay i s := by
  have src : Selector.Source inst i s := ⟨d.hardware,d.ldtr,gap⟩
  have hw := op.legacy.operand
  have hw' := narrow hw
  have here (z : BusCpu) (hz : Prefix.Variant i s z) : Selector.Source inst i (afterFetches z k) :=
    (src.variant hz).transfer rfl rfl
  have srcAt (z : BusCpu) (hz : Prefix.Variant i s z) : Selector.Source inst i {afterFetches z k with Next_IP := BitVec.add ip 2#64} :=
    (here z hz).transfer rfl rfl
  have next : Canonical (BitVec.add ip 2#64) := Canonical.next (op.low d) (k := 2) (by decide)
  have read (z : BusCpu) (hz : Prefix.Variant i s z) :
      (Read_GPR (gprNumber c.rex_b4 c.rex_b3 rm) (Std.Integer.Min c.operand_size 32)).run (afterFetches z k) =
        (.ok (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (Std.Integer.Min c.operand_size 32).toNat :
      Runtime.Bits (Std.Integer.Min c.operand_size 32)),afterFetches z k) := by
    rw [readGPR_run _ _ _ (by omega) (by omega) (d.mode.after hz k),hz.gpr k]
  let b : Branch.Before := ⟨BitVec.add ip 2#64,(afterFetches s k).oracle,[]⟩
  have stay (z : BusCpu) (hz : Prefix.Variant i s z) : {afterFetches z k with Next_IP := BitVec.add ip 2#64} = b.start z := by
    obtain ⟨_,_,_,_,rfl⟩ := hz
    rfl
  have same (z : BusCpu) (hz : Prefix.Variant i s z) :
      z.RFLAGS = s.RFLAGS ∧ z.Branch_Taken = s.Branch_Taken ∧ z.GPR = s.GPR := by
    obtain ⟨_,_,_,_,rfl⟩ := hz
    exact ⟨rfl,rfl,rfl⟩
  refine op.zeroFlag d b.endIP next (b.oracle.take c.operand_size.toNat).2 b.events 0 s.GPR ?_
  intro z hz
  rw [form z hz]
  apply congrArg some
  obtain ⟨_,hr⟩ := Lsl.null (t := {afterFetches z k with Next_IP := BitVec.add ip 2#64}) (srcAt z hz).hw hw hw' (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (Std.Integer.Min c.operand_size 32).toNat :
      Runtime.Bits (Std.Integer.Min c.operand_size 32)) hn
  unfold Instructions.LSL_GPRv_GPRz
  rw [lock]
  spec_run [Read_GPR => read z hz, Current_Mode => Selector.mode (here z hz).hw,
    Instructions.Operations.LSL => hr]
  refine congrArg (Prod.mk _) ?_
  refine (congrArg (fun t => Lar.failed t c.operand_size) (stay z hz)).trans ?_
  obtain ⟨hf,hb,hg⟩ := same z hz
  exact Lar.failedHere b c.operand_size z s hf hz.rip hb hg

private theorem lslRegLdt (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (gap : WordAt s.external.ram 0x1200018 0x00cf13000000ffff) (k : Nat) (reg rm : BitVec 3)
    (form : op.RunsForm k (Instructions.LSL_GPRv_GPRz (BitVec.add ip 2#64) c reg rm))
    (lock : c.lock_prefix_present = false)
    (hn : Is_Null_Segment_Selector ((s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (Std.Integer.Min c.operand_size 32).toNat :
      Runtime.Bits (Std.Integer.Min c.operand_size 32))[0 +: 16]) = .ok false)
    (hl : Is_Local_Segment_Selector ((s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (Std.Integer.Min c.operand_size 32).toNat :
      Runtime.Bits (Std.Integer.Min c.operand_size 32))[0 +: 16]) = .ok true) :
    PathReplay i s := by
  have src : Selector.Source inst i s := ⟨d.hardware,d.ldtr,gap⟩
  have hw := op.legacy.operand
  have hw' := narrow hw
  have here (z : BusCpu) (hz : Prefix.Variant i s z) : Selector.Source inst i (afterFetches z k) :=
    (src.variant hz).transfer rfl rfl
  have srcAt (z : BusCpu) (hz : Prefix.Variant i s z) : Selector.Source inst i {afterFetches z k with Next_IP := BitVec.add ip 2#64} :=
    (here z hz).transfer rfl rfl
  have next : Canonical (BitVec.add ip 2#64) := Canonical.next (op.low d) (k := 2) (by decide)
  have read (z : BusCpu) (hz : Prefix.Variant i s z) :
      (Read_GPR (gprNumber c.rex_b4 c.rex_b3 rm) (Std.Integer.Min c.operand_size 32)).run (afterFetches z k) =
        (.ok (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (Std.Integer.Min c.operand_size 32).toNat :
      Runtime.Bits (Std.Integer.Min c.operand_size 32)),afterFetches z k) := by
    rw [readGPR_run _ _ _ (by omega) (by omega) (d.mode.after hz k),hz.gpr k]
  let b : Branch.Before := ⟨BitVec.add ip 2#64,(afterFetches s k).oracle,[]⟩
  have stay (z : BusCpu) (hz : Prefix.Variant i s z) : {afterFetches z k with Next_IP := BitVec.add ip 2#64} = b.start z := by
    obtain ⟨_,_,_,_,rfl⟩ := hz
    rfl
  have same (z : BusCpu) (hz : Prefix.Variant i s z) :
      z.RFLAGS = s.RFLAGS ∧ z.Branch_Taken = s.Branch_Taken ∧ z.GPR = s.GPR := by
    obtain ⟨_,_,_,_,rfl⟩ := hz
    exact ⟨rfl,rfl,rfl⟩
  refine op.zeroFlag d b.endIP next (b.oracle.take c.operand_size.toNat).2 b.events 0 s.GPR ?_
  intro z hz
  rw [form z hz]
  apply congrArg some
  obtain ⟨_,hr⟩ := Lsl.ldt hw hw' (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (Std.Integer.Min c.operand_size 32).toNat :
      Runtime.Bits (Std.Integer.Min c.operand_size 32)) (srcAt z hz) hn hl
  unfold Instructions.LSL_GPRv_GPRz
  rw [lock]
  spec_run [Read_GPR => read z hz, Current_Mode => Selector.mode (here z hz).hw,
    Instructions.Operations.LSL => hr]
  refine congrArg (Prod.mk _) ?_
  refine (congrArg (fun t => Lar.failed t c.operand_size) (stay z hz)).trans ?_
  obtain ⟨hf,hb,hg⟩ := same z hz
  exact Lar.failedHere b c.operand_size z s hf hz.rip hb hg

private theorem lslRegOutside (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (gap : WordAt s.external.ram 0x1200018 0x00cf13000000ffff) (k : Nat) (reg rm : BitVec 3)
    (form : op.RunsForm k (Instructions.LSL_GPRv_GPRz (BitVec.add ip 2#64) c reg rm))
    (lock : c.lock_prefix_present = false)
    (hn : Is_Null_Segment_Selector ((s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (Std.Integer.Min c.operand_size 32).toNat :
      Runtime.Bits (Std.Integer.Min c.operand_size 32))[0 +: 16]) = .ok false)
    (hl : Is_Local_Segment_Selector ((s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (Std.Integer.Min c.operand_size 32).toNat :
      Runtime.Bits (Std.Integer.Min c.operand_size 32))[0 +: 16]) = .ok false)
    (out : ¬ DescriptorRead.descriptorOffset ((s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (Std.Integer.Min c.operand_size 32).toNat :
      Runtime.Bits (Std.Integer.Min c.operand_size 32))[0 +: 16]) + 8 ≤ 64) :
    PathReplay i s := by
  have src : Selector.Source inst i s := ⟨d.hardware,d.ldtr,gap⟩
  have hw := op.legacy.operand
  have hw' := narrow hw
  have here (z : BusCpu) (hz : Prefix.Variant i s z) : Selector.Source inst i (afterFetches z k) :=
    (src.variant hz).transfer rfl rfl
  have srcAt (z : BusCpu) (hz : Prefix.Variant i s z) : Selector.Source inst i {afterFetches z k with Next_IP := BitVec.add ip 2#64} :=
    (here z hz).transfer rfl rfl
  have next : Canonical (BitVec.add ip 2#64) := Canonical.next (op.low d) (k := 2) (by decide)
  have read (z : BusCpu) (hz : Prefix.Variant i s z) :
      (Read_GPR (gprNumber c.rex_b4 c.rex_b3 rm) (Std.Integer.Min c.operand_size 32)).run (afterFetches z k) =
        (.ok (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (Std.Integer.Min c.operand_size 32).toNat :
      Runtime.Bits (Std.Integer.Min c.operand_size 32)),afterFetches z k) := by
    rw [readGPR_run _ _ _ (by omega) (by omega) (d.mode.after hz k),hz.gpr k]
  let b : Branch.Before := ⟨BitVec.add ip 2#64,(afterFetches s k).oracle,[]⟩
  have stay (z : BusCpu) (hz : Prefix.Variant i s z) : {afterFetches z k with Next_IP := BitVec.add ip 2#64} = b.start z := by
    obtain ⟨_,_,_,_,rfl⟩ := hz
    rfl
  have same (z : BusCpu) (hz : Prefix.Variant i s z) :
      z.RFLAGS = s.RFLAGS ∧ z.Branch_Taken = s.Branch_Taken ∧ z.GPR = s.GPR := by
    obtain ⟨_,_,_,_,rfl⟩ := hz
    exact ⟨rfl,rfl,rfl⟩
  refine op.zeroFlag d b.endIP next (b.oracle.take c.operand_size.toNat).2 b.events 0 s.GPR ?_
  intro z hz
  rw [form z hz]
  apply congrArg some
  obtain ⟨_,hr⟩ := Lsl.outside hw hw' (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (Std.Integer.Min c.operand_size 32).toNat :
      Runtime.Bits (Std.Integer.Min c.operand_size 32)) (srcAt z hz) hn hl out
  unfold Instructions.LSL_GPRv_GPRz
  rw [lock]
  spec_run [Read_GPR => read z hz, Current_Mode => Selector.mode (here z hz).hw,
    Instructions.Operations.LSL => hr]
  refine congrArg (Prod.mk _) ?_
  refine (congrArg (fun t => Lar.failed t c.operand_size) (stay z hz)).trans ?_
  obtain ⟨hf,hb,hg⟩ := same z hz
  exact Lar.failedHere b c.operand_size z s hf hz.rip hb hg

private theorem lslRegKernelCode (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (gap : WordAt s.external.ram 0x1200018 0x00cf13000000ffff) (k : Nat) (reg rm : BitVec 3)
    (form : op.RunsForm k (Instructions.LSL_GPRv_GPRz (BitVec.add ip 2#64) c reg rm))
    (lock : c.lock_prefix_present = false)
    (hn : Is_Null_Segment_Selector ((s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (Std.Integer.Min c.operand_size 32).toNat :
      Runtime.Bits (Std.Integer.Min c.operand_size 32))[0 +: 16]) = .ok false)
    (hl : Is_Local_Segment_Selector ((s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (Std.Integer.Min c.operand_size 32).toNat :
      Runtime.Bits (Std.Integer.Min c.operand_size 32))[0 +: 16]) = .ok false)
    (hidx : Segment_Selector.Index ((s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (Std.Integer.Min c.operand_size 32).toNat :
      Runtime.Bits (Std.Integer.Min c.operand_size 32))[0 +: 16]) = 1) :
    PathReplay i s := by
  have src : Selector.Source inst i s := ⟨d.hardware,d.ldtr,gap⟩
  have hw := op.legacy.operand
  have hw' := narrow hw
  have here (z : BusCpu) (hz : Prefix.Variant i s z) : Selector.Source inst i (afterFetches z k) :=
    (src.variant hz).transfer rfl rfl
  have srcAt (z : BusCpu) (hz : Prefix.Variant i s z) : Selector.Source inst i {afterFetches z k with Next_IP := BitVec.add ip 2#64} :=
    (here z hz).transfer rfl rfl
  have next : Canonical (BitVec.add ip 2#64) := Canonical.next (op.low d) (k := 2) (by decide)
  have read (z : BusCpu) (hz : Prefix.Variant i s z) :
      (Read_GPR (gprNumber c.rex_b4 c.rex_b3 rm) (Std.Integer.Min c.operand_size 32)).run (afterFetches z k) =
        (.ok (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (Std.Integer.Min c.operand_size 32).toNat :
      Runtime.Bits (Std.Integer.Min c.operand_size 32)),afterFetches z k) := by
    rw [readGPR_run _ _ _ (by omega) (by omega) (d.mode.after hz k),hz.gpr k]
  let b : Branch.Before := ⟨BitVec.add ip 2#64,(afterFetches s k).oracle,[]⟩
  have stay (z : BusCpu) (hz : Prefix.Variant i s z) : {afterFetches z k with Next_IP := BitVec.add ip 2#64} = b.start z := by
    obtain ⟨_,_,_,_,rfl⟩ := hz
    rfl
  have same (z : BusCpu) (hz : Prefix.Variant i s z) :
      z.RFLAGS = s.RFLAGS ∧ z.Branch_Taken = s.Branch_Taken ∧ z.GPR = s.GPR := by
    obtain ⟨_,_,_,_,rfl⟩ := hz
    exact ⟨rfl,rfl,rfl⟩
  refine op.zeroFlag d b.endIP next ((oracleSkip b.oracle 336).take c.operand_size.toNat).2
    ("load" :: b.events) 0 s.GPR ?_
  intro z hz
  rw [form z hz]
  apply congrArg some
  obtain ⟨_,hr⟩ := Lsl.kernelCode hw hw' (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (Std.Integer.Min c.operand_size 32).toNat :
      Runtime.Bits (Std.Integer.Min c.operand_size 32)) (srcAt z hz) hn hl hidx
  unfold Instructions.LSL_GPRv_GPRz
  rw [lock]
  spec_run [Read_GPR => read z hz, Current_Mode => Selector.mode (here z hz).hw,
    Instructions.Operations.LSL => hr]
  refine congrArg (Prod.mk _) ?_
  refine (congrArg (fun t => Lar.failed (DescriptorRead.afterLinear t) c.operand_size)
    (stay z hz)).trans ?_
  obtain ⟨hf,hb,hg⟩ := same z hz
  exact Lar.failedRead b c.operand_size z s hf hz.rip hb hg

private theorem lslRegKernelData (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (gap : WordAt s.external.ram 0x1200018 0x00cf13000000ffff) (k : Nat) (reg rm : BitVec 3)
    (form : op.RunsForm k (Instructions.LSL_GPRv_GPRz (BitVec.add ip 2#64) c reg rm))
    (lock : c.lock_prefix_present = false)
    (hn : Is_Null_Segment_Selector ((s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (Std.Integer.Min c.operand_size 32).toNat :
      Runtime.Bits (Std.Integer.Min c.operand_size 32))[0 +: 16]) = .ok false)
    (hl : Is_Local_Segment_Selector ((s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (Std.Integer.Min c.operand_size 32).toNat :
      Runtime.Bits (Std.Integer.Min c.operand_size 32))[0 +: 16]) = .ok false)
    (hidx : Segment_Selector.Index ((s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (Std.Integer.Min c.operand_size 32).toNat :
      Runtime.Bits (Std.Integer.Min c.operand_size 32))[0 +: 16]) = 2) :
    PathReplay i s := by
  have src : Selector.Source inst i s := ⟨d.hardware,d.ldtr,gap⟩
  have hw := op.legacy.operand
  have hw' := narrow hw
  have here (z : BusCpu) (hz : Prefix.Variant i s z) : Selector.Source inst i (afterFetches z k) :=
    (src.variant hz).transfer rfl rfl
  have srcAt (z : BusCpu) (hz : Prefix.Variant i s z) : Selector.Source inst i {afterFetches z k with Next_IP := BitVec.add ip 2#64} :=
    (here z hz).transfer rfl rfl
  have next : Canonical (BitVec.add ip 2#64) := Canonical.next (op.low d) (k := 2) (by decide)
  have read (z : BusCpu) (hz : Prefix.Variant i s z) :
      (Read_GPR (gprNumber c.rex_b4 c.rex_b3 rm) (Std.Integer.Min c.operand_size 32)).run (afterFetches z k) =
        (.ok (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (Std.Integer.Min c.operand_size 32).toNat :
      Runtime.Bits (Std.Integer.Min c.operand_size 32)),afterFetches z k) := by
    rw [readGPR_run _ _ _ (by omega) (by omega) (d.mode.after hz k),hz.gpr k]
  let b : Branch.Before := ⟨BitVec.add ip 2#64,(afterFetches s k).oracle,[]⟩
  have stay (z : BusCpu) (hz : Prefix.Variant i s z) : {afterFetches z k with Next_IP := BitVec.add ip 2#64} = b.start z := by
    obtain ⟨_,_,_,_,rfl⟩ := hz
    rfl
  have same (z : BusCpu) (hz : Prefix.Variant i s z) :
      z.RFLAGS = s.RFLAGS ∧ z.Branch_Taken = s.Branch_Taken ∧ z.GPR = s.GPR := by
    obtain ⟨_,_,_,_,rfl⟩ := hz
    exact ⟨rfl,rfl,rfl⟩
  refine op.zeroFlag d b.endIP next ((oracleSkip b.oracle 336).take c.operand_size.toNat).2
    ("load" :: b.events) 0 s.GPR ?_
  intro z hz
  rw [form z hz]
  apply congrArg some
  obtain ⟨_,hr⟩ := Lsl.kernelData hw hw' (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (Std.Integer.Min c.operand_size 32).toNat :
      Runtime.Bits (Std.Integer.Min c.operand_size 32)) (srcAt z hz) hn hl hidx
  unfold Instructions.LSL_GPRv_GPRz
  rw [lock]
  spec_run [Read_GPR => read z hz, Current_Mode => Selector.mode (here z hz).hw,
    Instructions.Operations.LSL => hr]
  refine congrArg (Prod.mk _) ?_
  refine (congrArg (fun t => Lar.failed (DescriptorRead.afterLinear t) c.operand_size)
    (stay z hz)).trans ?_
  obtain ⟨hf,hb,hg⟩ := same z hz
  exact Lar.failedRead b c.operand_size z s hf hz.rip hb hg

private theorem lslRegAbsentData (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (gap : WordAt s.external.ram 0x1200018 0x00cf13000000ffff) (k : Nat) (reg rm : BitVec 3)
    (form : op.RunsForm k (Instructions.LSL_GPRv_GPRz (BitVec.add ip 2#64) c reg rm))
    (lock : c.lock_prefix_present = false)
    (hn : Is_Null_Segment_Selector ((s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (Std.Integer.Min c.operand_size 32).toNat :
      Runtime.Bits (Std.Integer.Min c.operand_size 32))[0 +: 16]) = .ok false)
    (hl : Is_Local_Segment_Selector ((s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (Std.Integer.Min c.operand_size 32).toNat :
      Runtime.Bits (Std.Integer.Min c.operand_size 32))[0 +: 16]) = .ok false)
    (hidx : Segment_Selector.Index ((s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (Std.Integer.Min c.operand_size 32).toNat :
      Runtime.Bits (Std.Integer.Min c.operand_size 32))[0 +: 16]) = 3) :
    PathReplay i s := by
  have src : Selector.Source inst i s := ⟨d.hardware,d.ldtr,gap⟩
  have hw := op.legacy.operand
  have hw' := narrow hw
  have here (z : BusCpu) (hz : Prefix.Variant i s z) : Selector.Source inst i (afterFetches z k) :=
    (src.variant hz).transfer rfl rfl
  have srcAt (z : BusCpu) (hz : Prefix.Variant i s z) : Selector.Source inst i {afterFetches z k with Next_IP := BitVec.add ip 2#64} :=
    (here z hz).transfer rfl rfl
  have next : Canonical (BitVec.add ip 2#64) := Canonical.next (op.low d) (k := 2) (by decide)
  have read (z : BusCpu) (hz : Prefix.Variant i s z) :
      (Read_GPR (gprNumber c.rex_b4 c.rex_b3 rm) (Std.Integer.Min c.operand_size 32)).run (afterFetches z k) =
        (.ok (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (Std.Integer.Min c.operand_size 32).toNat :
      Runtime.Bits (Std.Integer.Min c.operand_size 32)),afterFetches z k) := by
    rw [readGPR_run _ _ _ (by omega) (by omega) (d.mode.after hz k),hz.gpr k]
  let b : Branch.Before := ⟨BitVec.add ip 2#64,(afterFetches s k).oracle,[]⟩
  have stay (z : BusCpu) (hz : Prefix.Variant i s z) : {afterFetches z k with Next_IP := BitVec.add ip 2#64} = b.start z := by
    obtain ⟨_,_,_,_,rfl⟩ := hz
    rfl
  have same (z : BusCpu) (hz : Prefix.Variant i s z) :
      z.RFLAGS = s.RFLAGS ∧ z.Branch_Taken = s.Branch_Taken ∧ z.GPR = s.GPR := by
    obtain ⟨_,_,_,_,rfl⟩ := hz
    exact ⟨rfl,rfl,rfl⟩
  refine op.zeroFlag d b.endIP next ((oracleSkip b.oracle 336).take c.operand_size.toNat).2
    ("load" :: b.events) 0 s.GPR ?_
  intro z hz
  rw [form z hz]
  apply congrArg some
  obtain ⟨_,hr⟩ := Lsl.absentData hw hw' (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (Std.Integer.Min c.operand_size 32).toNat :
      Runtime.Bits (Std.Integer.Min c.operand_size 32)) (srcAt z hz) hn hl hidx
  unfold Instructions.LSL_GPRv_GPRz
  rw [lock]
  spec_run [Read_GPR => read z hz, Current_Mode => Selector.mode (here z hz).hw,
    Instructions.Operations.LSL => hr]
  refine congrArg (Prod.mk _) ?_
  refine (congrArg (fun t => Lar.failed (DescriptorRead.afterLinear t) c.operand_size)
    (stay z hz)).trans ?_
  obtain ⟨hf,hb,hg⟩ := same z hz
  exact Lar.failedRead b c.operand_size z s hf hz.rip hb hg

private theorem lslRegUserData (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (gap : WordAt s.external.ram 0x1200018 0x00cf13000000ffff) (k : Nat) (reg rm : BitVec 3)
    (form : op.RunsForm k (Instructions.LSL_GPRv_GPRz (BitVec.add ip 2#64) c reg rm))
    (lock : c.lock_prefix_present = false)
    (hn : Is_Null_Segment_Selector ((s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (Std.Integer.Min c.operand_size 32).toNat :
      Runtime.Bits (Std.Integer.Min c.operand_size 32))[0 +: 16]) = .ok false)
    (hl : Is_Local_Segment_Selector ((s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (Std.Integer.Min c.operand_size 32).toNat :
      Runtime.Bits (Std.Integer.Min c.operand_size 32))[0 +: 16]) = .ok false)
    (hidx : Segment_Selector.Index ((s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (Std.Integer.Min c.operand_size 32).toNat :
      Runtime.Bits (Std.Integer.Min c.operand_size 32))[0 +: 16]) = 4) :
    PathReplay i s := by
  have src : Selector.Source inst i s := ⟨d.hardware,d.ldtr,gap⟩
  have hw := op.legacy.operand
  have hw' := narrow hw
  have here (z : BusCpu) (hz : Prefix.Variant i s z) : Selector.Source inst i (afterFetches z k) :=
    (src.variant hz).transfer rfl rfl
  have srcAt (z : BusCpu) (hz : Prefix.Variant i s z) : Selector.Source inst i {afterFetches z k with Next_IP := BitVec.add ip 2#64} :=
    (here z hz).transfer rfl rfl
  have next : Canonical (BitVec.add ip 2#64) := Canonical.next (op.low d) (k := 2) (by decide)
  have read (z : BusCpu) (hz : Prefix.Variant i s z) :
      (Read_GPR (gprNumber c.rex_b4 c.rex_b3 rm) (Std.Integer.Min c.operand_size 32)).run (afterFetches z k) =
        (.ok (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (Std.Integer.Min c.operand_size 32).toNat :
      Runtime.Bits (Std.Integer.Min c.operand_size 32)),afterFetches z k) := by
    rw [readGPR_run _ _ _ (by omega) (by omega) (d.mode.after hz k),hz.gpr k]
  let b : Branch.Before := ⟨BitVec.add ip 2#64,(afterFetches s k).oracle,[]⟩
  have stay (z : BusCpu) (hz : Prefix.Variant i s z) : {afterFetches z k with Next_IP := BitVec.add ip 2#64} = b.start z := by
    obtain ⟨_,_,_,_,rfl⟩ := hz
    rfl
  have same (z : BusCpu) (hz : Prefix.Variant i s z) :
      z.RFLAGS = s.RFLAGS ∧ z.Branch_Taken = s.Branch_Taken ∧ z.GPR = s.GPR := by
    obtain ⟨_,_,_,_,rfl⟩ := hz
    exact ⟨rfl,rfl,rfl⟩
  refine op.zeroFlag d b.endIP next (oracleSkip b.oracle 336) ("load" :: b.events) 1
    (Vector.set s.GPR (gprIndex (Runtime.concatBits (leftSize := 2) (rightSize := 3)
      (Runtime.concatBits (leftSize := 1) (rightSize := 1) c.rex_r4 c.rex_r3) reg)) (mergeGPR c.operand_size.toNat (Lsl.lslValue c.operand_size)
      s.GPR[gprIndex (Runtime.concatBits (leftSize := 2) (rightSize := 3)
      (Runtime.concatBits (leftSize := 1) (rightSize := 1) c.rex_r4 c.rex_r3) reg)])) ?_
  intro z hz
  rw [form z hz]
  apply congrArg some
  unfold Instructions.LSL_GPRv_GPRz
  rw [lock]
  spec_run [Read_GPR => read z hz, Current_Mode => Selector.mode (here z hz).hw,
    Instructions.Operations.LSL => Lsl.userData hw hw' (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (Std.Integer.Min c.operand_size 32).toNat :
      Runtime.Bits (Std.Integer.Min c.operand_size 32)) (srcAt z hz) hn hl hidx]
  refine (writeGPR_run (Lsl.accepted (DescriptorRead.afterLinear {afterFetches z k with Next_IP := BitVec.add ip 2#64})) _ _ (.inr hw) _
      ((d.mode.after hz k).of_cs_lma_eq rfl rfl)).trans ?_
  refine congrArg (Prod.mk _) ?_
  refine (congrArg (fun t => {Lsl.accepted (DescriptorRead.afterLinear t) with
      GPR := (Vector.set (Lsl.accepted (DescriptorRead.afterLinear t)).GPR (gprIndex (Runtime.concatBits (leftSize := 2) (rightSize := 3)
      (Runtime.concatBits (leftSize := 1) (rightSize := 1) c.rex_r4 c.rex_r3) reg))
        (mergeGPR c.operand_size.toNat (Lsl.lslValue c.operand_size)
          (Lsl.accepted (DescriptorRead.afterLinear t)).GPR[gprIndex (Runtime.concatBits (leftSize := 2) (rightSize := 3)
      (Runtime.concatBits (leftSize := 1) (rightSize := 1) c.rex_r4 c.rex_r3) reg)]))})
    (stay z hz)).trans ?_
  obtain ⟨hf,hb,hg⟩ := same z hz
  exact Lsl.acceptedWrite b c.operand_size z s hf hz.rip hb hg (Runtime.concatBits (leftSize := 2) (rightSize := 3)
      (Runtime.concatBits (leftSize := 1) (rightSize := 1) c.rex_r4 c.rex_r3) reg) (Lsl.lslValue c.operand_size)

private theorem lslRegUserCode (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (gap : WordAt s.external.ram 0x1200018 0x00cf13000000ffff) (k : Nat) (reg rm : BitVec 3)
    (form : op.RunsForm k (Instructions.LSL_GPRv_GPRz (BitVec.add ip 2#64) c reg rm))
    (lock : c.lock_prefix_present = false)
    (hn : Is_Null_Segment_Selector ((s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (Std.Integer.Min c.operand_size 32).toNat :
      Runtime.Bits (Std.Integer.Min c.operand_size 32))[0 +: 16]) = .ok false)
    (hl : Is_Local_Segment_Selector ((s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (Std.Integer.Min c.operand_size 32).toNat :
      Runtime.Bits (Std.Integer.Min c.operand_size 32))[0 +: 16]) = .ok false)
    (hidx : Segment_Selector.Index ((s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (Std.Integer.Min c.operand_size 32).toNat :
      Runtime.Bits (Std.Integer.Min c.operand_size 32))[0 +: 16]) = 5) :
    PathReplay i s := by
  have src : Selector.Source inst i s := ⟨d.hardware,d.ldtr,gap⟩
  have hw := op.legacy.operand
  have hw' := narrow hw
  have here (z : BusCpu) (hz : Prefix.Variant i s z) : Selector.Source inst i (afterFetches z k) :=
    (src.variant hz).transfer rfl rfl
  have srcAt (z : BusCpu) (hz : Prefix.Variant i s z) : Selector.Source inst i {afterFetches z k with Next_IP := BitVec.add ip 2#64} :=
    (here z hz).transfer rfl rfl
  have next : Canonical (BitVec.add ip 2#64) := Canonical.next (op.low d) (k := 2) (by decide)
  have read (z : BusCpu) (hz : Prefix.Variant i s z) :
      (Read_GPR (gprNumber c.rex_b4 c.rex_b3 rm) (Std.Integer.Min c.operand_size 32)).run (afterFetches z k) =
        (.ok (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (Std.Integer.Min c.operand_size 32).toNat :
      Runtime.Bits (Std.Integer.Min c.operand_size 32)),afterFetches z k) := by
    rw [readGPR_run _ _ _ (by omega) (by omega) (d.mode.after hz k),hz.gpr k]
  let b : Branch.Before := ⟨BitVec.add ip 2#64,(afterFetches s k).oracle,[]⟩
  have stay (z : BusCpu) (hz : Prefix.Variant i s z) : {afterFetches z k with Next_IP := BitVec.add ip 2#64} = b.start z := by
    obtain ⟨_,_,_,_,rfl⟩ := hz
    rfl
  have same (z : BusCpu) (hz : Prefix.Variant i s z) :
      z.RFLAGS = s.RFLAGS ∧ z.Branch_Taken = s.Branch_Taken ∧ z.GPR = s.GPR := by
    obtain ⟨_,_,_,_,rfl⟩ := hz
    exact ⟨rfl,rfl,rfl⟩
  refine op.zeroFlag d b.endIP next (oracleSkip b.oracle 336) ("load" :: b.events) 1
    (Vector.set s.GPR (gprIndex (Runtime.concatBits (leftSize := 2) (rightSize := 3)
      (Runtime.concatBits (leftSize := 1) (rightSize := 1) c.rex_r4 c.rex_r3) reg)) (mergeGPR c.operand_size.toNat (Lsl.lslValue c.operand_size)
      s.GPR[gprIndex (Runtime.concatBits (leftSize := 2) (rightSize := 3)
      (Runtime.concatBits (leftSize := 1) (rightSize := 1) c.rex_r4 c.rex_r3) reg)])) ?_
  intro z hz
  rw [form z hz]
  apply congrArg some
  unfold Instructions.LSL_GPRv_GPRz
  rw [lock]
  spec_run [Read_GPR => read z hz, Current_Mode => Selector.mode (here z hz).hw,
    Instructions.Operations.LSL => Lsl.userCode hw hw' (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (Std.Integer.Min c.operand_size 32).toNat :
      Runtime.Bits (Std.Integer.Min c.operand_size 32)) (srcAt z hz) hn hl hidx]
  refine (writeGPR_run (Lsl.accepted (DescriptorRead.afterLinear {afterFetches z k with Next_IP := BitVec.add ip 2#64})) _ _ (.inr hw) _
      ((d.mode.after hz k).of_cs_lma_eq rfl rfl)).trans ?_
  refine congrArg (Prod.mk _) ?_
  refine (congrArg (fun t => {Lsl.accepted (DescriptorRead.afterLinear t) with
      GPR := (Vector.set (Lsl.accepted (DescriptorRead.afterLinear t)).GPR (gprIndex (Runtime.concatBits (leftSize := 2) (rightSize := 3)
      (Runtime.concatBits (leftSize := 1) (rightSize := 1) c.rex_r4 c.rex_r3) reg))
        (mergeGPR c.operand_size.toNat (Lsl.lslValue c.operand_size)
          (Lsl.accepted (DescriptorRead.afterLinear t)).GPR[gprIndex (Runtime.concatBits (leftSize := 2) (rightSize := 3)
      (Runtime.concatBits (leftSize := 1) (rightSize := 1) c.rex_r4 c.rex_r3) reg)]))})
    (stay z hz)).trans ?_
  obtain ⟨hf,hb,hg⟩ := same z hz
  exact Lsl.acceptedWrite b c.operand_size z s hf hz.rip hb hg (Runtime.concatBits (leftSize := 2) (rightSize := 3)
      (Runtime.concatBits (leftSize := 1) (rightSize := 1) c.rex_r4 c.rex_r3) reg) (Lsl.lslValue c.operand_size)

private theorem lslRegBusyTask (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (gap : WordAt s.external.ram 0x1200018 0x00cf13000000ffff) (k : Nat) (reg rm : BitVec 3)
    (form : op.RunsForm k (Instructions.LSL_GPRv_GPRz (BitVec.add ip 2#64) c reg rm))
    (lock : c.lock_prefix_present = false)
    (hn : Is_Null_Segment_Selector ((s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (Std.Integer.Min c.operand_size 32).toNat :
      Runtime.Bits (Std.Integer.Min c.operand_size 32))[0 +: 16]) = .ok false)
    (hl : Is_Local_Segment_Selector ((s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (Std.Integer.Min c.operand_size 32).toNat :
      Runtime.Bits (Std.Integer.Min c.operand_size 32))[0 +: 16]) = .ok false)
    (hidx : Segment_Selector.Index ((s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (Std.Integer.Min c.operand_size 32).toNat :
      Runtime.Bits (Std.Integer.Min c.operand_size 32))[0 +: 16]) = 6) :
    PathReplay i s := by
  have src : Selector.Source inst i s := ⟨d.hardware,d.ldtr,gap⟩
  have hw := op.legacy.operand
  have hw' := narrow hw
  have here (z : BusCpu) (hz : Prefix.Variant i s z) : Selector.Source inst i (afterFetches z k) :=
    (src.variant hz).transfer rfl rfl
  have srcAt (z : BusCpu) (hz : Prefix.Variant i s z) : Selector.Source inst i {afterFetches z k with Next_IP := BitVec.add ip 2#64} :=
    (here z hz).transfer rfl rfl
  have next : Canonical (BitVec.add ip 2#64) := Canonical.next (op.low d) (k := 2) (by decide)
  have read (z : BusCpu) (hz : Prefix.Variant i s z) :
      (Read_GPR (gprNumber c.rex_b4 c.rex_b3 rm) (Std.Integer.Min c.operand_size 32)).run (afterFetches z k) =
        (.ok (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (Std.Integer.Min c.operand_size 32).toNat :
      Runtime.Bits (Std.Integer.Min c.operand_size 32)),afterFetches z k) := by
    rw [readGPR_run _ _ _ (by omega) (by omega) (d.mode.after hz k),hz.gpr k]
  let b : Branch.Before := ⟨BitVec.add ip 2#64,(afterFetches s k).oracle,[]⟩
  have stay (z : BusCpu) (hz : Prefix.Variant i s z) : {afterFetches z k with Next_IP := BitVec.add ip 2#64} = b.start z := by
    obtain ⟨_,_,_,_,rfl⟩ := hz
    rfl
  have same (z : BusCpu) (hz : Prefix.Variant i s z) :
      z.RFLAGS = s.RFLAGS ∧ z.Branch_Taken = s.Branch_Taken ∧ z.GPR = s.GPR := by
    obtain ⟨_,_,_,_,rfl⟩ := hz
    exact ⟨rfl,rfl,rfl⟩
  refine op.zeroFlag d b.endIP next ((oracleSkip (oracleSkip b.oracle 336) 336).take c.operand_size.toNat).2
    ("load" :: "load" :: b.events) 0 s.GPR ?_
  intro z hz
  rw [form z hz]
  apply congrArg some
  obtain ⟨_,hr⟩ := Lsl.busyTask hw hw' (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (Std.Integer.Min c.operand_size 32).toNat :
      Runtime.Bits (Std.Integer.Min c.operand_size 32)) (srcAt z hz) hn hl hidx
  unfold Instructions.LSL_GPRv_GPRz
  rw [lock]
  spec_run [Read_GPR => read z hz, Current_Mode => Selector.mode (here z hz).hw,
    Instructions.Operations.LSL => hr]
  refine congrArg (Prod.mk _) ?_
  refine (congrArg (fun t => Lar.failed (DescriptorRead.afterLinear (DescriptorRead.afterLinear t))
    c.operand_size) (stay z hz)).trans ?_
  obtain ⟨hf,hb,hg⟩ := same z hz
  exact Lar.failedRead ⟨b.endIP,oracleSkip b.oracle 336,"load" :: b.events⟩ c.operand_size z s hf
    hz.rip hb hg

private theorem lslRegReservedZero (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (gap : WordAt s.external.ram 0x1200018 0x00cf13000000ffff) (k : Nat) (reg rm : BitVec 3)
    (form : op.RunsForm k (Instructions.LSL_GPRv_GPRz (BitVec.add ip 2#64) c reg rm))
    (lock : c.lock_prefix_present = false)
    (hn : Is_Null_Segment_Selector ((s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (Std.Integer.Min c.operand_size 32).toNat :
      Runtime.Bits (Std.Integer.Min c.operand_size 32))[0 +: 16]) = .ok false)
    (hl : Is_Local_Segment_Selector ((s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (Std.Integer.Min c.operand_size 32).toNat :
      Runtime.Bits (Std.Integer.Min c.operand_size 32))[0 +: 16]) = .ok false)
    (hidx : Segment_Selector.Index ((s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (Std.Integer.Min c.operand_size 32).toNat :
      Runtime.Bits (Std.Integer.Min c.operand_size 32))[0 +: 16]) = 7) :
    PathReplay i s := by
  have src : Selector.Source inst i s := ⟨d.hardware,d.ldtr,gap⟩
  have hw := op.legacy.operand
  have hw' := narrow hw
  have here (z : BusCpu) (hz : Prefix.Variant i s z) : Selector.Source inst i (afterFetches z k) :=
    (src.variant hz).transfer rfl rfl
  have srcAt (z : BusCpu) (hz : Prefix.Variant i s z) : Selector.Source inst i {afterFetches z k with Next_IP := BitVec.add ip 2#64} :=
    (here z hz).transfer rfl rfl
  have next : Canonical (BitVec.add ip 2#64) := Canonical.next (op.low d) (k := 2) (by decide)
  have read (z : BusCpu) (hz : Prefix.Variant i s z) :
      (Read_GPR (gprNumber c.rex_b4 c.rex_b3 rm) (Std.Integer.Min c.operand_size 32)).run (afterFetches z k) =
        (.ok (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (Std.Integer.Min c.operand_size 32).toNat :
      Runtime.Bits (Std.Integer.Min c.operand_size 32)),afterFetches z k) := by
    rw [readGPR_run _ _ _ (by omega) (by omega) (d.mode.after hz k),hz.gpr k]
  let b : Branch.Before := ⟨BitVec.add ip 2#64,(afterFetches s k).oracle,[]⟩
  have stay (z : BusCpu) (hz : Prefix.Variant i s z) : {afterFetches z k with Next_IP := BitVec.add ip 2#64} = b.start z := by
    obtain ⟨_,_,_,_,rfl⟩ := hz
    rfl
  have same (z : BusCpu) (hz : Prefix.Variant i s z) :
      z.RFLAGS = s.RFLAGS ∧ z.Branch_Taken = s.Branch_Taken ∧ z.GPR = s.GPR := by
    obtain ⟨_,_,_,_,rfl⟩ := hz
    exact ⟨rfl,rfl,rfl⟩
  refine op.zeroFlag d b.endIP next ((oracleSkip b.oracle 336).take c.operand_size.toNat).2
    ("load" :: b.events) 0 s.GPR ?_
  intro z hz
  rw [form z hz]
  apply congrArg some
  obtain ⟨_,hr⟩ := Lsl.reservedZero hw hw' (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (Std.Integer.Min c.operand_size 32).toNat :
      Runtime.Bits (Std.Integer.Min c.operand_size 32)) (srcAt z hz) hn hl hidx
  unfold Instructions.LSL_GPRv_GPRz
  rw [lock]
  spec_run [Read_GPR => read z hz, Current_Mode => Selector.mode (here z hz).hw,
    Instructions.Operations.LSL => hr]
  refine congrArg (Prod.mk _) ?_
  refine (congrArg (fun t => Lar.failed (DescriptorRead.afterLinear t) c.operand_size)
    (stay z hz)).trans ?_
  obtain ⟨hf,hb,hg⟩ := same z hz
  exact Lar.failedRead b c.operand_size z s hf hz.rip hb hg

theorem Opcode.lslRegister (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (gap : WordAt s.external.ram 0x1200018 0x00cf13000000ffff) (k : Nat) (reg rm : BitVec 3)
    (form : op.RunsForm k (Instructions.LSL_GPRv_GPRz (BitVec.add ip 2#64) c reg rm)) :
    PathReplay i s := by
  have hw := op.legacy.operand
  have hw' := narrow hw
  have read (z : BusCpu) (hz : Prefix.Variant i s z) :
      (Read_GPR (gprNumber c.rex_b4 c.rex_b3 rm) (Std.Integer.Min c.operand_size 32)).run (afterFetches z k) =
        (.ok (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (Std.Integer.Min c.operand_size 32).toNat :
      Runtime.Bits (Std.Integer.Min c.operand_size 32)),afterFetches z k) := by
    rw [readGPR_run _ _ _ (by omega) (by omega) (d.mode.after hz k),hz.gpr k]
  cases lock : c.lock_prefix_present
  case true =>
    refine op.locked d k ?_
    intro z hz
    rw [form z hz]
    apply congrArg some
    unfold Instructions.LSL_GPRv_GPRz
    rw [lock]
    spec_run [Read_GPR => read z hz]
  case false =>
    rcases Lar.classify ((s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth (Std.Integer.Min c.operand_size 32).toNat :
      Runtime.Bits (Std.Integer.Min c.operand_size 32))[0 +: 16]) with
      hn | ⟨hn,hl⟩ | ⟨hn,hl,out⟩ | ⟨hn,hl,hidx|hidx|hidx|hidx|hidx|hidx|hidx⟩
    · exact lslRegNull op d gap k reg rm form lock hn
    · exact lslRegLdt op d gap k reg rm form lock hn hl
    · exact lslRegOutside op d gap k reg rm form lock hn hl out
    · exact lslRegKernelCode op d gap k reg rm form lock hn hl hidx
    · exact lslRegKernelData op d gap k reg rm form lock hn hl hidx
    · exact lslRegAbsentData op d gap k reg rm form lock hn hl hidx
    · exact lslRegUserData op d gap k reg rm form lock hn hl hidx
    · exact lslRegUserCode op d gap k reg rm form lock hn hl hidx
    · exact lslRegBusyTask op d gap k reg rm form lock hn hl hidx
    · exact lslRegReservedZero op d gap k reg rm form lock hn hl hidx

end Kernel.Proofs.Direct.UserInstr
