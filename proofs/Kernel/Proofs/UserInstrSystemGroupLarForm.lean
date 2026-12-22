import Kernel.Proofs.UserInstrSystemGroupLar
import Kernel.Proofs.UserInstrBswap
import Kernel.Proofs.UserInstrMemory

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Statement
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

namespace Lar

theorem classify (sel : Segment_Selector) :
    Is_Null_Segment_Selector sel = .ok true ∨
    (Is_Null_Segment_Selector sel = .ok false ∧ Is_Local_Segment_Selector sel = .ok true) ∨
    (Is_Null_Segment_Selector sel = .ok false ∧ Is_Local_Segment_Selector sel = .ok false ∧
      ¬ DescriptorRead.descriptorOffset sel + 8 ≤ 64) ∨
    (Is_Null_Segment_Selector sel = .ok false ∧ Is_Local_Segment_Selector sel = .ok false ∧
      (Segment_Selector.Index sel = 1 ∨ Segment_Selector.Index sel = 2 ∨
       Segment_Selector.Index sel = 3 ∨ Segment_Selector.Index sel = 4 ∨
       Segment_Selector.Index sel = 5 ∨ Segment_Selector.Index sel = 6 ∨
       Segment_Selector.Index sel = 7)) := by
  rcases Selector.null_cases sel with nul | nn
  · exact .inl nul
  rcases Selector.local_cases sel with ldt | glob
  · exact .inr (.inl ⟨nn,ldt⟩)
  by_cases within : DescriptorRead.descriptorOffset sel + 8 ≤ 64
  · refine .inr (.inr (.inr ⟨nn,glob,?_⟩))
    have pos := Selector.index_pos nn glob
    rw [Selector.offset] at within
    have cases : (Segment_Selector.Index sel).toNat = 1 ∨ (Segment_Selector.Index sel).toNat = 2 ∨
        (Segment_Selector.Index sel).toNat = 3 ∨ (Segment_Selector.Index sel).toNat = 4 ∨
        (Segment_Selector.Index sel).toNat = 5 ∨ (Segment_Selector.Index sel).toNat = 6 ∨
        (Segment_Selector.Index sel).toNat = 7 := by omega
    rcases cases with h|h|h|h|h|h|h
    · exact .inl (BitVec.eq_of_toNat_eq h)
    · exact .inr (.inl (BitVec.eq_of_toNat_eq h))
    · exact .inr (.inr (.inl (BitVec.eq_of_toNat_eq h)))
    · exact .inr (.inr (.inr (.inl (BitVec.eq_of_toNat_eq h))))
    · exact .inr (.inr (.inr (.inr (.inl (BitVec.eq_of_toNat_eq h)))))
    · exact .inr (.inr (.inr (.inr (.inr (.inl (BitVec.eq_of_toNat_eq h))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (BitVec.eq_of_toNat_eq h))))))
  · exact .inr (.inr (.inl ⟨nn,glob,within⟩))

theorem failedRead (b : Branch.Before) (w : Int) (z s : BusCpu) (hf : z.RFLAGS = s.RFLAGS)
    (hr : z.RIP = s.RIP) (hb : z.Branch_Taken = s.Branch_Taken) (hg : z.GPR = s.GPR) :
    failed (DescriptorRead.afterLinear (b.start z)) w =
      Regs.apply ⟨Runtime.setSlice s.RFLAGS 6 1 0,b.endIP,s.RIP,s.Branch_Taken,s.GPR⟩
        ((MemEffect.mk ((oracleSkip b.oracle 336).take w.toNat).2 ("load" :: b.events) []).apply z) := by
  rw [← hf,← hr,← hb,← hg]
  rfl

theorem acceptedRead (b : Branch.Before) (w : Int) (z s : BusCpu) (hf : z.RFLAGS = s.RFLAGS)
    (hr : z.RIP = s.RIP) (hb : z.Branch_Taken = s.Branch_Taken) (hg : z.GPR = s.GPR) :
    accepted (DescriptorRead.afterLinear (b.start z)) w =
      Regs.apply ⟨Runtime.setSlice s.RFLAGS 6 1 1,b.endIP,s.RIP,s.Branch_Taken,s.GPR⟩
        ((MemEffect.mk (if w = 16 then oracleSkip b.oracle 336 else ((oracleSkip b.oracle 336).take 4).2)
          ("load" :: b.events) []).apply z) := by
  rw [← hf,← hr,← hb,← hg]
  rfl

theorem acceptedWrite (b : Branch.Before) (w : Int) (z s : BusCpu) (hf : z.RFLAGS = s.RFLAGS)
    (hr : z.RIP = s.RIP) (hb : z.Branch_Taken = s.Branch_Taken) (hg : z.GPR = s.GPR)
    (r : BitVec 5) (val : BitVec w.toNat) :
    {accepted (DescriptorRead.afterLinear (b.start z)) w with
      GPR := (Vector.set (accepted (DescriptorRead.afterLinear (b.start z)) w).GPR (gprIndex r)
        (mergeGPR w.toNat val (accepted (DescriptorRead.afterLinear (b.start z)) w).GPR[gprIndex r]))} =
      Regs.apply ⟨Runtime.setSlice s.RFLAGS 6 1 1,b.endIP,s.RIP,s.Branch_Taken,
          Vector.set s.GPR (gprIndex r) (mergeGPR w.toNat val s.GPR[gprIndex r])⟩
        ((MemEffect.mk (if w = 16 then oracleSkip b.oracle 336 else ((oracleSkip b.oracle 336).take 4).2)
          ("load" :: b.events) []).apply z) := by
  rw [acceptedRead b w z s hf hr hb hg]
  rfl

end Lar

variable [inst : Bindings] {i : Fin 16} {s : BusCpu} {esc : Bool} {c : Instruction_Context}
  {ip : Addr} {x : BitVec 8} {n j : Nat} {keep : Bool}

theorem Opcode.zeroFlag (op : Opcode i s esc c ip x n j keep) (d : DecoderState inst i s)
    (a : Addr) (can : Canonical a) (o : Runtime.Oracle) (events : List String) (zf : BitVec 1)
    (regs : Runtime.Array 32 Addr)
    (run : ∀ z, Prefix.Variant i s z → (decoder esc ip c).run (afterFetches z n) =
      some (.ok (),Regs.apply ⟨Runtime.setSlice s.RFLAGS 6 1 zf,a,s.RIP,s.Branch_Taken,regs⟩
        ((MemEffect.mk o events []).apply z))) : PathReplay i s := by
  have confined : UserAccess.Confined i [] := by
    intro _ hit
    contradiction
  exact (op.memory d ⟨Runtime.setSlice s.RFLAGS 6 1 zf,a,s.RIP,s.Branch_Taken,regs⟩
    (SafeFlags.bit _ 6 zf (by decide)) _ confined (.straight rfl can) run).path

private theorem larNull (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (gap : WordAt s.external.ram 0x1200018 0x00cf13000000ffff) (k : Nat) (reg rm : BitVec 3)
    (form : op.RunsForm k (Instructions.LAR_GPRv_GPRv (BitVec.add ip 2#64) c reg rm))
    (lock : c.lock_prefix_present = false)
    (hn : Is_Null_Segment_Selector ((s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth c.operand_size.toNat : Runtime.Bits c.operand_size)[0 +: 16]) = .ok true) :
    PathReplay i s := by
  have src : Selector.Source inst i s := ⟨d.hardware,d.ldtr,gap⟩
  have hw := op.legacy.operand
  have here (z : BusCpu) (v : Prefix.Variant i s z) : Selector.Source inst i (afterFetches z k) :=
    (src.variant v).transfer rfl rfl
  have srcAt (z : BusCpu) (v : Prefix.Variant i s z) :
      Selector.Source inst i {afterFetches z k with Next_IP := BitVec.add ip 2#64} :=
    (here z v).transfer rfl rfl
  have next : Canonical (BitVec.add ip 2#64) := Canonical.next (op.low d) (k := 2) (by decide)
  have read (z : BusCpu) (v : Prefix.Variant i s z) :
      (Read_GPR (gprNumber c.rex_b4 c.rex_b3 rm) c.operand_size).run (afterFetches z k) =
        (.ok (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth c.operand_size.toNat : Runtime.Bits c.operand_size),afterFetches z k) := by
    rw [readGPR_run _ _ _ (by omega) (by omega) (d.mode.after v k),v.gpr k]
  refine op.zeroFlag d _ next (((afterFetches s k).oracle).take c.operand_size.toNat).2 [] 0 s.GPR ?_
  intro z v
  rw [form z v]
  apply congrArg some
  obtain ⟨_,hr⟩ := Lar.null (t := {afterFetches z k with Next_IP := BitVec.add ip 2#64}) hw (.inl rfl) (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth c.operand_size.toNat : Runtime.Bits c.operand_size) hn
  unfold Instructions.LAR_GPRv_GPRv
  rw [lock]
  spec_run [Read_GPR => read z v, Current_Mode => Selector.mode (here z v).hw,
    Instructions.Operations.LAR => hr]
  obtain ⟨_,_,_,_,rfl⟩ := v
  rfl

private theorem larLdt (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (gap : WordAt s.external.ram 0x1200018 0x00cf13000000ffff) (k : Nat) (reg rm : BitVec 3)
    (form : op.RunsForm k (Instructions.LAR_GPRv_GPRv (BitVec.add ip 2#64) c reg rm))
    (lock : c.lock_prefix_present = false)
    (hn : Is_Null_Segment_Selector ((s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth c.operand_size.toNat : Runtime.Bits c.operand_size)[0 +: 16]) = .ok false)
    (hl : Is_Local_Segment_Selector ((s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth c.operand_size.toNat : Runtime.Bits c.operand_size)[0 +: 16]) = .ok true) :
    PathReplay i s := by
  have src : Selector.Source inst i s := ⟨d.hardware,d.ldtr,gap⟩
  have hw := op.legacy.operand
  have here (z : BusCpu) (v : Prefix.Variant i s z) : Selector.Source inst i (afterFetches z k) :=
    (src.variant v).transfer rfl rfl
  have srcAt (z : BusCpu) (v : Prefix.Variant i s z) :
      Selector.Source inst i {afterFetches z k with Next_IP := BitVec.add ip 2#64} :=
    (here z v).transfer rfl rfl
  have next : Canonical (BitVec.add ip 2#64) := Canonical.next (op.low d) (k := 2) (by decide)
  have read (z : BusCpu) (v : Prefix.Variant i s z) :
      (Read_GPR (gprNumber c.rex_b4 c.rex_b3 rm) c.operand_size).run (afterFetches z k) =
        (.ok (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth c.operand_size.toNat : Runtime.Bits c.operand_size),afterFetches z k) := by
    rw [readGPR_run _ _ _ (by omega) (by omega) (d.mode.after v k),v.gpr k]
  refine op.zeroFlag d _ next (((afterFetches s k).oracle).take c.operand_size.toNat).2 [] 0 s.GPR ?_
  intro z v
  rw [form z v]
  apply congrArg some
  obtain ⟨_,hr⟩ := Lar.ldt hw (.inl rfl) (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth c.operand_size.toNat : Runtime.Bits c.operand_size) (srcAt z v) hn hl
  unfold Instructions.LAR_GPRv_GPRv
  rw [lock]
  spec_run [Read_GPR => read z v, Current_Mode => Selector.mode (here z v).hw,
    Instructions.Operations.LAR => hr]
  obtain ⟨_,_,_,_,rfl⟩ := v
  rfl

private theorem larOutside (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (gap : WordAt s.external.ram 0x1200018 0x00cf13000000ffff) (k : Nat) (reg rm : BitVec 3)
    (form : op.RunsForm k (Instructions.LAR_GPRv_GPRv (BitVec.add ip 2#64) c reg rm))
    (lock : c.lock_prefix_present = false)
    (hn : Is_Null_Segment_Selector ((s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth c.operand_size.toNat : Runtime.Bits c.operand_size)[0 +: 16]) = .ok false)
    (hl : Is_Local_Segment_Selector ((s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth c.operand_size.toNat : Runtime.Bits c.operand_size)[0 +: 16]) = .ok false)
    (out : ¬ DescriptorRead.descriptorOffset ((s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth c.operand_size.toNat : Runtime.Bits c.operand_size)[0 +: 16]) + 8 ≤ 64) :
    PathReplay i s := by
  have src : Selector.Source inst i s := ⟨d.hardware,d.ldtr,gap⟩
  have hw := op.legacy.operand
  have here (z : BusCpu) (v : Prefix.Variant i s z) : Selector.Source inst i (afterFetches z k) :=
    (src.variant v).transfer rfl rfl
  have srcAt (z : BusCpu) (v : Prefix.Variant i s z) :
      Selector.Source inst i {afterFetches z k with Next_IP := BitVec.add ip 2#64} :=
    (here z v).transfer rfl rfl
  have next : Canonical (BitVec.add ip 2#64) := Canonical.next (op.low d) (k := 2) (by decide)
  have read (z : BusCpu) (v : Prefix.Variant i s z) :
      (Read_GPR (gprNumber c.rex_b4 c.rex_b3 rm) c.operand_size).run (afterFetches z k) =
        (.ok (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth c.operand_size.toNat : Runtime.Bits c.operand_size),afterFetches z k) := by
    rw [readGPR_run _ _ _ (by omega) (by omega) (d.mode.after v k),v.gpr k]
  refine op.zeroFlag d _ next (((afterFetches s k).oracle).take c.operand_size.toNat).2 [] 0 s.GPR ?_
  intro z v
  rw [form z v]
  apply congrArg some
  obtain ⟨_,hr⟩ := Lar.outside hw (.inl rfl) (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth c.operand_size.toNat : Runtime.Bits c.operand_size) (srcAt z v) hn hl out
  unfold Instructions.LAR_GPRv_GPRv
  rw [lock]
  spec_run [Read_GPR => read z v, Current_Mode => Selector.mode (here z v).hw,
    Instructions.Operations.LAR => hr]
  obtain ⟨_,_,_,_,rfl⟩ := v
  rfl

private theorem lar_kernelCode (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (gap : WordAt s.external.ram 0x1200018 0x00cf13000000ffff) (k : Nat) (reg rm : BitVec 3)
    (form : op.RunsForm k (Instructions.LAR_GPRv_GPRv (BitVec.add ip 2#64) c reg rm))
    (lock : c.lock_prefix_present = false)
    (hn : Is_Null_Segment_Selector ((s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth c.operand_size.toNat : Runtime.Bits c.operand_size)[0 +: 16]) = .ok false)
    (hl : Is_Local_Segment_Selector ((s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth c.operand_size.toNat : Runtime.Bits c.operand_size)[0 +: 16]) = .ok false)
    (hidx : Segment_Selector.Index ((s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth c.operand_size.toNat : Runtime.Bits c.operand_size)[0 +: 16]) = 1) :
    PathReplay i s := by
  have src : Selector.Source inst i s := ⟨d.hardware,d.ldtr,gap⟩
  have hw := op.legacy.operand
  have here (z : BusCpu) (v : Prefix.Variant i s z) : Selector.Source inst i (afterFetches z k) :=
    (src.variant v).transfer rfl rfl
  have srcAt (z : BusCpu) (v : Prefix.Variant i s z) :
      Selector.Source inst i {afterFetches z k with Next_IP := BitVec.add ip 2#64} :=
    (here z v).transfer rfl rfl
  have next : Canonical (BitVec.add ip 2#64) := Canonical.next (op.low d) (k := 2) (by decide)
  have read (z : BusCpu) (v : Prefix.Variant i s z) :
      (Read_GPR (gprNumber c.rex_b4 c.rex_b3 rm) c.operand_size).run (afterFetches z k) =
        (.ok (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth c.operand_size.toNat : Runtime.Bits c.operand_size),afterFetches z k) := by
    rw [readGPR_run _ _ _ (by omega) (by omega) (d.mode.after v k),v.gpr k]
  let b : Branch.Before := ⟨BitVec.add ip 2#64,(afterFetches s k).oracle,[]⟩
  have stay (z : BusCpu) (v : Prefix.Variant i s z) :
      {afterFetches z k with Next_IP := BitVec.add ip 2#64} = b.start z := by
    obtain ⟨_,_,_,_,rfl⟩ := v
    rfl
  have same (z : BusCpu) (v : Prefix.Variant i s z) :
      z.RFLAGS = s.RFLAGS ∧ z.Branch_Taken = s.Branch_Taken ∧ z.GPR = s.GPR := by
    obtain ⟨_,_,_,_,rfl⟩ := v
    exact ⟨rfl,rfl,rfl⟩
  refine op.zeroFlag d b.endIP next ((oracleSkip b.oracle 336).take c.operand_size.toNat).2
    ("load" :: b.events) 0 s.GPR ?_
  intro z v
  rw [form z v]
  apply congrArg some
  obtain ⟨_,hr⟩ := Lar.kernelCode hw (.inl rfl) (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth c.operand_size.toNat : Runtime.Bits c.operand_size) (srcAt z v) hn hl hidx
  unfold Instructions.LAR_GPRv_GPRv
  rw [lock]
  spec_run [Read_GPR => read z v, Current_Mode => Selector.mode (here z v).hw,
    Instructions.Operations.LAR => hr]
  refine congrArg (Prod.mk _) ?_
  refine (congrArg (fun t => Lar.failed (DescriptorRead.afterLinear t) c.operand_size)
    (stay z v)).trans ?_
  obtain ⟨hf,hb,hg⟩ := same z v
  exact Lar.failedRead b c.operand_size z s hf v.rip hb hg

private theorem lar_kernelData (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (gap : WordAt s.external.ram 0x1200018 0x00cf13000000ffff) (k : Nat) (reg rm : BitVec 3)
    (form : op.RunsForm k (Instructions.LAR_GPRv_GPRv (BitVec.add ip 2#64) c reg rm))
    (lock : c.lock_prefix_present = false)
    (hn : Is_Null_Segment_Selector ((s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth c.operand_size.toNat : Runtime.Bits c.operand_size)[0 +: 16]) = .ok false)
    (hl : Is_Local_Segment_Selector ((s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth c.operand_size.toNat : Runtime.Bits c.operand_size)[0 +: 16]) = .ok false)
    (hidx : Segment_Selector.Index ((s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth c.operand_size.toNat : Runtime.Bits c.operand_size)[0 +: 16]) = 2) :
    PathReplay i s := by
  have src : Selector.Source inst i s := ⟨d.hardware,d.ldtr,gap⟩
  have hw := op.legacy.operand
  have here (z : BusCpu) (v : Prefix.Variant i s z) : Selector.Source inst i (afterFetches z k) :=
    (src.variant v).transfer rfl rfl
  have srcAt (z : BusCpu) (v : Prefix.Variant i s z) :
      Selector.Source inst i {afterFetches z k with Next_IP := BitVec.add ip 2#64} :=
    (here z v).transfer rfl rfl
  have next : Canonical (BitVec.add ip 2#64) := Canonical.next (op.low d) (k := 2) (by decide)
  have read (z : BusCpu) (v : Prefix.Variant i s z) :
      (Read_GPR (gprNumber c.rex_b4 c.rex_b3 rm) c.operand_size).run (afterFetches z k) =
        (.ok (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth c.operand_size.toNat : Runtime.Bits c.operand_size),afterFetches z k) := by
    rw [readGPR_run _ _ _ (by omega) (by omega) (d.mode.after v k),v.gpr k]
  let b : Branch.Before := ⟨BitVec.add ip 2#64,(afterFetches s k).oracle,[]⟩
  have stay (z : BusCpu) (v : Prefix.Variant i s z) :
      {afterFetches z k with Next_IP := BitVec.add ip 2#64} = b.start z := by
    obtain ⟨_,_,_,_,rfl⟩ := v
    rfl
  have same (z : BusCpu) (v : Prefix.Variant i s z) :
      z.RFLAGS = s.RFLAGS ∧ z.Branch_Taken = s.Branch_Taken ∧ z.GPR = s.GPR := by
    obtain ⟨_,_,_,_,rfl⟩ := v
    exact ⟨rfl,rfl,rfl⟩
  refine op.zeroFlag d b.endIP next ((oracleSkip b.oracle 336).take c.operand_size.toNat).2
    ("load" :: b.events) 0 s.GPR ?_
  intro z v
  rw [form z v]
  apply congrArg some
  obtain ⟨_,hr⟩ := Lar.kernelData hw (.inl rfl) (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth c.operand_size.toNat : Runtime.Bits c.operand_size) (srcAt z v) hn hl hidx
  unfold Instructions.LAR_GPRv_GPRv
  rw [lock]
  spec_run [Read_GPR => read z v, Current_Mode => Selector.mode (here z v).hw,
    Instructions.Operations.LAR => hr]
  refine congrArg (Prod.mk _) ?_
  refine (congrArg (fun t => Lar.failed (DescriptorRead.afterLinear t) c.operand_size)
    (stay z v)).trans ?_
  obtain ⟨hf,hb,hg⟩ := same z v
  exact Lar.failedRead b c.operand_size z s hf v.rip hb hg

private theorem lar_absentData (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (gap : WordAt s.external.ram 0x1200018 0x00cf13000000ffff) (k : Nat) (reg rm : BitVec 3)
    (form : op.RunsForm k (Instructions.LAR_GPRv_GPRv (BitVec.add ip 2#64) c reg rm))
    (lock : c.lock_prefix_present = false)
    (hn : Is_Null_Segment_Selector ((s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth c.operand_size.toNat : Runtime.Bits c.operand_size)[0 +: 16]) = .ok false)
    (hl : Is_Local_Segment_Selector ((s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth c.operand_size.toNat : Runtime.Bits c.operand_size)[0 +: 16]) = .ok false)
    (hidx : Segment_Selector.Index ((s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth c.operand_size.toNat : Runtime.Bits c.operand_size)[0 +: 16]) = 3) :
    PathReplay i s := by
  have src : Selector.Source inst i s := ⟨d.hardware,d.ldtr,gap⟩
  have hw := op.legacy.operand
  have here (z : BusCpu) (v : Prefix.Variant i s z) : Selector.Source inst i (afterFetches z k) :=
    (src.variant v).transfer rfl rfl
  have srcAt (z : BusCpu) (v : Prefix.Variant i s z) :
      Selector.Source inst i {afterFetches z k with Next_IP := BitVec.add ip 2#64} :=
    (here z v).transfer rfl rfl
  have next : Canonical (BitVec.add ip 2#64) := Canonical.next (op.low d) (k := 2) (by decide)
  have read (z : BusCpu) (v : Prefix.Variant i s z) :
      (Read_GPR (gprNumber c.rex_b4 c.rex_b3 rm) c.operand_size).run (afterFetches z k) =
        (.ok (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth c.operand_size.toNat : Runtime.Bits c.operand_size),afterFetches z k) := by
    rw [readGPR_run _ _ _ (by omega) (by omega) (d.mode.after v k),v.gpr k]
  let b : Branch.Before := ⟨BitVec.add ip 2#64,(afterFetches s k).oracle,[]⟩
  have stay (z : BusCpu) (v : Prefix.Variant i s z) :
      {afterFetches z k with Next_IP := BitVec.add ip 2#64} = b.start z := by
    obtain ⟨_,_,_,_,rfl⟩ := v
    rfl
  have same (z : BusCpu) (v : Prefix.Variant i s z) :
      z.RFLAGS = s.RFLAGS ∧ z.Branch_Taken = s.Branch_Taken ∧ z.GPR = s.GPR := by
    obtain ⟨_,_,_,_,rfl⟩ := v
    exact ⟨rfl,rfl,rfl⟩
  refine op.zeroFlag d b.endIP next ((oracleSkip b.oracle 336).take c.operand_size.toNat).2
    ("load" :: b.events) 0 s.GPR ?_
  intro z v
  rw [form z v]
  apply congrArg some
  obtain ⟨_,hr⟩ := Lar.absentData hw (.inl rfl) (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth c.operand_size.toNat : Runtime.Bits c.operand_size) (srcAt z v) hn hl hidx
  unfold Instructions.LAR_GPRv_GPRv
  rw [lock]
  spec_run [Read_GPR => read z v, Current_Mode => Selector.mode (here z v).hw,
    Instructions.Operations.LAR => hr]
  refine congrArg (Prod.mk _) ?_
  refine (congrArg (fun t => Lar.failed (DescriptorRead.afterLinear t) c.operand_size)
    (stay z v)).trans ?_
  obtain ⟨hf,hb,hg⟩ := same z v
  exact Lar.failedRead b c.operand_size z s hf v.rip hb hg

private theorem lar_busyTask (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (gap : WordAt s.external.ram 0x1200018 0x00cf13000000ffff) (k : Nat) (reg rm : BitVec 3)
    (form : op.RunsForm k (Instructions.LAR_GPRv_GPRv (BitVec.add ip 2#64) c reg rm))
    (lock : c.lock_prefix_present = false)
    (hn : Is_Null_Segment_Selector ((s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth c.operand_size.toNat : Runtime.Bits c.operand_size)[0 +: 16]) = .ok false)
    (hl : Is_Local_Segment_Selector ((s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth c.operand_size.toNat : Runtime.Bits c.operand_size)[0 +: 16]) = .ok false)
    (hidx : Segment_Selector.Index ((s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth c.operand_size.toNat : Runtime.Bits c.operand_size)[0 +: 16]) = 6) :
    PathReplay i s := by
  have src : Selector.Source inst i s := ⟨d.hardware,d.ldtr,gap⟩
  have hw := op.legacy.operand
  have here (z : BusCpu) (v : Prefix.Variant i s z) : Selector.Source inst i (afterFetches z k) :=
    (src.variant v).transfer rfl rfl
  have srcAt (z : BusCpu) (v : Prefix.Variant i s z) :
      Selector.Source inst i {afterFetches z k with Next_IP := BitVec.add ip 2#64} :=
    (here z v).transfer rfl rfl
  have next : Canonical (BitVec.add ip 2#64) := Canonical.next (op.low d) (k := 2) (by decide)
  have read (z : BusCpu) (v : Prefix.Variant i s z) :
      (Read_GPR (gprNumber c.rex_b4 c.rex_b3 rm) c.operand_size).run (afterFetches z k) =
        (.ok (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth c.operand_size.toNat : Runtime.Bits c.operand_size),afterFetches z k) := by
    rw [readGPR_run _ _ _ (by omega) (by omega) (d.mode.after v k),v.gpr k]
  let b : Branch.Before := ⟨BitVec.add ip 2#64,(afterFetches s k).oracle,[]⟩
  have stay (z : BusCpu) (v : Prefix.Variant i s z) :
      {afterFetches z k with Next_IP := BitVec.add ip 2#64} = b.start z := by
    obtain ⟨_,_,_,_,rfl⟩ := v
    rfl
  have same (z : BusCpu) (v : Prefix.Variant i s z) :
      z.RFLAGS = s.RFLAGS ∧ z.Branch_Taken = s.Branch_Taken ∧ z.GPR = s.GPR := by
    obtain ⟨_,_,_,_,rfl⟩ := v
    exact ⟨rfl,rfl,rfl⟩
  refine op.zeroFlag d b.endIP next ((oracleSkip b.oracle 336).take c.operand_size.toNat).2
    ("load" :: b.events) 0 s.GPR ?_
  intro z v
  rw [form z v]
  apply congrArg some
  obtain ⟨_,hr⟩ := Lar.busyTask hw (.inl rfl) (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth c.operand_size.toNat : Runtime.Bits c.operand_size) (srcAt z v) hn hl hidx
  unfold Instructions.LAR_GPRv_GPRv
  rw [lock]
  spec_run [Read_GPR => read z v, Current_Mode => Selector.mode (here z v).hw,
    Instructions.Operations.LAR => hr]
  refine congrArg (Prod.mk _) ?_
  refine (congrArg (fun t => Lar.failed (DescriptorRead.afterLinear t) c.operand_size)
    (stay z v)).trans ?_
  obtain ⟨hf,hb,hg⟩ := same z v
  exact Lar.failedRead b c.operand_size z s hf v.rip hb hg

private theorem lar_reservedZero (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (gap : WordAt s.external.ram 0x1200018 0x00cf13000000ffff) (k : Nat) (reg rm : BitVec 3)
    (form : op.RunsForm k (Instructions.LAR_GPRv_GPRv (BitVec.add ip 2#64) c reg rm))
    (lock : c.lock_prefix_present = false)
    (hn : Is_Null_Segment_Selector ((s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth c.operand_size.toNat : Runtime.Bits c.operand_size)[0 +: 16]) = .ok false)
    (hl : Is_Local_Segment_Selector ((s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth c.operand_size.toNat : Runtime.Bits c.operand_size)[0 +: 16]) = .ok false)
    (hidx : Segment_Selector.Index ((s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth c.operand_size.toNat : Runtime.Bits c.operand_size)[0 +: 16]) = 7) :
    PathReplay i s := by
  have src : Selector.Source inst i s := ⟨d.hardware,d.ldtr,gap⟩
  have hw := op.legacy.operand
  have here (z : BusCpu) (v : Prefix.Variant i s z) : Selector.Source inst i (afterFetches z k) :=
    (src.variant v).transfer rfl rfl
  have srcAt (z : BusCpu) (v : Prefix.Variant i s z) :
      Selector.Source inst i {afterFetches z k with Next_IP := BitVec.add ip 2#64} :=
    (here z v).transfer rfl rfl
  have next : Canonical (BitVec.add ip 2#64) := Canonical.next (op.low d) (k := 2) (by decide)
  have read (z : BusCpu) (v : Prefix.Variant i s z) :
      (Read_GPR (gprNumber c.rex_b4 c.rex_b3 rm) c.operand_size).run (afterFetches z k) =
        (.ok (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth c.operand_size.toNat : Runtime.Bits c.operand_size),afterFetches z k) := by
    rw [readGPR_run _ _ _ (by omega) (by omega) (d.mode.after v k),v.gpr k]
  let b : Branch.Before := ⟨BitVec.add ip 2#64,(afterFetches s k).oracle,[]⟩
  have stay (z : BusCpu) (v : Prefix.Variant i s z) :
      {afterFetches z k with Next_IP := BitVec.add ip 2#64} = b.start z := by
    obtain ⟨_,_,_,_,rfl⟩ := v
    rfl
  have same (z : BusCpu) (v : Prefix.Variant i s z) :
      z.RFLAGS = s.RFLAGS ∧ z.Branch_Taken = s.Branch_Taken ∧ z.GPR = s.GPR := by
    obtain ⟨_,_,_,_,rfl⟩ := v
    exact ⟨rfl,rfl,rfl⟩
  refine op.zeroFlag d b.endIP next ((oracleSkip b.oracle 336).take c.operand_size.toNat).2
    ("load" :: b.events) 0 s.GPR ?_
  intro z v
  rw [form z v]
  apply congrArg some
  obtain ⟨_,hr⟩ := Lar.reservedZero hw (.inl rfl) (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth c.operand_size.toNat : Runtime.Bits c.operand_size) (srcAt z v) hn hl hidx
  unfold Instructions.LAR_GPRv_GPRv
  rw [lock]
  spec_run [Read_GPR => read z v, Current_Mode => Selector.mode (here z v).hw,
    Instructions.Operations.LAR => hr]
  refine congrArg (Prod.mk _) ?_
  refine (congrArg (fun t => Lar.failed (DescriptorRead.afterLinear t) c.operand_size)
    (stay z v)).trans ?_
  obtain ⟨hf,hb,hg⟩ := same z v
  exact Lar.failedRead b c.operand_size z s hf v.rip hb hg

private theorem lar_userData (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (gap : WordAt s.external.ram 0x1200018 0x00cf13000000ffff) (k : Nat) (reg rm : BitVec 3)
    (form : op.RunsForm k (Instructions.LAR_GPRv_GPRv (BitVec.add ip 2#64) c reg rm))
    (lock : c.lock_prefix_present = false)
    (hn : Is_Null_Segment_Selector ((s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth c.operand_size.toNat : Runtime.Bits c.operand_size)[0 +: 16]) = .ok false)
    (hl : Is_Local_Segment_Selector ((s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth c.operand_size.toNat : Runtime.Bits c.operand_size)[0 +: 16]) = .ok false)
    (hidx : Segment_Selector.Index ((s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth c.operand_size.toNat : Runtime.Bits c.operand_size)[0 +: 16]) = 4) :
    PathReplay i s := by
  have src : Selector.Source inst i s := ⟨d.hardware,d.ldtr,gap⟩
  have hw := op.legacy.operand
  have here (z : BusCpu) (v : Prefix.Variant i s z) : Selector.Source inst i (afterFetches z k) :=
    (src.variant v).transfer rfl rfl
  have srcAt (z : BusCpu) (v : Prefix.Variant i s z) :
      Selector.Source inst i {afterFetches z k with Next_IP := BitVec.add ip 2#64} :=
    (here z v).transfer rfl rfl
  have next : Canonical (BitVec.add ip 2#64) := Canonical.next (op.low d) (k := 2) (by decide)
  have read (z : BusCpu) (v : Prefix.Variant i s z) :
      (Read_GPR (gprNumber c.rex_b4 c.rex_b3 rm) c.operand_size).run (afterFetches z k) =
        (.ok (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth c.operand_size.toNat : Runtime.Bits c.operand_size),afterFetches z k) := by
    rw [readGPR_run _ _ _ (by omega) (by omega) (d.mode.after v k),v.gpr k]
  let b : Branch.Before := ⟨BitVec.add ip 2#64,(afterFetches s k).oracle,[]⟩
  have stay (z : BusCpu) (v : Prefix.Variant i s z) :
      {afterFetches z k with Next_IP := BitVec.add ip 2#64} = b.start z := by
    obtain ⟨_,_,_,_,rfl⟩ := v
    rfl
  have same (z : BusCpu) (v : Prefix.Variant i s z) :
      z.RFLAGS = s.RFLAGS ∧ z.Branch_Taken = s.Branch_Taken ∧ z.GPR = s.GPR := by
    obtain ⟨_,_,_,_,rfl⟩ := v
    exact ⟨rfl,rfl,rfl⟩
  refine op.zeroFlag d b.endIP next
    (if c.operand_size = 16 then oracleSkip b.oracle 336 else ((oracleSkip b.oracle 336).take 4).2)
    ("load" :: b.events) 1 (Vector.set s.GPR (gprIndex (Runtime.concatBits (leftSize := 2) (rightSize := 3)
      (Runtime.concatBits (leftSize := 1) (rightSize := 1) c.rex_r4 c.rex_r3) reg)) (mergeGPR c.operand_size.toNat
      (Lar.larValue 0x00cff3000000ffff c.operand_size (oracleSkip b.oracle 336)) s.GPR[gprIndex (Runtime.concatBits (leftSize := 2) (rightSize := 3)
      (Runtime.concatBits (leftSize := 1) (rightSize := 1) c.rex_r4 c.rex_r3) reg)])) ?_
  intro z v
  rw [form z v]
  apply congrArg some
  unfold Instructions.LAR_GPRv_GPRv
  rw [lock]
  spec_run [Read_GPR => read z v, Current_Mode => Selector.mode (here z v).hw,
    Instructions.Operations.LAR => Lar.userData hw (.inl rfl) (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth c.operand_size.toNat : Runtime.Bits c.operand_size) (srcAt z v) hn hl hidx]
  refine (writeGPR_run
    (Lar.accepted (DescriptorRead.afterLinear {afterFetches z k with Next_IP := BitVec.add ip 2#64})
      c.operand_size) _ _ (.inr hw) _ ((d.mode.after v k).of_cs_lma_eq rfl rfl)).trans ?_
  refine congrArg (Prod.mk _) ?_
  refine (congrArg (fun t => {Lar.accepted (DescriptorRead.afterLinear t) c.operand_size with
      GPR := (Vector.set (Lar.accepted (DescriptorRead.afterLinear t) c.operand_size).GPR
        (gprIndex (Runtime.concatBits (leftSize := 2) (rightSize := 3)
      (Runtime.concatBits (leftSize := 1) (rightSize := 1) c.rex_r4 c.rex_r3) reg))
        (mergeGPR c.operand_size.toNat
          (Lar.larValue 0x00cff3000000ffff c.operand_size (DescriptorRead.afterLinear t).oracle)
          (Lar.accepted (DescriptorRead.afterLinear t) c.operand_size).GPR[gprIndex (Runtime.concatBits (leftSize := 2) (rightSize := 3)
      (Runtime.concatBits (leftSize := 1) (rightSize := 1) c.rex_r4 c.rex_r3) reg)]))})
    (stay z v)).trans ?_
  obtain ⟨hf,hb,hg⟩ := same z v
  exact Lar.acceptedWrite b c.operand_size z s hf v.rip hb hg (Runtime.concatBits (leftSize := 2) (rightSize := 3)
      (Runtime.concatBits (leftSize := 1) (rightSize := 1) c.rex_r4 c.rex_r3) reg)
    (Lar.larValue 0x00cff3000000ffff c.operand_size (oracleSkip b.oracle 336))

private theorem lar_userCode (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (gap : WordAt s.external.ram 0x1200018 0x00cf13000000ffff) (k : Nat) (reg rm : BitVec 3)
    (form : op.RunsForm k (Instructions.LAR_GPRv_GPRv (BitVec.add ip 2#64) c reg rm))
    (lock : c.lock_prefix_present = false)
    (hn : Is_Null_Segment_Selector ((s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth c.operand_size.toNat : Runtime.Bits c.operand_size)[0 +: 16]) = .ok false)
    (hl : Is_Local_Segment_Selector ((s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth c.operand_size.toNat : Runtime.Bits c.operand_size)[0 +: 16]) = .ok false)
    (hidx : Segment_Selector.Index ((s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth c.operand_size.toNat : Runtime.Bits c.operand_size)[0 +: 16]) = 5) :
    PathReplay i s := by
  have src : Selector.Source inst i s := ⟨d.hardware,d.ldtr,gap⟩
  have hw := op.legacy.operand
  have here (z : BusCpu) (v : Prefix.Variant i s z) : Selector.Source inst i (afterFetches z k) :=
    (src.variant v).transfer rfl rfl
  have srcAt (z : BusCpu) (v : Prefix.Variant i s z) :
      Selector.Source inst i {afterFetches z k with Next_IP := BitVec.add ip 2#64} :=
    (here z v).transfer rfl rfl
  have next : Canonical (BitVec.add ip 2#64) := Canonical.next (op.low d) (k := 2) (by decide)
  have read (z : BusCpu) (v : Prefix.Variant i s z) :
      (Read_GPR (gprNumber c.rex_b4 c.rex_b3 rm) c.operand_size).run (afterFetches z k) =
        (.ok (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth c.operand_size.toNat : Runtime.Bits c.operand_size),afterFetches z k) := by
    rw [readGPR_run _ _ _ (by omega) (by omega) (d.mode.after v k),v.gpr k]
  let b : Branch.Before := ⟨BitVec.add ip 2#64,(afterFetches s k).oracle,[]⟩
  have stay (z : BusCpu) (v : Prefix.Variant i s z) :
      {afterFetches z k with Next_IP := BitVec.add ip 2#64} = b.start z := by
    obtain ⟨_,_,_,_,rfl⟩ := v
    rfl
  have same (z : BusCpu) (v : Prefix.Variant i s z) :
      z.RFLAGS = s.RFLAGS ∧ z.Branch_Taken = s.Branch_Taken ∧ z.GPR = s.GPR := by
    obtain ⟨_,_,_,_,rfl⟩ := v
    exact ⟨rfl,rfl,rfl⟩
  refine op.zeroFlag d b.endIP next
    (if c.operand_size = 16 then oracleSkip b.oracle 336 else ((oracleSkip b.oracle 336).take 4).2)
    ("load" :: b.events) 1 (Vector.set s.GPR (gprIndex (Runtime.concatBits (leftSize := 2) (rightSize := 3)
      (Runtime.concatBits (leftSize := 1) (rightSize := 1) c.rex_r4 c.rex_r3) reg)) (mergeGPR c.operand_size.toNat
      (Lar.larValue 0x00affb000000ffff c.operand_size (oracleSkip b.oracle 336)) s.GPR[gprIndex (Runtime.concatBits (leftSize := 2) (rightSize := 3)
      (Runtime.concatBits (leftSize := 1) (rightSize := 1) c.rex_r4 c.rex_r3) reg)])) ?_
  intro z v
  rw [form z v]
  apply congrArg some
  unfold Instructions.LAR_GPRv_GPRv
  rw [lock]
  spec_run [Read_GPR => read z v, Current_Mode => Selector.mode (here z v).hw,
    Instructions.Operations.LAR => Lar.userCode hw (.inl rfl) (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth c.operand_size.toNat : Runtime.Bits c.operand_size) (srcAt z v) hn hl hidx]
  refine (writeGPR_run
    (Lar.accepted (DescriptorRead.afterLinear {afterFetches z k with Next_IP := BitVec.add ip 2#64})
      c.operand_size) _ _ (.inr hw) _ ((d.mode.after v k).of_cs_lma_eq rfl rfl)).trans ?_
  refine congrArg (Prod.mk _) ?_
  refine (congrArg (fun t => {Lar.accepted (DescriptorRead.afterLinear t) c.operand_size with
      GPR := (Vector.set (Lar.accepted (DescriptorRead.afterLinear t) c.operand_size).GPR
        (gprIndex (Runtime.concatBits (leftSize := 2) (rightSize := 3)
      (Runtime.concatBits (leftSize := 1) (rightSize := 1) c.rex_r4 c.rex_r3) reg))
        (mergeGPR c.operand_size.toNat
          (Lar.larValue 0x00affb000000ffff c.operand_size (DescriptorRead.afterLinear t).oracle)
          (Lar.accepted (DescriptorRead.afterLinear t) c.operand_size).GPR[gprIndex (Runtime.concatBits (leftSize := 2) (rightSize := 3)
      (Runtime.concatBits (leftSize := 1) (rightSize := 1) c.rex_r4 c.rex_r3) reg)]))})
    (stay z v)).trans ?_
  obtain ⟨hf,hb,hg⟩ := same z v
  exact Lar.acceptedWrite b c.operand_size z s hf v.rip hb hg (Runtime.concatBits (leftSize := 2) (rightSize := 3)
      (Runtime.concatBits (leftSize := 1) (rightSize := 1) c.rex_r4 c.rex_r3) reg)
    (Lar.larValue 0x00affb000000ffff c.operand_size (oracleSkip b.oracle 336))

theorem Opcode.larRegister (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (gap : WordAt s.external.ram 0x1200018 0x00cf13000000ffff) (k : Nat) (reg rm : BitVec 3)
    (form : op.RunsForm k (Instructions.LAR_GPRv_GPRv (BitVec.add ip 2#64) c reg rm)) :
    PathReplay i s := by
  have hw := op.legacy.operand
  have read (z : BusCpu) (v : Prefix.Variant i s z) :
      (Read_GPR (gprNumber c.rex_b4 c.rex_b3 rm) c.operand_size).run (afterFetches z k) =
        (.ok (s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth c.operand_size.toNat : Runtime.Bits c.operand_size),afterFetches z k) := by
    rw [readGPR_run _ _ _ (by omega) (by omega) (d.mode.after v k),v.gpr k]
  cases lock : c.lock_prefix_present
  case true =>
    refine op.locked d k ?_
    intro z v
    rw [form z v]
    apply congrArg some
    unfold Instructions.LAR_GPRv_GPRv
    rw [lock]
    spec_run [Read_GPR => read z v]
  case false =>
    rcases Lar.classify ((s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 rm)].setWidth c.operand_size.toNat : Runtime.Bits c.operand_size)[0 +: 16]) with
      hn | ⟨hn,hl⟩ | ⟨hn,hl,out⟩ | ⟨hn,hl,hidx|hidx|hidx|hidx|hidx|hidx|hidx⟩
    · exact larNull op d gap k reg rm form lock hn
    · exact larLdt op d gap k reg rm form lock hn hl
    · exact larOutside op d gap k reg rm form lock hn hl out
    · exact lar_kernelCode op d gap k reg rm form lock hn hl hidx
    · exact lar_kernelData op d gap k reg rm form lock hn hl hidx
    · exact lar_absentData op d gap k reg rm form lock hn hl hidx
    · exact lar_userData op d gap k reg rm form lock hn hl hidx
    · exact lar_userCode op d gap k reg rm form lock hn hl hidx
    · exact lar_busyTask op d gap k reg rm form lock hn hl hidx
    · exact lar_reservedZero op d gap k reg rm form lock hn hl hidx

end Kernel.Proofs.Direct.UserInstr
