import Kernel.Proofs.UserInstrSegmentFormsBase
import Kernel.Proofs.UserInstrGroupFiveFar

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.PageTable UserAccess
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option backward.isDefEq.lazyWhnfCore false
set_option pp.structureInstances false

namespace SegmentForms

variable [inst : Bindings] {i : Fin 16} {s z : BusCpu} {c : Instruction_Context}
  {ip : Addr} {x : BitVec 8} {n j k w : Nat} {keep : Bool} {mr : BitVec 8}

def farReg (c : Instruction_Context) (b : BitVec 8) : BitVec 5 :=
  Runtime.concatBits (leftSize := 2) (rightSize := 3)
    (Runtime.concatBits (leftSize := 1) (rightSize := 1) c.rex_r4 c.rex_r3) (b.extractLsb' 3 3)

abbrev FarTail := (w : Int) → BitVec w.toNat → Segment_Selector → Prefix.SM Unit

def farSel (tail : FarTail) (w : Int) (offset : BitVec w.toNat) : Branch.MemBody :=
    fun seg ea endIP => do
  let sel ← Logical_Mem_Read seg
    (← Std.Bits.Add_int (n := 64) ea (← Std.Integer.Positive_Divide w 8))
    16 .Memory_Read .Normal_Alignment false
  modify ({ · with Next_IP := endIP })
  tail w offset sel

def farOperand (tail : FarTail) (w : Int) : Branch.MemBody := fun seg ea endIP => do
  let offset ← Logical_Mem_Read seg ea w .Memory_Read .Normal_Alignment false
  farSel tail w offset seg ea endIP

theorem farSel_run (tail : FarTail) (offset : BitVec w) (seg : Segment) (ea endIP : Addr)
    {r : Result (BitVec 16)} {t : BusCpu}
    (read : (Logical_Mem_Read seg (ea + BitVec.ofNat 64 (w/8))
      16 .Memory_Read .Normal_Alignment false).run z = (r,t)) :
    (farSel tail w offset seg ea endIP).run z =
      match r with
      | .error e => (.error e,t)
      | .ok sel => (tail w offset sel).run (withNextIP t endIP) := by
  have add : Std.Bits.Add_int (n := 64) ea (↑(w/8 : Nat)) =
      .ok (ea + BitVec.ofNat 64 (w/8)) := by
    rw [stdAddInt_eq_ok _ _ (by decide),BitVec.ofInt_natCast]
    rfl
  unfold farSel
  spec_bind_with (divide w z)
  spec_bind_with (liftM_run_of_ok add z)
  cases r with
  | error e => exact specM_bind_run_error _ _ read
  | ok sel =>
    refine (specM_bind_run _ _ read).trans ?_
    exact Branch.nextStep t endIP (tail w offset sel)

theorem addressReplay (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (modNe : mr.extractLsb' 6 2 ≠ 3) (body : Branch.MemBody)
    (run : ∀ z, Prefix.Variant i s z → (decoder true ip c).run (afterFetches z n) =
      some ((Branch.addressed c (BitVec.add ip 2#64) mr body).run (afterFetches z k)))
    (cont : ∀ (l : Nat) (seg : Segment) (ea endIP : Addr),
      (seg = effSegment c s.DS ∨ seg = effSegment c s.SS) → Canonical endIP →
      (∀ z, Prefix.Variant i s z → (decoder true ip c).run (afterFetches z n) =
        some ((body seg ea endIP).run (afterFetches z l))) → PathReplay i s) :
    PathReplay i s := by
  obtain ⟨r,l,fault,ok,addressRun⟩ := d.address op.legacy k (BitVec.add ip 2#64) _
    (mr.extractLsb' 0 3) 1 modNe
  cases r with
  | error e =>
    refine op.fetchError d l (fault e rfl) ?_
    intro z v
    refine (run z v).trans (congrArg some ?_)
    unfold Branch.addressed
    exact specM_bind_run_error _ _ (addressRun z v)
  | ok addr =>
    obtain ⟨off,seg,endIP,rip,rsp⟩ := addr
    obtain ⟨which,adv⟩ := ok _ _ _ _ _ rfl
    obtain ⟨ea,add⟩ := Branch.effective op.legacy rip off endIP
    cases lock : c.lock_prefix_present
    case true =>
      refine op.locked d l ?_
      intro z v
      refine (run z v).trans (congrArg some ?_)
      unfold Branch.addressed
      refine (specM_bind_run _ _ (addressRun z v)).trans ?_
      spec_bind_with (liftM_run_of_ok add (afterFetches z l))
      rw [lock]
      rfl
    refine cont l seg ea endIP which (Branch.following (op.low d) adv) ?_
    intro z v
    refine (run z v).trans (congrArg some ?_)
    unfold Branch.addressed
    refine (specM_bind_run _ _ (addressRun z v)).trans ?_
    spec_bind_with (liftM_run_of_ok add (afterFetches z l))
    rw [lock]
    rfl

theorem readReplay (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (modNe : mr.extractLsb' 6 2 ≠ 3)
    {size : Nat} (width : Width size) (body : BitVec size → Branch.MemBody)
    (run : ∀ z, Prefix.Variant i s z → (decoder true ip c).run (afterFetches z n) =
      some ((Branch.addressed c (BitVec.add ip 2#64) mr (Branch.readAt size body)).run
        (afterFetches z k)))
    (cont : ∀ (l : Nat) (x : BitVec size) (seg : Segment) (ea endIP : Addr),
      (seg = effSegment c s.DS ∨ seg = effSegment c s.SS) → Canonical endIP →
      (∀ z, Prefix.Variant i s z → (decoder true ip c).run (afterFetches z n) =
        some ((body x seg ea endIP).run (dataAccess (afterFetches z l) "load"))) →
      PathReplay i s) : PathReplay i s := by
  refine addressReplay op d modNe (Branch.readAt size body) run ?_
  intro l seg ea endIP which canon got
  obtain ⟨a,hs⟩ := extra.segment d op.legacy which ea
  have acc := (show AccessState inst i s from
    ⟨d.hardware,d.memory.holes,d.memory.slots i⟩).after l
  rcases UserAccess.read acc.hardware acc.holes acc.backed hs width .Normal_Alignment
      .Memory_Read (.inl rfl) false (by simp) (by simp) with
    ⟨e,err,fail⟩ | ⟨x,load⟩
  · apply FullReplay.path
    refine op.memoryFault d (Regs.linear s s.Next_IP s.RFLAGS) (.refl _)
      ((Branch.Before.fetched s l s.Next_IP).fault 464) (fun _ h => by cases h) err ?_
    intro z v
    refine (got z v).trans (congrArg some ?_)
    unfold Branch.readAt
    exact (specM_bind_run_error _ _ (fail _ (variantAfter v l))).trans
      (congrArg (Prod.mk _) (Branch.loadFailure v l))
  · refine cont l x seg ea endIP which canon ?_
    intro z v
    refine (got z v).trans (congrArg some ?_)
    unfold Branch.readAt
    exact specM_bind_run _ _ (load _ (variantAfter v l))

theorem farPointer (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (md : mr.extractLsb' 6 2 ≠ 3) (tail : FarTail)
    (run : ∀ z, Prefix.Variant i s z → (decoder true ip c).run (afterFetches z n) =
      some ((Branch.addressed c (BitVec.add ip 2#64) mr (farOperand tail c.operand_size)).run
        (afterFetches z k)))
    (cont : ∀ (b : Branch.Before) (w : Nat) (off : BitVec w) (cs : Segment_Selector),
      StackSize w → Canonical b.endIP →
      (∀ z, Prefix.Variant i s z → (decoder true ip c).run (afterFetches z n) =
        some ((tail w off cs).run (b.start z))) → PathReplay i s) : PathReplay i s := by
  obtain ⟨size,width,eq⟩ := Branch.generalWidth op.legacy
  have valid : Width size := by unfold Width; omega
  refine readReplay (k := k) op d extra md valid (farSel tail size) ?_ ?_
  · intro z v
    have h := run z v
    rw [eq] at h
    exact h
  intro l off seg ea endIP which canon got
  obtain ⟨_,hs⟩ := extra.segment d op.legacy which (ea + BitVec.ofNat 64 (size/8))
  have acc := ((show AccessState inst i s from
    ⟨d.hardware,d.memory.holes,d.memory.slots i⟩).after l).load
  rcases UserAccess.read acc.hardware acc.holes acc.backed hs (n := 16)
      (by unfold Width; decide) .Normal_Alignment .Memory_Read (.inl rfl)
      false (by simp) (by simp) with ⟨e,err,fail⟩ | ⟨cs,ok⟩
  · apply FullReplay.path
    refine op.memoryFault d (Regs.linear s s.Next_IP s.RFLAGS) (.refl _)
      ((Branch.Before.loaded s l s.Next_IP).fault 464) (fun _ h => by cases h) err ?_
    intro z v
    have step := farSel_run tail off seg ea endIP (fail _ (variantLoad (variantAfter v l)))
    refine (got z v).trans (congrArg some (step.trans ?_))
    exact congrArg (Prod.mk _) (Branch.selectorFault v l)
  · refine cont (Branch.Before.pair s l endIP) size off cs width canon ?_
    intro z v
    refine (got z v).trans (congrArg some ?_)
    rw [← Branch.Before.pair_start v]
    exact farSel_run tail off seg ea endIP (ok _ (variantLoad (variantAfter v l)))

theorem selectorReplay (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (b : Branch.Before) (read : Bool) (code : BitVec 32) {act : Prefix.SM Unit}
    (run : ∀ z, Prefix.Variant i s z → (decoder true ip c).run (afterFetches z n) =
      some (act.run (b.start z)))
    (fail : ∀ z, Prefix.Variant i s z →
      act.run (b.start z) = (.error (Selector.fault code),Selector.shift read (b.start z))) :
    PathReplay i s := by
  let t := GroupFive.descBefore b read
  apply FullReplay.path
  refine op.memoryFault d (t.stay s) (.refl _) (GroupFive.untouchedOf t) (fun _ h => by cases h)
    (⟨⟨GP_Exception,0,code⟩,rfl,.inl rfl⟩ : DataFault (Selector.fault code)) ?_
  intro z v
  refine (run z v).trans (congrArg some ((fail z v).trans ?_))
  rw [GroupFive.descStart,GroupFive.stillOf t v]

theorem farSuccess (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (b : Branch.Before) (read : Bool) (canon : Canonical b.endIP) (change : Selector.Change)
    (shadow : Bool) (regs : Runtime.Array 32 Addr) {act : Prefix.SM Unit}
    (run : ∀ z, Prefix.Variant i s z → (decoder true ip c).run (afterFetches z n) =
      some (act.run (b.start z)))
    (ok : ∀ z, Prefix.Variant i s z → act.run (b.start z) =
      (.ok (),change.update shadow {Selector.shift read (b.start z) with GPR := regs})) :
    PathReplay i s := by
  let t := GroupFive.descBefore b read
  have same : t.endIP = b.endIP := by cases read <;> rfl
  let u : Regs := {t.stay s with regs := regs}
  apply FullReplay.path
  refine op.segment d u (.refl _) (GroupFive.untouchedOf t) (fun _ h => by cases h)
    (.straight rfl (show Canonical t.endIP from same ▸ canon)) change shadow ?_
  intro z v
  refine (run z v).trans (congrArg some ((ok z v).trans ?_))
  rw [GroupFive.descStart,GroupFive.stillOf t v]
  rfl

end SegmentForms

end Kernel.Proofs.Direct.UserInstr
