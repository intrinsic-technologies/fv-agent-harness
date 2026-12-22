import Kernel.Proofs.UserInstrOperands

namespace Kernel.Proofs.Direct.UserInstr.Prefix
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {i : Fin 16} {s : BusCpu} {n : Nat} {c : Instruction_Context} {ip : Addr}

abbrev Sib := Segment × Addr × Addr × Int × Addr × Bool

def SibOK (s : BusCpu) (c : Instruction_Context) (ip : Addr) (value : Sib) : Prop :=
  Resolved s c value.1 ∧ Advanced ip value.2.2.2.2.1

private theorem collect (m : Mode s) (r : BitVec 5) (k : Addr → SM Sib)
    (rest : ∀ ix j, OperandRead i s j (k ix) (SibOK s c ip)) :
    OperandRead i s n (if r == 4 then Std.Bits.Zero 64 >>= k else Read_GPR r 64 >>= k)
      (SibOK s c ip) := by
  split
  · exact .step _ _ 0 (fun _ => rfl) (rest _ n)
  · exact .read _ _ (.reg m _ _ (by decide) (by decide)) rest

private theorem selectSeg (p : Prop) [Decidable p] (c : Instruction_Context) (k : Segment → SM Sib) :
    (if p then do
      let t ← get
      let seg ← Get_Effective_Segment c t.SS
      k seg
    else do
      let t ← get
      let seg ← Get_Effective_Segment c t.DS
      k seg) =
      ((if p then (do Get_Effective_Segment c (← get).SS)
        else (do Get_Effective_Segment c (← get).DS) : SM Segment) >>= k) := by
  split <;> rw [bind_assoc]

private theorem selected (mode : c.is_mode64 = true) (p : Prop) [Decidable p]
    (k : Segment → SM Sib)
    (rest : ∀ seg j, Resolved s c seg → OperandRead i s j (k seg) (SibOK s c ip)) :
    OperandRead i s n (if p then do
      let t ← get
      let seg ← Get_Effective_Segment c t.SS
      k seg
    else do
      let t ← get
      let seg ← Get_Effective_Segment c t.DS
      k seg) (SibOK s c ip) := by
  rw [selectSeg p c k]
  exact .bind _ _ (resolved mode p) rest

private theorem segmentDS (k : BusCpu → SM Sib)
    (base ix : Addr) (scale : Int) (next : Addr) (ok : Advanced ip next)
    (run : ∀ z, Variant i s z → (k (afterFetches z n)).run (afterFetches z n) =
      (.ok (effSegment c s.DS,base,ix,scale,next,false),afterFetches z n)) :
    OperandRead i s n (get >>= k) (SibOK s c ip) := by
  refine .done _ (effSegment c s.DS,base,ix,scale,next,false) ⟨.inl rfl,ok⟩ ?_
  intro z v
  exact (specM_bind_run _ _ (get_run _)).trans (run z v)

private theorem mod_cases (m : BitVec 2) (h : m ≠ 3) : m = 0 ∨ m = 1 ∨ m = 2 := by
  revert m
  decide

theorem sib [inst : Bindings] (d : DecoderState inst i s) (legacy : Legacy s c)
    (n : Nat) (ip : Addr) (mod : BitVec 2) (scale : Int) (hm : mod ≠ 3) :
    OperandRead i s n (Read_SIB c mod scale ip) (SibOK s c ip) := by
  have mode := legacy.1.1.1
  unfold Read_SIB
  refine OperandRead.read _ _ (d.bytes.fetch ip) ?_
  intro byte j
  simp only [sliceInclusive_eq, bitSlice_get_bitVec, Int.reduceToNat, Int.reduceSub,
    Int.reduceAdd, exp2_scale]
  let sc : Int := ((2 ^ (byte.extractLsb' 6 2).toNat : Nat) : Int)
  refine OperandRead.step _ _ sc (fun _ => rfl) ?_
  refine OperandRead.read _ _ (.reg d.mode _ _ (by decide) (by decide)) ?_
  intro base j
  refine collect d.mode _ _ ?_
  intro ix j
  refine selected mode _ _ ?_
  intro seg j good
  rcases mod_cases mod hm with rfl | rfl | rfl
  · refine OperandRead.step _ _ () (fun _ => rfl) ?_
    simp only [show Runtime.Unsigned (0 : BitVec 2) = 0 from rfl]
    refine OperandRead.branch _ _ _ ?_ ?_
    · refine OperandRead.add ip 1 _ ?_
      refine OperandRead.read _ _ (d.fetch _ 32 (by decide)) ?_
      intro disp k
      refine OperandRead.extend _ _ _ (by decide) ?_
      intro off
      refine OperandRead.add ip 5 _ ?_
      refine segmentDS _ off ix sc (ip + 5) ⟨5,by decide,rfl⟩ ?_
      intro z v
      rw [getEffectiveSegment_run_eff _ _ mode]
      obtain ⟨_,_,_,_,rfl⟩ := v
      rfl
    · refine OperandRead.add ip 1 _ ?_
      exact .ret _ ⟨good,1,by decide,rfl⟩
  · refine OperandRead.step _ _ () (fun _ => rfl) ?_
    simp only [show Runtime.Unsigned (1 : BitVec 2) = 1 from rfl]
    refine OperandRead.add ip 1 _ ?_
    refine OperandRead.read _ _ (d.bytes.fetch _) ?_
    intro disp k
    refine OperandRead.extend _ _ _ (by decide) ?_
    intro off
    refine OperandRead.multiply _ _ _ ?_
    refine OperandRead.add ip 2 _ ?_
    exact .ret _ ⟨good,2,by decide,rfl⟩
  · refine OperandRead.step _ _ () (fun _ => rfl) ?_
    simp only [show Runtime.Unsigned (2 : BitVec 2) = 2 from rfl]
    refine OperandRead.add ip 1 _ ?_
    refine OperandRead.read _ _ (d.fetch _ 32 (by decide)) ?_
    intro disp k
    refine OperandRead.extend _ _ _ (by decide) ?_
    intro off
    refine OperandRead.add ip 1 _ ?_
    refine OperandRead.add _ 4 _ ?_
    refine .ret _ ⟨good,5,by decide,?_⟩
    change ip + 1 + 4 = ip + (5 : Addr)
    rw [BitVec.add_assoc]
    rfl

end Kernel.Proofs.Direct.UserInstr.Prefix
