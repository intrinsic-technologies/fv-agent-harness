import Kernel.Proofs.UserAccessMoves
import Kernel.Proofs.UserInstrOperandState
import Kernel.Proofs.UserInstrCompareExchangeCore
import X86Proofs.Instructions.Add.Operation
import X86Proofs.Instructions.Or.Operation
import X86Proofs.Instructions.Adc.Operation
import X86Proofs.Instructions.Sbb.Operation
import X86Proofs.Instructions.And.Operation
import X86Proofs.Instructions.Sub.Operation
import X86Proofs.Instructions.Xor.Operation

namespace Kernel.Proofs.Direct.UserInstr.AluDest
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec UserAccess BitForm
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option backward.isDefEq.lazyWhnfCore false
set_option pp.structureInstances false

variable {w : Int} {α : Type}

theorem computesAdd (width : MoveWidth w) (x y : Runtime.Bits w) :
    Computes (Instructions.Operations.ADD w x y) := by
  intro i t
  refine ⟨(addSpec x y).1,t.oracle,(addSpec x y).2,?_⟩
  intro z v
  obtain ⟨_,_,_,_,rfl⟩ := v
  rcases width with rfl|rfl|rfl|rfl
  all_goals exact add_operation _ _ (by decide) x y

theorem computesSub (width : MoveWidth w) (x y : Runtime.Bits w) :
    Computes (Instructions.Operations.SUB w x y) := by
  intro i t
  refine ⟨(subSpec x y).1,t.oracle,(subSpec x y).2,?_⟩
  intro z v
  obtain ⟨_,_,_,_,rfl⟩ := v
  rcases width with rfl|rfl|rfl|rfl
  all_goals exact sub_operation _ _ (by decide) x y

theorem computesAdc (width : MoveWidth w) (x y : Runtime.Bits w) :
    Computes (Instructions.Operations.ADC w x y) := by
  intro i t
  refine ⟨(adcSpec (StatusFlags.ofRFLAGS t.RFLAGS).CF x y).1,t.oracle,
    (adcSpec (StatusFlags.ofRFLAGS t.RFLAGS).CF x y).2,?_⟩
  intro z v
  obtain ⟨_,_,_,_,rfl⟩ := v
  rcases width with rfl|rfl|rfl|rfl
  all_goals exact adc_operation _ _ (by decide) x y

theorem computesSbb (width : MoveWidth w) (x y : Runtime.Bits w) :
    Computes (Instructions.Operations.SBB w x y) := by
  intro i t
  refine ⟨(sbbSpec (StatusFlags.ofRFLAGS t.RFLAGS).CF x y).1,t.oracle,
    (sbbSpec (StatusFlags.ofRFLAGS t.RFLAGS).CF x y).2,?_⟩
  intro z v
  obtain ⟨_,_,_,_,rfl⟩ := v
  rcases width with rfl|rfl|rfl|rfl
  all_goals exact sbb_operation _ _ (by decide) x y

theorem computesOr (width : MoveWidth w) (x y : Runtime.Bits w) :
    Computes (Instructions.Operations.OR w x y) := by
  intro i t
  refine ⟨(orSpec (oracleBit t.oracle) x y).1,oracleSkip t.oracle 1,
    (orSpec (oracleBit t.oracle) x y).2,?_⟩
  intro z v
  obtain ⟨_,_,_,_,rfl⟩ := v
  rcases width with rfl|rfl|rfl|rfl
  all_goals exact or_operation _ _ (by decide) x y

theorem computesAnd (width : MoveWidth w) (x y : Runtime.Bits w) :
    Computes (Instructions.Operations.AND w x y) := by
  intro i t
  refine ⟨(andSpec (oracleBit t.oracle) x y).1,oracleSkip t.oracle 1,
    (andSpec (oracleBit t.oracle) x y).2,?_⟩
  intro z v
  obtain ⟨_,_,_,_,rfl⟩ := v
  rcases width with rfl|rfl|rfl|rfl
  all_goals exact and_operation _ _ (by decide) x y

theorem computesXor (width : MoveWidth w) (x y : Runtime.Bits w) :
    Computes (Instructions.Operations.XOR w x y) := by
  intro i t
  refine ⟨(xorSpec (oracleBit t.oracle) x y).1,oracleSkip t.oracle 1,
    (xorSpec (oracleBit t.oracle) x y).2,?_⟩
  intro z v
  obtain ⟨_,_,_,_,rfl⟩ := v
  rcases width with rfl|rfl|rfl|rfl
  all_goals exact xor_operation _ _ (by decide) x y

variable [inst : Bindings] {i : Fin 16} {s : BusCpu} {esc keep : Bool} {c : Instruction_Context}
  {ip : Addr} {opc : BitVec 8} {n j k : Nat} {op : Opcode i s esc c ip opc n j keep}
  {seg : Segment} {off addr : Addr}

def Acc (_op : Opcode i s esc c ip opc n j keep) (k : Nat) (body : Prefix.SM Unit) : Prop :=
  _op.RunsForm k body → PathReplay i s

theorem Acc.read (d : DecoderState inst i s) (act : Prefix.SM α) (cont : α → Prefix.SM Unit)
    (h : Prefix.Reads i s k act) (rest : ∀ x l, Acc op l (cont x)) :
    Acc op k (act >>= cont) := by
  intro form
  obtain ⟨r,l,f,run⟩ := h
  cases r with
  | error e =>
    refine op.fetchError d l (f e rfl) ?_
    intro z v
    rw [form z v,specM_bind_run_error _ _ (run z v)]
  | ok x =>
    refine rest x l ?_
    intro z v
    rw [form z v,specM_bind_run _ _ (run z v)]

theorem Acc.step (act : Prefix.SM α) (cont : α → Prefix.SM Unit) (x : α)
    (run : ∀ z : BusCpu, act.run z = (.ok x,z)) (rest : Acc op k (cont x)) :
    Acc op k (act >>= cont) := by
  intro form
  refine rest ?_
  intro z v
  rw [form z v,specM_bind_run _ _ (run _)]

theorem Acc.afterRead (act : Prefix.SM α) (cont : α → Prefix.SM Unit)
    {x : α} {l : Nat} (run : ∀ z, Prefix.Variant i s z →
      act.run (afterFetches z k) = (.ok x,afterFetches z l))
    (rest : Acc op l (cont x)) : Acc op k (act >>= cont) := by
  intro form
  refine rest ?_
  intro z v
  rw [form z v,specM_bind_run _ _ (run z v)]

theorem Acc.guard (d : DecoderState inst i s) (lock : Bool) (act : Prefix.SM Unit)
    (rest : Acc op k act) :
    Acc op k (do
      if lock then
        liftM Report_Invalid_Opcode
      act) := by
  intro form
  cases lock
  · exact rest form
  · refine op.locked d k ?_
    intro z v
    exact form z v

theorem Acc.gpr (d : DecoderState inst i s) (r : BitVec 5)
    (cont : Runtime.Bits c.operand_size → Prefix.SM Unit)
    (rest : ∀ x l, Acc op l (cont x)) :
    Acc op k (Read_GPR r c.operand_size >>= cont) := by
  have h := op.legacy.operand
  exact Acc.read d _ _ (.reg d.mode _ _ (by omega) (by omega)) rest

theorem Acc.reg8 (d : DecoderState inst i s) (r : BitVec 5) (rex : Bool)
    (cont : BitVec 8 → Prefix.SM Unit) (rest : ∀ x l, Acc op l (cont x)) :
    Acc op k (Read_GPR8 r rex >>= cont) :=
  Acc.read d _ _ (Exchange.readsByte d.mode r rex) rest

theorem Acc.address (d : DecoderState inst i s) (mod : BitVec 2) (rm : BitVec 3) (hm : mod ≠ 3)
    (cont : Prefix.AddressResult → Prefix.SM Unit)
    (rest : ∀ off seg next rip rsp l,
      (seg = effSegment c s.DS ∨ seg = effSegment c s.SS) →
      Prefix.Advanced (BitVec.add ip 2#64) next →
      Acc op l (cont (off,seg,next,rip,rsp))) :
    Acc op k (Effective_Address c.address_size c mod rm 1 (BitVec.add ip 2#64) >>= cont) := by
  obtain ⟨r,l,f,ok,run⟩ := d.address op.legacy k (BitVec.add ip 2#64) mod rm 1 hm
  cases r with
  | error e =>
    intro form
    refine op.fetchError d l (f e rfl) ?_
    intro z v
    rw [form z v,specM_bind_run_error _ _ (run z v)]
  | ok p =>
    obtain ⟨off,seg,next,rip,rsp⟩ := p
    obtain ⟨which,adv⟩ := ok off seg next rip rsp rfl
    exact Acc.afterRead _ _ run (rest off seg next rip rsp l which adv)

theorem regFinish (d : DecoderState inst i s) (k : Nat) (a : Addr) (can : Canonical a)
    {b : Prefix.SM α} {cont : α → Prefix.SM Unit} (comp : Computes b)
    (rest : ∀ x, GprOnly (cont x)) :
    Acc op k (modify ({ · with Next_IP := a }) >>= fun _ => b >>= cont) := by
  intro form
  obtain ⟨x,o,f,out⟩ := comp i {afterFetches s k with Next_IP := a}
  obtain ⟨regs,run⟩ := rest x (updated {afterFetches s k with Next_IP := a} o f)
  refine (op.memory d {Regs.linear s a (f.store s.RFLAGS) with regs := regs} (.status _ _)
    ⟨o,[],[]⟩ (by intro p hp; cases hp) (.straight rfl can) ?_).path
  intro z v
  have mode : In64BitMode (updated {afterFetches z k with Next_IP := a} o f) :=
    (d.mode.after v k).of_cs_lma_eq rfl rfl
  have gpr : (updated {afterFetches z k with Next_IP := a} o f).GPR =
      (updated {afterFetches s k with Next_IP := a} o f).GPR := by
    obtain ⟨_,_,_,_,rfl⟩ := v
    rfl
  rw [form z v,finishNext,specM_bind_run _ _ (out _ (variantNext (variantAfter v k) a)),
    run _ mode gpr]
  obtain ⟨_,_,_,_,rfl⟩ := v
  rfl

def Loaded (_op : Opcode i s esc c ip opc n j keep) (k : Nat) (a : Addr)
    (tail : Prefix.SM Unit) : Prop :=
  (∀ z, Prefix.Variant i s z → (decoder esc ip c).run (afterFetches z n) =
    some (tail.run {dataAccess (afterFetches z k) "load" with Next_IP := a})) → PathReplay i s

theorem Acc.rmw (d : DecoderState inst i s) (extra : OperandState s) (a : Addr)
    (hs : SegmentOK seg off addr) (width : MoveWidth w) (lock : Bool)
    (tail : Runtime.Bits w → Prefix.SM Unit) (rest : ∀ x, Loaded op k a (tail x)) :
    Acc op k (Logical_Mem_Read seg off w .Memory_Read_Modify_Write .Normal_Alignment lock >>=
      fun x => modify ({ · with Next_IP := a }) >>= fun _ => tail x) := by
  intro form
  have h : AccessState inst i (afterFetches s k) := (moveAccess d).after k
  obtain ⟨m,wm,rfl⟩ := width.nat
  rcases UserAccess.read h.hardware h.holes h.backed hs wm .Normal_Alignment
      .Memory_Read_Modify_Write (.inr rfl) lock (fun _ => rfl) (fun _ => extra.off) with
    ⟨e,err,bad⟩ | ⟨x,rd⟩
  · let eff : MemEffect := ⟨(afterFetches (afterFetches s k) 1).oracle,[],[]⟩
    refine (op.memoryFault d (Regs.linear s s.Next_IP s.RFLAGS) (.refl _) eff
      (by intro p hp; cases hp) err ?_).path
    intro z v
    rw [form z v,specM_bind_run_error _ _ (bad _ (variantAfter v k))]
    obtain ⟨_,_,_,_,rfl⟩ := v
    rfl
  · refine rest x ?_
    intro z v
    rw [form z v,specM_bind_run _ _ (rd _ (variantAfter v k))]
    rfl

theorem memFinish (d : DecoderState inst i s) (k : Nat) (a : Addr) (can : Canonical a)
    {b : Prefix.SM (Runtime.Bits w)} (comp : Computes b) (hs : SegmentOK seg off addr)
    (width : MoveWidth w) (lock : Bool) :
    Loaded op k a (b >>= fun x => Logical_Mem_Write (size := w) seg off x
      .Normal_Alignment lock false .Memory_Type_Unknown false) := by
  intro form
  obtain ⟨x,o,f,out⟩ := comp i {dataAccess (afterFetches s k) "load" with Next_IP := a}
  have load : AccessState inst i {dataAccess (afterFetches s k) "load" with Next_IP := a} :=
    (((moveAccess d).after k).load).next a
  have acc := accessUpdated load o f
  obtain ⟨m,wm,rfl⟩ := width.nat
  rcases UserAccess.write acc.hardware acc.holes acc.backed hs wm x .Normal_Alignment lock
      false .Memory_Type_Unknown false with ⟨e,err,fail⟩ | ⟨ops,hc,ok⟩
  · refine (op.memoryFault d (Regs.linear s a (f.store s.RFLAGS)) (.status _ _)
      ⟨(afterFetches (updated {dataAccess (afterFetches s k) "load" with Next_IP := a} o f)
        1).oracle,["load"],[]⟩ (by intro p hp; cases hp) err ?_).path
    intro z v
    have v' := variantNext (variantLoad (variantAfter v k)) a
    rw [form z v,specM_bind_run _ _ (out _ v'),fail _ (variantUpdated v' o f)]
    obtain ⟨_,_,_,_,rfl⟩ := v
    rfl
  · refine (op.memory d (Regs.linear s a (f.store s.RFLAGS)) (.status _ _)
      ⟨(afterStore (updated {dataAccess (afterFetches s k) "load" with Next_IP := a} o f)
        ops).oracle,["store","load"],ops⟩ hc (.straight rfl can) ?_).path
    intro z v
    have v' := variantNext (variantLoad (variantAfter v k)) a
    rw [form z v,specM_bind_run _ _ (out _ v'),ok _ (variantUpdated v' o f)]
    obtain ⟨_,_,_,_,rfl⟩ := v
    rfl

end Kernel.Proofs.Direct.UserInstr.AluDest
