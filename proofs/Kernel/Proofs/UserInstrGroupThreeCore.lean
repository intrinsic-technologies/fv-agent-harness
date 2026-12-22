import Kernel.Proofs.UserAccessMoves
import Kernel.Proofs.UserInstrOperandState
import Kernel.Proofs.UserInstrGroupTwoCore
import Kernel.Proofs.UserInstrAluDestCore
import Kernel.Proofs.UserInstrGroupThreeDivide
import X86Proofs.Instructions.Not.Operation
import X86Proofs.Instructions.Neg.Operation
import X86Proofs.Instructions.Test.Operation
import X86Proofs.Instructions.Mul.Operation
import X86Proofs.Instructions.Imul.Operation

namespace Kernel.Proofs.Direct.UserInstr.GroupThree
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec UserAccess BitForm AluDest
open GroupTwo (regCases immRegCanonical immMemCanonical)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option backward.isDefEq.lazyWhnfCore false
set_option pp.structureInstances false

def Effect (act : Prefix.SM Unit) : Prop :=
  ∀ (i : Fin 16) (t : BusCpu),
    (∃ (o : Runtime.Oracle) (f : StatusFlags) (regs : Runtime.Array 32 Addr),
      ∀ z, Prefix.Variant i t z → act.run z = (.ok (),{updated z o f with GPR := regs})) ∨
    (∀ z, Prefix.Variant i t z → act.run z = (.error de,z))

theorem deVector : UserFault.Hardware DE_Exception ∧ DE_Exception ≠ 1 := by
  unfold UserFault.Hardware DE_Exception
  decide

theorem Effect.flags {act : Prefix.SM Unit} (h : Computes act) : Effect act := by
  intro i t
  obtain ⟨u,o,f,out⟩ := h i t
  refine .inl ⟨o,f,t.GPR,?_⟩
  intro z v
  rw [out z v]
  obtain ⟨_,_,_,_,rfl⟩ := v
  rfl

variable {w : Int}

theorem computesTest (width : MoveWidth w) (x y : Runtime.Bits w) :
    Computes (Instructions.Operations.TEST w x y) := by
  intro i t
  refine ⟨(),oracleSkip t.oracle 1,testSpec (oracleBit t.oracle) x y,?_⟩
  intro z v
  obtain ⟨_,_,_,_,rfl⟩ := v
  rcases width with rfl|rfl|rfl|rfl
  all_goals exact test_operation _ _ (by decide) x y

theorem computesNeg (width : MoveWidth w) (x : Runtime.Bits w) :
    Computes (Instructions.Operations.NEG w x) := by
  intro i t
  refine ⟨(negSpec x).1,t.oracle,(negSpec x).2,?_⟩
  intro z v
  obtain ⟨_,_,_,_,rfl⟩ := v
  rcases width with rfl|rfl|rfl|rfl
  all_goals exact neg_operation _ _ (by decide) x

theorem computesNot (width : MoveWidth w) (x : Runtime.Bits w) :
    Computes (liftM (Instructions.Operations.NOT w x) : Prefix.SM (Runtime.Bits w)) := by
  intro i t
  refine ⟨notSpec x,t.oracle,StatusFlags.ofRFLAGS t.RFLAGS,?_⟩
  intro z v
  obtain ⟨st,m,es,_,rfl⟩ := v
  have keep : updated (perturb t st m es) t.oracle (StatusFlags.ofRFLAGS t.RFLAGS) =
      perturb t st m es := setFlags_ofRFLAGS (perturb t st m es)
  rw [keep]
  rcases width with rfl|rfl|rfl|rfl
  all_goals exact not_operation _ _ (by decide) x

theorem mulByte (x : BitVec 8) : Effect (Instructions.Operations.MUL 8 x) := by
  intro i t
  left
  let r := mulSpec (fun k => oracleBit (oracleSkip t.oracle k)) ((Operand.reg 0 : Operand 8).read t) x
  refine ⟨oracleSkip t.oracle 4,r.2.2,((Operand.reg 0 : Operand 16).write
    (setFlags {t with oracle := oracleSkip t.oracle 4} r.2.2) (r.2.1 ++ r.1)).GPR,?_⟩
  intro z v
  obtain ⟨_,_,_,_,rfl⟩ := v
  exact mul_operation8 _ x

set_option maxHeartbeats 800000 in
theorem mulWide16 (x : BitVec 16) : Effect (Instructions.Operations.MUL 16 x) := by
  intro i t
  left
  let r := mulSpec (fun k => oracleBit (oracleSkip t.oracle k)) ((Operand.reg 0 : Operand 16).read t) x
  refine ⟨oracleSkip t.oracle 4,r.2.2,((Operand.reg 2 : Operand 16).write ((Operand.reg 0 : Operand 16).write
    (setFlags {t with oracle := oracleSkip t.oracle 4} r.2.2) r.1) r.2.1).GPR,?_⟩
  intro z v
  obtain ⟨_,_,_,_,rfl⟩ := v
  exact mul_operation _ 16 (.inl rfl) x

set_option maxHeartbeats 800000 in
theorem mulWide32 (x : BitVec 32) : Effect (Instructions.Operations.MUL 32 x) := by
  intro i t
  left
  let r := mulSpec (fun k => oracleBit (oracleSkip t.oracle k)) ((Operand.reg 0 : Operand 32).read t) x
  refine ⟨oracleSkip t.oracle 4,r.2.2,((Operand.reg 2 : Operand 32).write ((Operand.reg 0 : Operand 32).write
    (setFlags {t with oracle := oracleSkip t.oracle 4} r.2.2) r.1) r.2.1).GPR,?_⟩
  intro z v
  obtain ⟨_,_,_,_,rfl⟩ := v
  exact mul_operation _ 32 (.inr (.inl rfl)) x

set_option maxHeartbeats 800000 in
theorem mulWide64 (x : BitVec 64) : Effect (Instructions.Operations.MUL 64 x) := by
  intro i t
  left
  let r := mulSpec (fun k => oracleBit (oracleSkip t.oracle k)) ((Operand.reg 0 : Operand 64).read t) x
  refine ⟨oracleSkip t.oracle 4,r.2.2,((Operand.reg 2 : Operand 64).write ((Operand.reg 0 : Operand 64).write
    (setFlags {t with oracle := oracleSkip t.oracle 4} r.2.2) r.1) r.2.1).GPR,?_⟩
  intro z v
  obtain ⟨_,_,_,_,rfl⟩ := v
  exact mul_operation _ 64 (.inr (.inr rfl)) x

theorem imulByte (x : BitVec 8) : Effect (Instructions.Operations.IMUL_DOUBLE 8 x) := by
  intro i t
  left
  let r := imulWideSpec (fun k => oracleBit (oracleSkip t.oracle k))
    ((Operand.reg 0 : Operand 8).read t) x
  refine ⟨oracleSkip t.oracle 4,r.2.2,((Operand.reg 0 : Operand 16).write
    (setFlags {t with oracle := oracleSkip t.oracle 4} r.2.2) (r.2.1 ++ r.1)).GPR,?_⟩
  intro z v
  obtain ⟨_,_,_,_,rfl⟩ := v
  exact imul_wide_operation8 _ x

set_option maxHeartbeats 800000 in
theorem imulWide16 (x : BitVec 16) : Effect (Instructions.Operations.IMUL_DOUBLE 16 x) := by
  intro i t
  left
  let r := imulWideSpec (fun k => oracleBit (oracleSkip t.oracle k)) ((Operand.reg 0 : Operand 16).read t) x
  refine ⟨oracleSkip t.oracle 4,r.2.2,((Operand.reg 2 : Operand 16).write ((Operand.reg 0 : Operand 16).write
    (setFlags {t with oracle := oracleSkip t.oracle 4} r.2.2) r.1) r.2.1).GPR,?_⟩
  intro z v
  obtain ⟨_,_,_,_,rfl⟩ := v
  exact imul_wide_operation _ 16 (.inl rfl) x

set_option maxHeartbeats 800000 in
theorem imulWide32 (x : BitVec 32) : Effect (Instructions.Operations.IMUL_DOUBLE 32 x) := by
  intro i t
  left
  let r := imulWideSpec (fun k => oracleBit (oracleSkip t.oracle k)) ((Operand.reg 0 : Operand 32).read t) x
  refine ⟨oracleSkip t.oracle 4,r.2.2,((Operand.reg 2 : Operand 32).write ((Operand.reg 0 : Operand 32).write
    (setFlags {t with oracle := oracleSkip t.oracle 4} r.2.2) r.1) r.2.1).GPR,?_⟩
  intro z v
  obtain ⟨_,_,_,_,rfl⟩ := v
  exact imul_wide_operation _ 32 (.inr (.inl rfl)) x

set_option maxHeartbeats 800000 in
theorem imulWide64 (x : BitVec 64) : Effect (Instructions.Operations.IMUL_DOUBLE 64 x) := by
  intro i t
  left
  let r := imulWideSpec (fun k => oracleBit (oracleSkip t.oracle k)) ((Operand.reg 0 : Operand 64).read t) x
  refine ⟨oracleSkip t.oracle 4,r.2.2,((Operand.reg 2 : Operand 64).write ((Operand.reg 0 : Operand 64).write
    (setFlags {t with oracle := oracleSkip t.oracle 4} r.2.2) r.1) r.2.1).GPR,?_⟩
  intro z v
  obtain ⟨_,_,_,_,rfl⟩ := v
  exact imul_wide_operation _ 64 (.inr (.inr rfl)) x

theorem divByte (x : BitVec 8) : Effect (Instructions.Operations.DIV 8 x) := by
  intro i t
  by_cases hd : DivDefined (n := 8) ((Operand.reg 0 : Operand 16).read t) x
  · left
    let r := divSpec (n := 8) (fun k => oracleBit (oracleSkip t.oracle k))
      ((Operand.reg 0 : Operand 16).read t) x
    refine ⟨oracleSkip t.oracle 6,r.2.2,((Operand.reg 0 : Operand 16).write
      (setFlags {t with oracle := oracleSkip t.oracle 6} r.2.2) (r.2.1 ++ r.1)).GPR,?_⟩
    intro z v
    obtain ⟨_,_,_,_,rfl⟩ := v
    exact div_operation8 _ x hd
  · right
    intro z v
    obtain ⟨_,_,_,_,rfl⟩ := v
    exact divByteError _ x hd

set_option maxHeartbeats 800000 in
theorem divWide16 (x : BitVec 16) : Effect (Instructions.Operations.DIV 16 x) := by
  intro i t
  by_cases hd : DivDefined (n := 16) ((Operand.reg 2 : Operand 16).read t ++ (Operand.reg 0 : Operand 16).read t) x
  · left
    let r := divSpec (n := 16) (fun k => oracleBit (oracleSkip t.oracle k))
      ((Operand.reg 2 : Operand 16).read t ++ (Operand.reg 0 : Operand 16).read t) x
    refine ⟨oracleSkip t.oracle 6,r.2.2,((Operand.reg 0 : Operand 16).write ((Operand.reg 2 : Operand 16).write
      (setFlags {t with oracle := oracleSkip t.oracle 6} r.2.2) r.2.1) r.1).GPR,?_⟩
    intro z v
    obtain ⟨_,_,_,_,rfl⟩ := v
    exact div_operation _ 16 (.inl rfl) x hd
  · right
    intro z v
    obtain ⟨_,_,_,_,rfl⟩ := v
    exact divWideError _ 16 (.inl rfl) x hd

set_option maxHeartbeats 800000 in
theorem divWide32 (x : BitVec 32) : Effect (Instructions.Operations.DIV 32 x) := by
  intro i t
  by_cases hd : DivDefined (n := 32) ((Operand.reg 2 : Operand 32).read t ++ (Operand.reg 0 : Operand 32).read t) x
  · left
    let r := divSpec (n := 32) (fun k => oracleBit (oracleSkip t.oracle k))
      ((Operand.reg 2 : Operand 32).read t ++ (Operand.reg 0 : Operand 32).read t) x
    refine ⟨oracleSkip t.oracle 6,r.2.2,((Operand.reg 0 : Operand 32).write ((Operand.reg 2 : Operand 32).write
      (setFlags {t with oracle := oracleSkip t.oracle 6} r.2.2) r.2.1) r.1).GPR,?_⟩
    intro z v
    obtain ⟨_,_,_,_,rfl⟩ := v
    exact div_operation _ 32 (.inr (.inl rfl)) x hd
  · right
    intro z v
    obtain ⟨_,_,_,_,rfl⟩ := v
    exact divWideError _ 32 (.inr (.inl rfl)) x hd

set_option maxHeartbeats 800000 in
theorem divWide64 (x : BitVec 64) : Effect (Instructions.Operations.DIV 64 x) := by
  intro i t
  by_cases hd : DivDefined (n := 64) ((Operand.reg 2 : Operand 64).read t ++ (Operand.reg 0 : Operand 64).read t) x
  · left
    let r := divSpec (n := 64) (fun k => oracleBit (oracleSkip t.oracle k))
      ((Operand.reg 2 : Operand 64).read t ++ (Operand.reg 0 : Operand 64).read t) x
    refine ⟨oracleSkip t.oracle 6,r.2.2,((Operand.reg 0 : Operand 64).write ((Operand.reg 2 : Operand 64).write
      (setFlags {t with oracle := oracleSkip t.oracle 6} r.2.2) r.2.1) r.1).GPR,?_⟩
    intro z v
    obtain ⟨_,_,_,_,rfl⟩ := v
    exact div_operation _ 64 (.inr (.inr rfl)) x hd
  · right
    intro z v
    obtain ⟨_,_,_,_,rfl⟩ := v
    exact divWideError _ 64 (.inr (.inr rfl)) x hd

theorem idivByte (x : BitVec 8) : Effect (Instructions.Operations.IDIV 8 x) := by
  intro i t
  by_cases hd : IdivDefined (n := 8) ((Operand.reg 0 : Operand 16).read t) x
  · left
    let r := idivSpec (n := 8) (fun k => oracleBit (oracleSkip t.oracle k))
      ((Operand.reg 0 : Operand 16).read t) x
    refine ⟨oracleSkip t.oracle 6,r.2.2,((Operand.reg 0 : Operand 16).write
      (setFlags {t with oracle := oracleSkip t.oracle 6} r.2.2) (r.2.1 ++ r.1)).GPR,?_⟩
    intro z v
    obtain ⟨_,_,_,_,rfl⟩ := v
    exact idiv_operation8 _ x hd
  · right
    intro z v
    obtain ⟨_,_,_,_,rfl⟩ := v
    exact idivByteError _ x hd

set_option maxHeartbeats 800000 in
theorem idivWide16 (x : BitVec 16) : Effect (Instructions.Operations.IDIV 16 x) := by
  intro i t
  by_cases hd : IdivDefined (n := 16) ((Operand.reg 2 : Operand 16).read t ++ (Operand.reg 0 : Operand 16).read t) x
  · left
    let r := idivSpec (n := 16) (fun k => oracleBit (oracleSkip t.oracle k))
      ((Operand.reg 2 : Operand 16).read t ++ (Operand.reg 0 : Operand 16).read t) x
    refine ⟨oracleSkip t.oracle 6,r.2.2,((Operand.reg 0 : Operand 16).write ((Operand.reg 2 : Operand 16).write
      (setFlags {t with oracle := oracleSkip t.oracle 6} r.2.2) r.2.1) r.1).GPR,?_⟩
    intro z v
    obtain ⟨_,_,_,_,rfl⟩ := v
    exact idiv_operation _ 16 (.inl rfl) x hd
  · right
    intro z v
    obtain ⟨_,_,_,_,rfl⟩ := v
    exact idivWideError _ 16 (.inl rfl) x hd

set_option maxHeartbeats 800000 in
theorem idivWide32 (x : BitVec 32) : Effect (Instructions.Operations.IDIV 32 x) := by
  intro i t
  by_cases hd : IdivDefined (n := 32) ((Operand.reg 2 : Operand 32).read t ++ (Operand.reg 0 : Operand 32).read t) x
  · left
    let r := idivSpec (n := 32) (fun k => oracleBit (oracleSkip t.oracle k))
      ((Operand.reg 2 : Operand 32).read t ++ (Operand.reg 0 : Operand 32).read t) x
    refine ⟨oracleSkip t.oracle 6,r.2.2,((Operand.reg 0 : Operand 32).write ((Operand.reg 2 : Operand 32).write
      (setFlags {t with oracle := oracleSkip t.oracle 6} r.2.2) r.2.1) r.1).GPR,?_⟩
    intro z v
    obtain ⟨_,_,_,_,rfl⟩ := v
    exact idiv_operation _ 32 (.inr (.inl rfl)) x hd
  · right
    intro z v
    obtain ⟨_,_,_,_,rfl⟩ := v
    exact idivWideError _ 32 (.inr (.inl rfl)) x hd

set_option maxHeartbeats 800000 in
theorem idivWide64 (x : BitVec 64) : Effect (Instructions.Operations.IDIV 64 x) := by
  intro i t
  by_cases hd : IdivDefined (n := 64) ((Operand.reg 2 : Operand 64).read t ++ (Operand.reg 0 : Operand 64).read t) x
  · left
    let r := idivSpec (n := 64) (fun k => oracleBit (oracleSkip t.oracle k))
      ((Operand.reg 2 : Operand 64).read t ++ (Operand.reg 0 : Operand 64).read t) x
    refine ⟨oracleSkip t.oracle 6,r.2.2,((Operand.reg 0 : Operand 64).write ((Operand.reg 2 : Operand 64).write
      (setFlags {t with oracle := oracleSkip t.oracle 6} r.2.2) r.2.1) r.1).GPR,?_⟩
    intro z v
    obtain ⟨_,_,_,_,rfl⟩ := v
    exact idiv_operation _ 64 (.inr (.inr rfl)) x hd
  · right
    intro z v
    obtain ⟨_,_,_,_,rfl⟩ := v
    exact idivWideError _ 64 (.inr (.inr rfl)) x hd

theorem mulEffect (width : MoveWidth w) (x : Runtime.Bits w) :
    Effect (Instructions.Operations.MUL w x) := by
  rcases width with rfl|rfl|rfl|rfl
  · exact mulByte x
  · exact mulWide16 x
  · exact mulWide32 x
  · exact mulWide64 x

theorem imulEffect (width : MoveWidth w) (x : Runtime.Bits w) :
    Effect (Instructions.Operations.IMUL_DOUBLE w x) := by
  rcases width with rfl|rfl|rfl|rfl
  · exact imulByte x
  · exact imulWide16 x
  · exact imulWide32 x
  · exact imulWide64 x

theorem divEffect (width : MoveWidth w) (x : Runtime.Bits w) :
    Effect (Instructions.Operations.DIV w x) := by
  rcases width with rfl|rfl|rfl|rfl
  · exact divByte x
  · exact divWide16 x
  · exact divWide32 x
  · exact divWide64 x

theorem idivEffect (width : MoveWidth w) (x : Runtime.Bits w) :
    Effect (Instructions.Operations.IDIV w x) := by
  rcases width with rfl|rfl|rfl|rfl
  · exact idivByte x
  · exact idivWide16 x
  · exact idivWide32 x
  · exact idivWide64 x

theorem regCanonical {ip : Addr} (low : ip.toNat < 2^46) : Canonical (BitVec.add ip 2#64) := by
  change Canonical (ip + 2#64)
  exact Canonical.next low (k := 2) (by decide)

theorem endImm {ip p : Addr} (low : ip.toNat < 2^46)
    (adv : Prefix.Advanced (BitVec.add ip 2#64) p) (k : Nat) (hk : k ≤ 4) :
    Canonical (BitVec.add p (BitVec.ofNat 64 k)) := by
  obtain ⟨l,le,rfl⟩ := adv
  have h := Canonical.next low (k := 2+l+k) (by omega)
  rw [BitVec.ofNat_add,BitVec.ofNat_add,← BitVec.add_assoc,← BitVec.add_assoc] at h
  exact h

theorem nextImm (p : Addr) {m : Int} (size : m = 16 ∨ m = 32) (tail : Prefix.SM Unit)
    (t : BusCpu) :
    (do
      Next_IP.assign (← Std.Bits.Add_int (n := 64) p (← Std.Integer.Positive_Divide m 8))
      tail : Prefix.SM Unit).run t =
      tail.run {t with Next_IP := BitVec.add p (BitVec.ofNat 64 (m.toNat / 8))} := by
  rcases size with rfl|rfl <;> rfl

variable [inst : Bindings] {i : Fin 16} {s : BusCpu} {esc keep : Bool} {c : Instruction_Context}
  {ip : Addr} {opc : BitVec 8} {n j k : Nat} {op : Opcode i s esc c ip opc n j keep}
  {seg : Segment} {off addr : Addr}

theorem Acc.imm (d : DecoderState inst i s) (p : Addr) {m : Int}
    (sz : m = 8 ∨ m = 16 ∨ m = 32) (le : m ≤ w)
    (cont : Runtime.Bits w → Prefix.SM Unit) (rest : ∀ x l, Acc op l (cont x)) :
    Acc op k (Mem_Fetch p m >>= fun x =>
      Std.Bits.Sign_Extend (source_size := m) x w >>= cont) := by
  obtain ⟨b,_,rfl⟩ := MoveWidth.nat (w := m) (by unfold MoveWidth; omega)
  refine Acc.read d _ _ (d.fetch p b (by omega)) ?_
  intro x l
  rw [stdSignExtend_eq_pure (n := b) _ (by omega) (by omega : (↑(b : Int).toNat : Int) ≤ w)]
  exact Acc.step _ _ _ (fun _ => rfl) (rest _ l)

theorem Acc.advance (p : Addr) {m : Int} (size : m = 16 ∨ m = 32) (k' : Addr → Prefix.SM Unit)
    (tail : Acc op k (k' (BitVec.add p (BitVec.ofNat 64 (m.toNat / 8))))) :
    Acc op k (Std.Integer.Positive_Divide m 8 >>= fun q =>
      liftM (Std.Bits.Add_int (n := 64) p q) >>= k') := by
  rcases size with rfl|rfl
  · refine Acc.step _ _ (2 : Int) (fun _ => rfl) ?_
    exact Acc.step _ _ (BitVec.add p 2#64) (fun _ => rfl) tail
  · refine Acc.step _ _ (4 : Int) (fun _ => rfl) ?_
    exact Acc.step _ _ (BitVec.add p 4#64) (fun _ => rfl) tail

theorem effFinish (d : DecoderState inst i s) (k : Nat) (a : Addr) (can : Canonical a)
    {act : Prefix.SM Unit} (eff : Effect act) (body : Prefix.SM Unit)
    (finish : ∀ t, body.run t = act.run {t with Next_IP := a}) : Acc op k body := by
  intro form
  rcases eff i {afterFetches s k with Next_IP := a} with ⟨o,f,regs,out⟩ | out
  · refine (op.memory d {Regs.linear s a (f.store s.RFLAGS) with regs := regs} (.status _ _)
      ⟨o,[],[]⟩ (by intro p hp; cases hp) (.straight rfl can) ?_).path
    intro z v
    rw [form z v,finish,out _ (variantNext (variantAfter v k) a)]
    obtain ⟨_,_,_,_,rfl⟩ := v
    rfl
  · refine (op.memoryException d (Regs.linear s a s.RFLAGS) (.refl _)
      ⟨(afterFetches s k).oracle,[],[]⟩ (by intro p hp; cases hp) ⟨DE_Exception,0,0⟩
      deVector.1 deVector.2 ?_).path
    intro z v
    rw [form z v,finish,out _ (variantNext (variantAfter v k) a)]
    obtain ⟨_,_,_,_,rfl⟩ := v
    rfl

theorem effLoad (d : DecoderState inst i s) (extra : OperandState s) (a : Addr) (can : Canonical a)
    (hs : SegmentOK seg off addr) (width : MoveWidth w)
    {act : Runtime.Bits w → Prefix.SM Unit} (eff : ∀ x, Effect (act x))
    (cont : Runtime.Bits w → Prefix.SM Unit)
    (finish : ∀ x t, (cont x).run t = (act x).run {t with Next_IP := a}) :
    Acc op k (Logical_Mem_Read seg off w .Memory_Read .Normal_Alignment false >>= cont) := by
  intro form
  have h : AccessState inst i (afterFetches s k) := (moveAccess d).after k
  obtain ⟨m,wm,rfl⟩ := width.nat
  rcases UserAccess.read h.hardware h.holes h.backed hs wm .Normal_Alignment .Memory_Read
      (.inl rfl) false (by intro bad; cases bad) (fun _ => extra.off) with ⟨e,err,bad⟩ | ⟨x,rd⟩
  · refine (op.memoryFault d (Regs.linear s s.Next_IP s.RFLAGS) (.refl _)
      ⟨(afterFetches (afterFetches s k) 1).oracle,[],[]⟩ (by intro p hp; cases hp) err ?_).path
    intro z v
    rw [form z v,specM_bind_run_error _ _ (bad _ (variantAfter v k))]
    obtain ⟨_,_,_,_,rfl⟩ := v
    rfl
  · rcases eff x i {dataAccess (afterFetches s k) "load" with Next_IP := a} with
      ⟨o,f,regs,out⟩ | out
    · refine (op.memory d {Regs.linear s a (f.store s.RFLAGS) with regs := regs} (.status _ _)
        ⟨o,["load"],[]⟩ (by intro p hp; cases hp) (.straight rfl can) ?_).path
      intro z v
      rw [form z v,specM_bind_run _ _ (rd _ (variantAfter v k)),finish,
        out _ (variantNext (variantLoad (variantAfter v k)) a)]
      obtain ⟨_,_,_,_,rfl⟩ := v
      rfl
    · refine (op.memoryException d (Regs.linear s a s.RFLAGS) (.refl _)
        ⟨(dataAccess (afterFetches s k) "load").oracle,["load"],[]⟩ (by intro p hp; cases hp)
        ⟨DE_Exception,0,0⟩ deVector.1 deVector.2 ?_).path
      intro z v
      rw [form z v,specM_bind_run _ _ (rd _ (variantAfter v k)),finish,
        out _ (variantNext (variantLoad (variantAfter v k)) a)]
      obtain ⟨_,_,_,_,rfl⟩ := v
      rfl

theorem formAcc (op : Opcode i s esc c ip opc n j keep) (d : DecoderState inst i s)
    (body : Prefix.SM Unit) (dispatch : op.RunsForm j body)
    (fail : ∀ (z t : BusCpu) (e : Prefix.Error),
      (Mem_Fetch (BitVec.add ip 1#64) 8).run z = (.error e,t) → body.run z = (.error e,t))
    (cases : ∀ b : BitVec 8, ∃ a : Prefix.SM Unit, (∀ k, Acc op k a) ∧
      ∀ z t : BusCpu, (Mem_Fetch (BitVec.add ip 1#64) 8).run z = (.ok b,t) →
        In64BitMode t → DecoderFeatures t → body.run z = a.run t) : PathReplay i s := by
  rcases op.modRM d body dispatch fail (fun b => (cases b).choose)
      (fun z t b => (cases b).choose_spec.2 z t) with done | ⟨b,k,form⟩
  · exact done
  · exact (cases b).choose_spec.1 k form

end Kernel.Proofs.Direct.UserInstr.GroupThree
