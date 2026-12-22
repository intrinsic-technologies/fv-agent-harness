import Kernel.Proofs.UserInstrGroupTwoCore
import X86Proofs.Instructions.Add.Operation
import X86Proofs.Instructions.Or.Operation
import X86Proofs.Instructions.Adc.Operation
import X86Proofs.Instructions.Sbb.Operation
import X86Proofs.Instructions.And.Operation
import X86Proofs.Instructions.Sub.Operation
import X86Proofs.Instructions.Xor.Operation
import X86Proofs.Instructions.Cmp.Operation

namespace Kernel.Proofs.Direct.UserInstr.GroupOne
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec UserAccess
open GroupTwo
open BitForm (Computes updated atNext atLoad nextVariant loadVariant variantUpdated
  accessUpdated)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option backward.isDefEq.lazyWhnfCore false
set_option pp.structureInstances false

variable {w : Int}

theorem addNat (m : Nat) (hm : m = 8 ∨ m = 16 ∨ m = 32 ∨ m = 64) (x y : BitVec m) :
    Computes (Instructions.Operations.ADD m x y) := by
  intro i t
  refine ⟨(addSpec x y).1,t.oracle,(addSpec x y).2,?_⟩
  intro z v
  obtain ⟨_,_,_,_,rfl⟩ := v
  exact add_operation _ m hm x y

theorem orNat (m : Nat) (hm : m = 8 ∨ m = 16 ∨ m = 32 ∨ m = 64) (x y : BitVec m) :
    Computes (Instructions.Operations.OR m x y) := by
  intro i t
  let r := orSpec (oracleBit t.oracle) x y
  refine ⟨r.1,oracleSkip t.oracle 1,r.2,?_⟩
  intro z v
  obtain ⟨_,_,_,_,rfl⟩ := v
  exact or_operation _ m hm x y

theorem adcNat (m : Nat) (hm : m = 8 ∨ m = 16 ∨ m = 32 ∨ m = 64) (x y : BitVec m) :
    Computes (Instructions.Operations.ADC m x y) := by
  intro i t
  let r := adcSpec (StatusFlags.ofRFLAGS t.RFLAGS).CF x y
  refine ⟨r.1,t.oracle,r.2,?_⟩
  intro z v
  obtain ⟨_,_,_,_,rfl⟩ := v
  exact adc_operation _ m hm x y

theorem sbbNat (m : Nat) (hm : m = 8 ∨ m = 16 ∨ m = 32 ∨ m = 64) (x y : BitVec m) :
    Computes (Instructions.Operations.SBB m x y) := by
  intro i t
  let r := sbbSpec (StatusFlags.ofRFLAGS t.RFLAGS).CF x y
  refine ⟨r.1,t.oracle,r.2,?_⟩
  intro z v
  obtain ⟨_,_,_,_,rfl⟩ := v
  exact sbb_operation _ m hm x y

theorem andNat (m : Nat) (hm : m = 8 ∨ m = 16 ∨ m = 32 ∨ m = 64) (x y : BitVec m) :
    Computes (Instructions.Operations.AND m x y) := by
  intro i t
  let r := andSpec (oracleBit t.oracle) x y
  refine ⟨r.1,oracleSkip t.oracle 1,r.2,?_⟩
  intro z v
  obtain ⟨_,_,_,_,rfl⟩ := v
  exact and_operation _ m hm x y

theorem subNat (m : Nat) (hm : m = 8 ∨ m = 16 ∨ m = 32 ∨ m = 64) (x y : BitVec m) :
    Computes (Instructions.Operations.SUB m x y) := by
  intro i t
  refine ⟨(subSpec x y).1,t.oracle,(subSpec x y).2,?_⟩
  intro z v
  obtain ⟨_,_,_,_,rfl⟩ := v
  exact sub_operation _ m hm x y

theorem xorNat (m : Nat) (hm : m = 8 ∨ m = 16 ∨ m = 32 ∨ m = 64) (x y : BitVec m) :
    Computes (Instructions.Operations.XOR m x y) := by
  intro i t
  let r := xorSpec (oracleBit t.oracle) x y
  refine ⟨r.1,oracleSkip t.oracle 1,r.2,?_⟩
  intro z v
  obtain ⟨_,_,_,_,rfl⟩ := v
  exact xor_operation _ m hm x y

theorem cmpNat (m : Nat) (hm : m = 8 ∨ m = 16 ∨ m = 32 ∨ m = 64) (x y : BitVec m) :
    Computes (Instructions.Operations.CMP m x y) := by
  intro i t
  refine ⟨(),t.oracle,cmpSpec x y,?_⟩
  intro z v
  obtain ⟨_,_,_,_,rfl⟩ := v
  exact cmp_operation _ m hm x y

theorem addComputes (h : MoveWidth w) (x y : Runtime.Bits w) :
    Computes (Instructions.Operations.ADD w x y) := by
  rcases h with rfl | rfl | rfl | rfl
  · exact addNat 8 (by decide) x y
  · exact addNat 16 (by decide) x y
  · exact addNat 32 (by decide) x y
  · exact addNat 64 (by decide) x y

theorem orComputes (h : MoveWidth w) (x y : Runtime.Bits w) :
    Computes (Instructions.Operations.OR w x y) := by
  rcases h with rfl | rfl | rfl | rfl
  · exact orNat 8 (by decide) x y
  · exact orNat 16 (by decide) x y
  · exact orNat 32 (by decide) x y
  · exact orNat 64 (by decide) x y

theorem adcComputes (h : MoveWidth w) (x y : Runtime.Bits w) :
    Computes (Instructions.Operations.ADC w x y) := by
  rcases h with rfl | rfl | rfl | rfl
  · exact adcNat 8 (by decide) x y
  · exact adcNat 16 (by decide) x y
  · exact adcNat 32 (by decide) x y
  · exact adcNat 64 (by decide) x y

theorem sbbComputes (h : MoveWidth w) (x y : Runtime.Bits w) :
    Computes (Instructions.Operations.SBB w x y) := by
  rcases h with rfl | rfl | rfl | rfl
  · exact sbbNat 8 (by decide) x y
  · exact sbbNat 16 (by decide) x y
  · exact sbbNat 32 (by decide) x y
  · exact sbbNat 64 (by decide) x y

theorem andComputes (h : MoveWidth w) (x y : Runtime.Bits w) :
    Computes (Instructions.Operations.AND w x y) := by
  rcases h with rfl | rfl | rfl | rfl
  · exact andNat 8 (by decide) x y
  · exact andNat 16 (by decide) x y
  · exact andNat 32 (by decide) x y
  · exact andNat 64 (by decide) x y

theorem subComputes (h : MoveWidth w) (x y : Runtime.Bits w) :
    Computes (Instructions.Operations.SUB w x y) := by
  rcases h with rfl | rfl | rfl | rfl
  · exact subNat 8 (by decide) x y
  · exact subNat 16 (by decide) x y
  · exact subNat 32 (by decide) x y
  · exact subNat 64 (by decide) x y

theorem xorComputes (h : MoveWidth w) (x y : Runtime.Bits w) :
    Computes (Instructions.Operations.XOR w x y) := by
  rcases h with rfl | rfl | rfl | rfl
  · exact xorNat 8 (by decide) x y
  · exact xorNat 16 (by decide) x y
  · exact xorNat 32 (by decide) x y
  · exact xorNat 64 (by decide) x y

theorem cmpComputes (h : MoveWidth w) (x y : Runtime.Bits w) :
    Computes (Instructions.Operations.CMP w x y) := by
  rcases h with rfl | rfl | rfl | rfl
  · exact cmpNat 8 (by decide) x y
  · exact cmpNat 16 (by decide) x y
  · exact cmpNat 32 (by decide) x y
  · exact cmpNat 64 (by decide) x y

theorem sext8 (h : MoveWidth w) : (((8 : Int).toNat : Nat) : Int) ≤ w := by
  rcases h with rfl | rfl | rfl | rfl <;> decide

theorem sextZ (h : w = 16 ∨ w = 32 ∨ w = 64) :
    0 < (Std.Integer.Min w 32).toNat ∧ (((Std.Integer.Min w 32).toNat : Nat) : Int) ≤ w := by
  rcases h with rfl | rfl | rfl <;> decide

theorem divZ (h : w = 16 ∨ w = 32 ∨ w = 64) : 0 ≤ Std.Integer.Min w 32 := by
  rcases h with rfl | rfl | rfl <;> decide

theorem immzLen (h : w = 16 ∨ w = 32 ∨ w = 64) :
    BitVec.ofInt 64 (Std.Integer.Min w 32 / 8) = BitVec.ofNat 64 2 ∨
      BitVec.ofInt 64 (Std.Integer.Min w 32 / 8) = BitVec.ofNat 64 4 := by
  rcases h with rfl | rfl | rfl
  · exact .inl (by decide)
  · exact .inr (by decide)
  · exact .inr (by decide)

theorem regCanonicalLen {ip : Addr} (low : ip.toNat < 2^46) (L : Nat) (hL : L ≤ 4) :
    Canonical (BitVec.add (BitVec.add ip 2#64) (BitVec.ofNat 64 L)) := by
  change Canonical (ip + BitVec.ofNat 64 2 + BitVec.ofNat 64 L)
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact Canonical.next low (k := 2 + L) (by omega)

theorem memCanonicalLen {ip next : Addr} (low : ip.toNat < 2^46)
    (adv : Prefix.Advanced (BitVec.add ip 2#64) next) (L : Nat) (hL : L ≤ 4) :
    Canonical (BitVec.add next (BitVec.ofNat 64 L)) := by
  obtain ⟨k,h,rfl⟩ := adv
  have hc := Canonical.next low (k := 2+k+L) (by omega)
  rw [BitVec.ofNat_add,BitVec.ofNat_add,← BitVec.add_assoc,← BitVec.add_assoc] at hc
  exact hc

theorem regCanonicalZ {ip : Addr} (low : ip.toNat < 2^46) (h : w = 16 ∨ w = 32 ∨ w = 64) :
    Canonical (BitVec.add (BitVec.add ip 2#64) (BitVec.ofInt 64 (Std.Integer.Min w 32 / 8))) := by
  rcases immzLen h with e | e <;> rw [e]
  · exact regCanonicalLen low 2 (by decide)
  · exact regCanonicalLen low 4 (by decide)

theorem memCanonicalZ {ip next : Addr} (low : ip.toNat < 2^46)
    (adv : Prefix.Advanced (BitVec.add ip 2#64) next) (h : w = 16 ∨ w = 32 ∨ w = 64) :
    Canonical (BitVec.add next (BitVec.ofInt 64 (Std.Integer.Min w 32 / 8))) := by
  rcases immzLen h with e | e <;> rw [e]
  · exact memCanonicalLen low adv 2 (by decide)
  · exact memCanonicalLen low adv 4 (by decide)

theorem divRun (h : w = 16 ∨ w = 32 ∨ w = 64) (t : BusCpu) :
    (Std.Integer.Positive_Divide (Std.Integer.Min w 32) 8 : Prefix.SM Int).run t =
      (.ok (Std.Integer.Min w 32 / 8),t) := by
  rw [stdPositiveDivide_eq_pure (divZ h) (by decide)]
  rfl

theorem finishInt (a : Addr) (q : Int) (tail : Prefix.SM Unit) (t : BusCpu) :
    (do
      Next_IP.assign (← Std.Bits.Add_int (n := 64) a q)
      tail : Prefix.SM Unit).run t =
      tail.run {t with Next_IP := BitVec.add a (BitVec.ofInt 64 q)} := rfl

theorem finishDiv (a : Addr) (h : w = 16 ∨ w = 32 ∨ w = 64) (tail : Prefix.SM Unit) (t : BusCpu) :
    (do
      Next_IP.assign (← Std.Bits.Add_int (n := 64) a
        (← Std.Integer.Positive_Divide (Std.Integer.Min w 32) 8))
      tail : Prefix.SM Unit).run t =
      tail.run {t with Next_IP := BitVec.add a (BitVec.ofInt 64 (Std.Integer.Min w 32 / 8))} := by
  refine (specM_bind_run _ _ (divRun h t)).trans ?_
  exact finishInt a _ tail t

variable [inst : Bindings] {i : Fin 16} {s : BusCpu} {n j k : Nat} {ip : Addr}
  {c : Instruction_Context} {keep esc : Bool} {ob : BitVec 8}
  {seg : Segment} {off addr : Addr}

theorem loadL (h : AccessState inst i s) (hs : SegmentOK seg off addr) (width : MoveWidth w)
    (lock : Bool) (clear : BusLockOff s) :
    (∃ e, DataFault e ∧ ∀ z, Prefix.Variant i s z →
      (Logical_Mem_Read seg off w .Memory_Read_Modify_Write .Normal_Alignment lock).run z =
        (.error e,afterFetches z 1)) ∨
    (∃ x : Runtime.Bits w, ∀ z, Prefix.Variant i s z →
      (Logical_Mem_Read seg off w .Memory_Read_Modify_Write .Normal_Alignment lock).run z =
        (.ok x,dataAccess z "load")) := by
  obtain ⟨m,wm,rfl⟩ := width.nat
  exact UserAccess.read h.hardware h.holes h.backed hs wm .Normal_Alignment
    .Memory_Read_Modify_Write (.inr rfl) lock (fun _ => rfl) (fun _ => clear)

theorem loadR (h : AccessState inst i s) (hs : SegmentOK seg off addr) (width : MoveWidth w)
    (clear : BusLockOff s) :
    (∃ e, DataFault e ∧ ∀ z, Prefix.Variant i s z →
      (Logical_Mem_Read seg off w .Memory_Read .Normal_Alignment false).run z =
        (.error e,afterFetches z 1)) ∨
    (∃ x : Runtime.Bits w, ∀ z, Prefix.Variant i s z →
      (Logical_Mem_Read seg off w .Memory_Read .Normal_Alignment false).run z =
        (.ok x,dataAccess z "load")) := by
  obtain ⟨m,wm,rfl⟩ := width.nat
  exact UserAccess.read h.hardware h.holes h.backed hs wm .Normal_Alignment
    .Memory_Read (.inl rfl) false (fun e => by cases e) (fun _ => clear)

theorem storeL (h : AccessState inst i s) (hs : SegmentOK seg off addr) (width : MoveWidth w)
    (value : Runtime.Bits w) (lock : Bool) :
    (∃ e, DataFault e ∧ ∀ z, Prefix.Variant i s z →
      (Logical_Mem_Write (size := w) seg off value .Normal_Alignment lock false
        .Memory_Type_Unknown false).run z = (.error e,afterFetches z 1)) ∨
    (∃ ops, Confined i ops ∧ ∀ z, Prefix.Variant i s z →
      (Logical_Mem_Write (size := w) seg off value .Normal_Alignment lock false
        .Memory_Type_Unknown false).run z = (.ok (),afterStore z ops)) := by
  obtain ⟨m,wm,rfl⟩ := width.nat
  exact UserAccess.write h.hardware h.holes h.backed hs wm value
    .Normal_Alignment lock false .Memory_Type_Unknown false

theorem memResultL (op : Opcode i s esc c ip ob n j keep) (d : DecoderState inst i s)
    (k : Nat) (a : Addr) (can : Canonical a) (hs : SegmentOK seg off addr) (width : MoveWidth w)
    (lock : Bool) (act : Prefix.SM (Runtime.Bits w)) (comp : Computes act)
    (run : ∀ z, Prefix.Variant i s z → (decoder esc ip c).run (afterFetches z n) =
      some ((do
        let r ← act
        Logical_Mem_Write (size := w) seg off r .Normal_Alignment lock false
          .Memory_Type_Unknown false).run (atLoad z k a))) : PathReplay i s := by
  obtain ⟨value,o,f,out⟩ := comp i (atLoad s k a)
  let u := Regs.linear s a (f.store s.RFLAGS)
  have base : AccessState inst i s := ⟨d.hardware,d.memory.holes,d.memory.slots i⟩
  have load : AccessState inst i (atLoad s k a) := ((base.after k).load).next a
  let t := updated (atLoad s k a) o f
  rcases storeL (accessUpdated load o f) hs width value lock with ⟨err,herr,fail⟩|⟨ops,hc,ok⟩
  · let eff : MemEffect := ⟨(afterFetches t 1).oracle,["load"],[]⟩
    refine (op.memoryFault d u (.status s.RFLAGS f) eff (by intro p hp; cases hp) herr ?_).path
    intro z v
    have v' := loadVariant v k a
    rw [run z v,specM_bind_run _ _ (out _ v'),fail _ (variantUpdated v' o f)]
    obtain ⟨_,_,_,_,rfl⟩ := v
    rfl
  · let eff : MemEffect := ⟨(afterStore t ops).oracle,["store","load"],ops⟩
    refine (op.memory d u (.status s.RFLAGS f) eff hc (.straight rfl can) ?_).path
    intro z v
    have v' := loadVariant v k a
    rw [run z v,specM_bind_run _ _ (out _ v'),ok _ (variantUpdated v' o f)]
    obtain ⟨_,_,_,_,rfl⟩ := v
    rfl

variable {op : Opcode i s esc c ip ob n j keep}

theorem Accepts.sext {m : Int} (y : Runtime.Bits m) (h0 : 0 < m.toNat)
    (h : ((m.toNat : Nat) : Int) ≤ w) (cont : Runtime.Bits w → Prefix.SM Unit)
    (rest : Accepts op k (cont (y.signExtend w.toNat))) :
    Accepts op k (Std.Bits.Sign_Extend y w >>= cont) :=
  Accepts.step _ _ _ (fun t => by rw [stdSignExtend_eq_pure y h0 h]; rfl) rest

theorem Accepts.fetchMin (d : DecoderState inst i s) (a : Addr) (h : w = 16 ∨ w = 32 ∨ w = 64)
    (cont : Runtime.Bits (Std.Integer.Min w 32) → Prefix.SM Unit)
    (rest : ∀ y l, Accepts op l (cont y)) :
    Accepts op k (Mem_Fetch a (Std.Integer.Min w 32) >>= cont) := by
  rcases h with rfl | rfl | rfl
  · exact Accepts.read d _ _ (d.fetch a 16 (by decide)) rest
  · exact Accepts.read d _ _ (d.fetch a 32 (by decide)) rest
  · exact Accepts.read d _ _ (d.fetch a 32 (by decide)) rest

theorem Accepts.div (h : w = 16 ∨ w = 32 ∨ w = 64) (cont : Int → Prefix.SM Unit)
    (rest : Accepts op k (cont (Std.Integer.Min w 32 / 8))) :
    Accepts op k (Std.Integer.Positive_Divide (Std.Integer.Min w 32) 8 >>= cont) :=
  Accepts.step _ _ _ (divRun h) rest

theorem Accepts.addInt (a : Addr) (q : Int) (cont : Addr → Prefix.SM Unit)
    (rest : Accepts op k (cont (BitVec.add a (BitVec.ofInt 64 q)))) :
    Accepts op k (liftM (Std.Bits.Add_int (n := 64) a q) >>= cont) :=
  Accepts.step _ _ _ (fun _ => rfl) rest

theorem Accepts.flags (d : DecoderState inst i s) (a : Addr) (can : Canonical a)
    (act : Prefix.SM Unit) (comp : Computes act) (body : Prefix.SM Unit)
    (finish : ∀ t, body.run t = act.run {t with Next_IP := a}) : Accepts op k body := by
  intro form
  refine regResult op d k a can act comp (fun _ => pure ()) (fun _ => GprOnly.done) ?_
  intro z v
  exact (form z v).trans (congrArg some ((finish _).trans (specM_bind_pure_unit_run _ _).symm))

theorem Accepts.rmw (d : DecoderState inst i s) (extra : OperandState s)
    (a : Addr) (can : Canonical a) (hs : SegmentOK seg off addr) (width : MoveWidth w)
    (lock : Bool) (cont : Runtime.Bits w → Prefix.SM Unit)
    (act : Runtime.Bits w → Prefix.SM (Runtime.Bits w)) (comp : ∀ x, Computes (act x))
    (finish : ∀ x t, (cont x).run t = (do
      let r ← act x
      Logical_Mem_Write (size := w) seg off r .Normal_Alignment lock false
        .Memory_Type_Unknown false).run {t with Next_IP := a}) :
    Accepts op k (Logical_Mem_Read seg off w .Memory_Read_Modify_Write .Normal_Alignment lock >>=
      cont) := by
  intro form
  have h : AccessState inst i s := ⟨d.hardware,d.memory.holes,d.memory.slots i⟩
  rcases loadL (h.after k) hs width lock extra.off with ⟨err,bad,fail⟩|⟨x,run⟩
  · let eff : MemEffect := ⟨(afterFetches (afterFetches s k) 1).oracle,[],[]⟩
    refine (op.memoryFault d (Regs.linear s s.Next_IP s.RFLAGS) (.refl _) eff
      (by intro p hp; cases hp) bad ?_).path
    intro z v
    rw [form z v,specM_bind_run_error _ _ (fail _ (variantAfter v k))]
    obtain ⟨_,_,_,_,rfl⟩ := v
    rfl
  · refine memResultL op d k a can hs width lock (act x) (comp x) ?_
    intro z v
    rw [form z v,specM_bind_run _ _ (run _ (variantAfter v k)),finish]
    rfl

theorem Accepts.compare (d : DecoderState inst i s) (extra : OperandState s)
    (a : Addr) (can : Canonical a) (hs : SegmentOK seg off addr) (width : MoveWidth w)
    (cont : Runtime.Bits w → Prefix.SM Unit) (act : Runtime.Bits w → Prefix.SM Unit)
    (comp : ∀ x, Computes (act x))
    (finish : ∀ x t, (cont x).run t = (act x).run {t with Next_IP := a}) :
    Accepts op k (Logical_Mem_Read seg off w .Memory_Read .Normal_Alignment false >>= cont) := by
  intro form
  have h : AccessState inst i s := ⟨d.hardware,d.memory.holes,d.memory.slots i⟩
  rcases loadR (h.after k) hs width extra.off with ⟨err,bad,fail⟩|⟨x,run⟩
  · let eff : MemEffect := ⟨(afterFetches (afterFetches s k) 1).oracle,[],[]⟩
    refine (op.memoryFault d (Regs.linear s s.Next_IP s.RFLAGS) (.refl _) eff
      (by intro p hp; cases hp) bad ?_).path
    intro z v
    rw [form z v,specM_bind_run_error _ _ (fail _ (variantAfter v k))]
    obtain ⟨_,_,_,_,rfl⟩ := v
    rfl
  · obtain ⟨⟨⟩,o,f,out⟩ := comp x i (atLoad s k a)
    refine (op.memory d (Regs.linear s a (f.store s.RFLAGS)) (.status _ _) ⟨o,["load"],[]⟩
      (by intro p hp; cases hp) (.straight rfl can) ?_).path
    intro z v
    refine (form z v).trans ?_
    rw [specM_bind_run _ _ (run _ (variantAfter v k)),finish]
    change some ((act x).run (atLoad z k a)) = _
    rw [out _ (loadVariant v k a)]
    obtain ⟨_,_,_,_,rfl⟩ := v
    rfl

end Kernel.Proofs.Direct.UserInstr.GroupOne
