import Kernel.Proofs.UserAccessMoves
import Kernel.Proofs.UserInstrOperandState
import Kernel.Proofs.PrepMsrUserInstrBitRead
import X86Proofs.Instructions.Rol.Operation
import X86Proofs.Instructions.Ror.Operation
import X86Proofs.Instructions.Rcl.Operation
import X86Proofs.Instructions.Rcr.Operation
import X86Proofs.Instructions.Shl.Operation
import X86Proofs.Instructions.Shr.Operation
import X86Proofs.Instructions.Sar.Operation

namespace Kernel.Proofs.Direct.UserInstr.GroupTwo
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec UserAccess
open BitForm (Computes updated atNext atLoad nextVariant loadVariant variantUpdated
  accessUpdated finishNext finishImm)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option backward.isDefEq.lazyWhnfCore false
set_option pp.structureInstances false

variable {w : Int}

theorem rolNat (m : Nat) (hm : m = 8 ∨ m = 16 ∨ m = 32 ∨ m = 64) (x : BitVec m) (y : BitVec 8) :
    Computes (Instructions.Operations.ROL m x y) := by
  intro i t
  let r := rolSpec (StatusFlags.ofRFLAGS t.RFLAGS) (oracleBit t.oracle) (shiftCount m y) x
  refine ⟨r.1,oracleSkip t.oracle (rolOracleBits (shiftCount m y)),r.2,?_⟩
  intro z v
  obtain ⟨_,_,_,_,rfl⟩ := v
  exact rol_operation _ m hm x y

theorem rorNat (m : Nat) (hm : m = 8 ∨ m = 16 ∨ m = 32 ∨ m = 64) (x : BitVec m) (y : BitVec 8) :
    Computes (Instructions.Operations.ROR m x y) := by
  intro i t
  let r := rorSpec (StatusFlags.ofRFLAGS t.RFLAGS) (oracleBit t.oracle) (shiftCount m y) x
  refine ⟨r.1,oracleSkip t.oracle (rorOracleBits (shiftCount m y)),r.2,?_⟩
  intro z v
  obtain ⟨_,_,_,_,rfl⟩ := v
  exact ror_operation _ m hm x y

theorem rclNat (m : Nat) (hm : m = 8 ∨ m = 16 ∨ m = 32 ∨ m = 64) (x : BitVec m) (y : BitVec 8) :
    Computes (Instructions.Operations.RCL m x y) := by
  intro i t
  let r := rclSpec (StatusFlags.ofRFLAGS t.RFLAGS) (oracleBit t.oracle)
    (StatusFlags.ofRFLAGS t.RFLAGS).CF (shiftCount m y) x
  refine ⟨r.1,oracleSkip t.oracle (rclOracleBits (shiftCount m y)),r.2,?_⟩
  intro z v
  obtain ⟨_,_,_,_,rfl⟩ := v
  exact rcl_operation _ m hm x y

theorem rcrNat (m : Nat) (hm : m = 8 ∨ m = 16 ∨ m = 32 ∨ m = 64) (x : BitVec m) (y : BitVec 8) :
    Computes (Instructions.Operations.RCR m x y) := by
  intro i t
  let r := rcrSpec (StatusFlags.ofRFLAGS t.RFLAGS) (oracleBit t.oracle)
    (StatusFlags.ofRFLAGS t.RFLAGS).CF (shiftCount m y) x
  refine ⟨r.1,oracleSkip t.oracle (rcrOracleBits (shiftCount m y)),r.2,?_⟩
  intro z v
  obtain ⟨_,_,_,_,rfl⟩ := v
  exact rcr_operation _ m hm x y

theorem shlNat (m : Nat) (hm : m = 8 ∨ m = 16 ∨ m = 32 ∨ m = 64) (x : BitVec m) (y : BitVec 8) :
    Computes (Instructions.Operations.SHL m x y) := by
  intro i t
  let r := shlSpec (StatusFlags.ofRFLAGS t.RFLAGS) (oracleBit t.oracle)
    (shlOracleAF t.oracle (shiftCount m y)) (shiftCount m y) x
  refine ⟨r.1,oracleSkip t.oracle (shlOracleBits (shiftCount m y)),r.2,?_⟩
  intro z v
  obtain ⟨_,_,_,_,rfl⟩ := v
  exact shl_operation _ m hm x y

theorem shrNat (m : Nat) (hm : m = 8 ∨ m = 16 ∨ m = 32 ∨ m = 64) (x : BitVec m) (y : BitVec 8) :
    Computes (Instructions.Operations.SHR m x y) := by
  intro i t
  let r := shrSpec (StatusFlags.ofRFLAGS t.RFLAGS) (oracleBit t.oracle)
    (shrOracleAF t.oracle (shiftCount m y)) (shiftCount m y) x
  refine ⟨r.1,oracleSkip t.oracle (shrOracleBits (shiftCount m y)),r.2,?_⟩
  intro z v
  obtain ⟨_,_,_,_,rfl⟩ := v
  exact shr_operation _ m hm x y

theorem sarNat (m : Nat) (hm : m = 8 ∨ m = 16 ∨ m = 32 ∨ m = 64) (x : BitVec m) (y : BitVec 8) :
    Computes (Instructions.Operations.SAR m x y) := by
  intro i t
  let r := sarSpec (StatusFlags.ofRFLAGS t.RFLAGS) (oracleBit t.oracle)
    (sarOracleAF t.oracle (shiftCount m y)) (shiftCount m y) x
  refine ⟨r.1,oracleSkip t.oracle (sarOracleBits (shiftCount m y)),r.2,?_⟩
  intro z v
  obtain ⟨_,_,_,_,rfl⟩ := v
  exact sar_operation _ m hm x y

theorem rolComputes (h : MoveWidth w) (x : Runtime.Bits w) (y : BitVec 8) :
    Computes (Instructions.Operations.ROL w x y) := by
  rcases h with rfl | rfl | rfl | rfl
  · exact rolNat 8 (by decide) x y
  · exact rolNat 16 (by decide) x y
  · exact rolNat 32 (by decide) x y
  · exact rolNat 64 (by decide) x y

theorem rorComputes (h : MoveWidth w) (x : Runtime.Bits w) (y : BitVec 8) :
    Computes (Instructions.Operations.ROR w x y) := by
  rcases h with rfl | rfl | rfl | rfl
  · exact rorNat 8 (by decide) x y
  · exact rorNat 16 (by decide) x y
  · exact rorNat 32 (by decide) x y
  · exact rorNat 64 (by decide) x y

theorem rclComputes (h : MoveWidth w) (x : Runtime.Bits w) (y : BitVec 8) :
    Computes (Instructions.Operations.RCL w x y) := by
  rcases h with rfl | rfl | rfl | rfl
  · exact rclNat 8 (by decide) x y
  · exact rclNat 16 (by decide) x y
  · exact rclNat 32 (by decide) x y
  · exact rclNat 64 (by decide) x y

theorem rcrComputes (h : MoveWidth w) (x : Runtime.Bits w) (y : BitVec 8) :
    Computes (Instructions.Operations.RCR w x y) := by
  rcases h with rfl | rfl | rfl | rfl
  · exact rcrNat 8 (by decide) x y
  · exact rcrNat 16 (by decide) x y
  · exact rcrNat 32 (by decide) x y
  · exact rcrNat 64 (by decide) x y

theorem shlComputes (h : MoveWidth w) (x : Runtime.Bits w) (y : BitVec 8) :
    Computes (Instructions.Operations.SHL w x y) := by
  rcases h with rfl | rfl | rfl | rfl
  · exact shlNat 8 (by decide) x y
  · exact shlNat 16 (by decide) x y
  · exact shlNat 32 (by decide) x y
  · exact shlNat 64 (by decide) x y

theorem shrComputes (h : MoveWidth w) (x : Runtime.Bits w) (y : BitVec 8) :
    Computes (Instructions.Operations.SHR w x y) := by
  rcases h with rfl | rfl | rfl | rfl
  · exact shrNat 8 (by decide) x y
  · exact shrNat 16 (by decide) x y
  · exact shrNat 32 (by decide) x y
  · exact shrNat 64 (by decide) x y

theorem sarComputes (h : MoveWidth w) (x : Runtime.Bits w) (y : BitVec 8) :
    Computes (Instructions.Operations.SAR w x y) := by
  rcases h with rfl | rfl | rfl | rfl
  · exact sarNat 8 (by decide) x y
  · exact sarNat 16 (by decide) x y
  · exact sarNat 32 (by decide) x y
  · exact sarNat 64 (by decide) x y

theorem regCases (r : BitVec 3) :
    r = 0#3 ∨ r = 1#3 ∨ r = 2#3 ∨ r = 3#3 ∨ r = 4#3 ∨ r = 5#3 ∨ r = 6#3 ∨ r = 7#3 := by
  revert r
  decide

theorem immRegCanonical {ip : Addr} (low : ip.toNat < 2^46) :
    Canonical (BitVec.add (BitVec.add ip 2#64) 1#64) := by
  change Canonical (ip + 2#64 + 1#64)
  rw [BitVec.add_assoc]
  exact Canonical.next low (k := 3) (by decide)

theorem immMemCanonical {ip next : Addr} (low : ip.toNat < 2^46)
    (adv : Prefix.Advanced (BitVec.add ip 2#64) next) : Canonical (BitVec.add next 1#64) := by
  obtain ⟨k,h,rfl⟩ := adv
  have hc := Canonical.next low (k := 2+k+1) (by omega)
  rw [BitVec.ofNat_add,BitVec.ofNat_add,← BitVec.add_assoc,← BitVec.add_assoc] at hc
  exact hc

variable [inst : Bindings] {i : Fin 16} {s : BusCpu} {n j k : Nat} {ip : Addr}
  {c : Instruction_Context} {keep esc : Bool} {ob : BitVec 8}
  {seg : Segment} {off addr : Addr}

theorem loadW (h : AccessState inst i s) (hs : SegmentOK seg off addr) (width : MoveWidth w)
    (clear : BusLockOff s) :
    (∃ e, DataFault e ∧ ∀ z, Prefix.Variant i s z →
      (Logical_Mem_Read seg off w .Memory_Read_Modify_Write .Normal_Alignment false).run z =
        (.error e,afterFetches z 1)) ∨
    (∃ x : Runtime.Bits w, ∀ z, Prefix.Variant i s z →
      (Logical_Mem_Read seg off w .Memory_Read_Modify_Write .Normal_Alignment false).run z =
        (.ok x,dataAccess z "load")) := by
  obtain ⟨m,wm,rfl⟩ := width.nat
  exact UserAccess.read h.hardware h.holes h.backed hs wm .Normal_Alignment
    .Memory_Read_Modify_Write (.inr rfl) false (fun _ => rfl) (fun _ => clear)

theorem storeW (h : AccessState inst i s) (hs : SegmentOK seg off addr) (width : MoveWidth w)
    (value : Runtime.Bits w) :
    (∃ e, DataFault e ∧ ∀ z, Prefix.Variant i s z →
      (Logical_Mem_Write (size := w) seg off value .Normal_Alignment false false
        .Memory_Type_Unknown false).run z = (.error e,afterFetches z 1)) ∨
    (∃ ops, Confined i ops ∧ ∀ z, Prefix.Variant i s z →
      (Logical_Mem_Write (size := w) seg off value .Normal_Alignment false false
        .Memory_Type_Unknown false).run z = (.ok (),afterStore z ops)) := by
  obtain ⟨m,wm,rfl⟩ := width.nat
  exact UserAccess.write h.hardware h.holes h.backed hs wm value
    .Normal_Alignment false false .Memory_Type_Unknown false

theorem regResult (op : Opcode i s esc c ip ob n j keep) (d : DecoderState inst i s)
    (k : Nat) (a : Addr) (can : Canonical a) {α : Type} (act : Prefix.SM α)
    (comp : Computes act) (write : α → Prefix.SM Unit) (only : ∀ v, GprOnly (write v))
    (run : ∀ z, Prefix.Variant i s z → (decoder esc ip c).run (afterFetches z n) =
      some ((act >>= write).run (atNext z k a))) : PathReplay i s := by
  obtain ⟨value,o,f,out⟩ := comp i (atNext s k a)
  obtain ⟨regs,wr⟩ := only value (updated (atNext s k a) o f)
  let u := {Regs.linear s a (f.store s.RFLAGS) with regs := regs}
  refine (op.memory d u (.status s.RFLAGS f) ⟨o,[],[]⟩
    (by intro p hp; cases hp) (.straight rfl can) ?_).path
  intro z v
  have mode : In64BitMode (updated (atNext z k a) o f) :=
    (d.mode.after v k).of_cs_lma_eq rfl rfl
  have gpr : (updated (atNext z k a) o f).GPR = (updated (atNext s k a) o f).GPR := by
    obtain ⟨_,_,_,_,rfl⟩ := v
    rfl
  rw [run z v,specM_bind_run _ _ (out _ (nextVariant v k a)),wr _ mode gpr]
  obtain ⟨_,_,_,_,rfl⟩ := v
  rfl

theorem memResult (op : Opcode i s esc c ip ob n j keep) (d : DecoderState inst i s)
    (k : Nat) (a : Addr) (can : Canonical a) (hs : SegmentOK seg off addr) (width : MoveWidth w)
    (act : Prefix.SM (Runtime.Bits w)) (comp : Computes act)
    (run : ∀ z, Prefix.Variant i s z → (decoder esc ip c).run (afterFetches z n) =
      some ((do
        let r ← act
        Logical_Mem_Write (size := w) seg off r .Normal_Alignment false false
          .Memory_Type_Unknown false).run (atLoad z k a))) : PathReplay i s := by
  obtain ⟨value,o,f,out⟩ := comp i (atLoad s k a)
  let u := Regs.linear s a (f.store s.RFLAGS)
  have base : AccessState inst i s := ⟨d.hardware,d.memory.holes,d.memory.slots i⟩
  have load : AccessState inst i (atLoad s k a) := ((base.after k).load).next a
  let t := updated (atLoad s k a) o f
  rcases storeW (accessUpdated load o f) hs width value with ⟨err,herr,fail⟩|⟨ops,hc,ok⟩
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

def Accepts (op : Opcode i s esc c ip ob n j keep) (k : Nat) (body : Prefix.SM Unit) : Prop :=
  op.RunsForm k body → PathReplay i s

variable {op : Opcode i s esc c ip ob n j keep}

theorem Accepts.read {α : Type} (d : DecoderState inst i s)
    (act : Prefix.SM α) (cont : α → Prefix.SM Unit) (h : Prefix.Reads i s k act)
    (rest : ∀ x l, Accepts op l (cont x)) : Accepts op k (act >>= cont) := by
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

theorem Accepts.afterRead {α : Type} (act : Prefix.SM α) (cont : α → Prefix.SM Unit)
    {x : α} {l : Nat} (run : ∀ z, Prefix.Variant i s z →
      act.run (afterFetches z k) = (.ok x,afterFetches z l))
    (rest : Accepts op l (cont x)) : Accepts op k (act >>= cont) := by
  intro form
  refine rest ?_
  intro z v
  rw [form z v,specM_bind_run _ _ (run z v)]

theorem Accepts.step {α : Type} (act : Prefix.SM α) (cont : α → Prefix.SM Unit)
    (x : α) (run : ∀ z : BusCpu, act.run z = (.ok x,z))
    (rest : Accepts op k (cont x)) : Accepts op k (act >>= cont) := by
  intro form
  refine rest ?_
  intro z v
  rw [form z v,specM_bind_run _ _ (run _)]

theorem Accepts.guard (d : DecoderState inst i s) (lock : Bool) (act : Prefix.SM Unit)
    (rest : Accepts op k act) :
    Accepts op k (do
      if lock then
        liftM Report_Invalid_Opcode
      act) := by
  intro form
  cases lock
  · exact rest form
  · refine op.locked d k ?_
    intro z v
    exact form z v

theorem Accepts.gpr (d : DecoderState inst i s) (r : BitVec 5) (width : MoveWidth w)
    (cont : Runtime.Bits w → Prefix.SM Unit) (rest : ∀ x l, Accepts op l (cont x)) :
    Accepts op k (Read_GPR r w >>= cont) := by
  have h : 0 ≤ w ∧ w ≤ 64 := by
    unfold MoveWidth at width
    omega
  exact Accepts.read d _ _ (.reg d.mode _ _ h.1 h.2) rest

theorem Accepts.byte (d : DecoderState inst i s) (r : BitVec 5) (rex : Bool)
    (cont : BitVec 8 → Prefix.SM Unit)
    (rest : Accepts op k (cont ((Operand.gpr8 r rex).read s))) :
    Accepts op k (Read_GPR8 r rex >>= cont) := by
  refine Accepts.afterRead _ _ (l := k) ?_ rest
  intro z v
  refine (readGPR8_run_gpr8 _ _ _ (d.mode.after v k)).trans ?_
  obtain ⟨_,_,_,_,rfl⟩ := v
  unfold Operand.gpr8
  split <;> rfl

theorem Accepts.cl (cont : BitVec 8 → Prefix.SM Unit)
    (rest : Accepts op k (cont (s.GPR[gprIndex 1].setWidth 8))) :
    Accepts op k (CL >>= cont) := by
  refine Accepts.afterRead _ _ (l := k) ?_ rest
  intro z v
  rw [cl_run,v.gpr]

theorem Accepts.add (a : Addr) (cont : Addr → Prefix.SM Unit)
    (rest : Accepts op k (cont (BitVec.add a 1#64))) :
    Accepts op k (liftM (Std.Bits.Add_int (n := 64) a 1) >>= cont) :=
  Accepts.step _ _ _ (fun _ => rfl) rest

theorem Accepts.relative (rip : Bool) (o next : Addr) (cont : Addr → Prefix.SM Unit)
    (rest : ∀ p, Accepts op k (cont p)) :
    Accepts op k (liftM (Handle_RIP_Relative_Address c.address_size rip o next) >>= cont) := by
  obtain ⟨p,rel⟩ := op.legacy.relative rip o next
  exact Accepts.step _ _ p (fun t => liftM_run_of_ok rel t) (rest p)

theorem Accepts.effective (d : DecoderState inst i s) (a : Addr) (mod : BitVec 2) (rm : BitVec 3)
    (hm : mod ≠ 3) (cont : Prefix.AddressResult → Prefix.SM Unit)
    (rest : ∀ o sg next rip rsp l, (sg = effSegment c s.DS ∨ sg = effSegment c s.SS) →
      Prefix.Advanced a next → Accepts op l (cont (o,sg,next,rip,rsp))) :
    Accepts op k (Effective_Address c.address_size c mod rm 1 a >>= cont) := by
  intro form
  obtain ⟨r,l,f,ok,run⟩ := d.address op.legacy k a mod rm 1 hm
  cases r with
  | error e =>
    refine op.fetchError d l (f e rfl) ?_
    intro z v
    rw [form z v,specM_bind_run_error _ _ (run z v)]
  | ok p =>
    obtain ⟨o,sg,next,rip,rsp⟩ := p
    obtain ⟨which,adv⟩ := ok o sg next rip rsp rfl
    refine rest o sg next rip rsp l which adv ?_
    intro z v
    rw [form z v,specM_bind_run _ _ (run z v)]

theorem Accepts.register (d : DecoderState inst i s) (a : Addr) (can : Canonical a)
    {α : Type} (act : Prefix.SM α) (comp : Computes act) (write : α → Prefix.SM Unit)
    (only : ∀ v, GprOnly (write v)) (body : Prefix.SM Unit)
    (finish : ∀ t, body.run t = (act >>= write).run {t with Next_IP := a}) :
    Accepts op k body := by
  intro form
  refine regResult op d k a can act comp write only ?_
  intro z v
  exact (form z v).trans (congrArg some (finish _))

theorem Accepts.memory (d : DecoderState inst i s) (extra : OperandState s)
    (a : Addr) (can : Canonical a) (hs : SegmentOK seg off addr) (width : MoveWidth w)
    (cont : Runtime.Bits w → Prefix.SM Unit) (act : Runtime.Bits w → Prefix.SM (Runtime.Bits w))
    (comp : ∀ x, Computes (act x))
    (finish : ∀ x t, (cont x).run t = (do
      let r ← act x
      Logical_Mem_Write (size := w) seg off r .Normal_Alignment false false
        .Memory_Type_Unknown false).run {t with Next_IP := a}) :
    Accepts op k (Logical_Mem_Read seg off w .Memory_Read_Modify_Write .Normal_Alignment false >>=
      cont) := by
  intro form
  have h : AccessState inst i s := ⟨d.hardware,d.memory.holes,d.memory.slots i⟩
  rcases loadW (h.after k) hs width extra.off with ⟨err,bad,fail⟩|⟨x,run⟩
  · let eff : MemEffect := ⟨(afterFetches (afterFetches s k) 1).oracle,[],[]⟩
    refine (op.memoryFault d (Regs.linear s s.Next_IP s.RFLAGS) (.refl _) eff
      (by intro p hp; cases hp) bad ?_).path
    intro z v
    rw [form z v,specM_bind_run_error _ _ (fail _ (variantAfter v k))]
    obtain ⟨_,_,_,_,rfl⟩ := v
    rfl
  · refine memResult op d k a can hs width (act x) (comp x) ?_
    intro z v
    rw [form z v,specM_bind_run _ _ (run _ (variantAfter v k)),finish]
    rfl

theorem formRM (op : Opcode i s esc c ip ob n j keep) (d : DecoderState inst i s)
    (body : Prefix.SM Unit) (dispatch : op.RunsForm j body)
    (fail : ∀ (z t : BusCpu) (e : Prefix.Error),
      (Mem_Fetch (BitVec.add ip 1#64) 8).run z = (.error e,t) → body.run z = (.error e,t))
    (cases : ∀ b : BitVec 8, ∃ a : Prefix.SM Unit, (∀ k, Accepts op k a) ∧
      ∀ z t : BusCpu, (Mem_Fetch (BitVec.add ip 1#64) 8).run z = (.ok b,t) →
        In64BitMode t → DecoderFeatures t → body.run z = a.run t) : PathReplay i s := by
  rcases op.modRM d body dispatch fail (fun b => (cases b).choose)
      (fun z t b => (cases b).choose_spec.2 z t) with done | ⟨b,k,form⟩
  · exact done
  · exact (cases b).choose_spec.1 k form

end Kernel.Proofs.Direct.UserInstr.GroupTwo
