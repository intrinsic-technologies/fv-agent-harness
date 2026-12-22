import Kernel.Proofs.UserInstrControlMemoryMask
import X86Proofs.Step.Decode.Legacy1OpcodeC7
import X86Proofs.Instructions.Cmpxchg8b.Operation
import X86Proofs.Instructions.Cmpxchg16b.Operation

namespace Kernel.Proofs.Direct.UserInstr.FxMove
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open Kernel.Proofs.Direct.UserAccess (SegmentOK Confined AccessState)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option pp.structureInstances false
set_option backward.isDefEq.lazyWhnfCore false

variable [inst : Bindings] {i : Fin 16} {s z t : BusCpu} {ip : Addr} {c : Instruction_Context}
  {n j k : Nat} {x b : BitVec 8} {keep : Bool}

theorem cmFeature16 (d : DecoderState inst i s) (k : Nat) :
    ∃ f : Bool, ∀ z, Prefix.Variant i s z →
      CPUID_CMPXCHG16B.run (afterFetches z k) = (.ok f,afterFetches z k) := by
  obtain ⟨f,r⟩ := d.hardware.machine.env.features s CPUID_CMPXCHG16B_Encoding
  refine ⟨f,fun z v => ?_⟩
  unfold CPUID_CMPXCHG16B
  exact readCPUIDFeature_run (reportsCPUFeature_of_sameControls (v.same k) r)

section exchange
variable {op : Opcode i s true c ip x n j keep}

theorem cmExchange (d : DecoderState inst i s) (extra : OperandState s) {seg : Segment}
    {a pa : Addr} (hs : SegmentOK seg a pa) {N : Nat} (w : UserAccess.Width N)
    (align : Memory_Alignment_Type) (lock : Bool) (next : Addr) (canon : Canonical next)
    (oper : BitVec N → Fx.Action (BitVec N))
    (ocomp : ∀ m, ∃ res G fl, ∀ t : BusCpu, t.GPR = s.GPR → t.RFLAGS = s.RFLAGS →
      (oper m).run t = (.ok res,setFlags {t with GPR := G} fl)) :
    Selected op k (do
      let src ← Logical_Mem_Read seg a N .Memory_Read_Modify_Write align lock
      modify ({ · with Next_IP := next })
      let result ← oper src
      Logical_Mem_Write (size := N) seg a result align lock false .Memory_Type_Unknown false) := by
  intro decode
  have acc : AccessState inst i s := ⟨d.hardware,d.memory.holes,d.memory.slots i⟩
  have h := acc.after k
  rcases UserAccess.read h.hardware h.holes h.backed hs w align .Memory_Read_Modify_Write
      (.inr rfl) lock (fun _ => rfl) (fun _ => extra.off) with ⟨e,err,bad⟩ | ⟨v,rd⟩
  · let u := Regs.linear s s.Next_IP s.RFLAGS
    let eff : MemEffect := ⟨(afterFetches (afterFetches s k) 1).oracle,[],[]⟩
    refine (op.memoryFault d u (.refl _) eff (by intro _ hx; cases hx) err ?_).path
    intro z vz
    rw [decode z vz]
    apply congrArg some
    refine (specM_bind_run_error _ _ (bad _ (UserAccess.variantAfter vz k))).trans ?_
    obtain ⟨_,_,_,_,rfl⟩ := vz
    rfl
  obtain ⟨res,G,fl,orun⟩ := ocomp v
  let F : BusCpu → BusCpu := fun t =>
    setFlags {{dataAccess (afterFetches t k) "load" with Next_IP := next} with GPR := G} fl
  have h2 : AccessState inst i (F s) :=
    acc.transfer (by simp only [F,fixedPart,setFlags,beforeFetch,resetStepFields,
      clearStatusFlags_store] <;> rfl) rfl
  have vF : ∀ z, Prefix.Variant i s z → Prefix.Variant i (F s) (F z) := fun z vz =>
    UserAccess.variantMap (UserAccess.variantNext (UserAccess.variantLoad
      (UserAccess.variantAfter vz k)) next) (fun t => setFlags {t with GPR := G} fl) rfl
      (fun _ _ _ => rfl)
  have mid : ∀ z, Prefix.Variant i s z → (do
      let src ← Logical_Mem_Read seg a N .Memory_Read_Modify_Write align lock
      modify ({ · with Next_IP := next })
      let result ← oper src
      Logical_Mem_Write (size := N) seg a result align lock false .Memory_Type_Unknown false :
        Fx.Action Unit).run (afterFetches z k) =
      (Logical_Mem_Write (size := N) seg a res align lock false .Memory_Type_Unknown false).run
        (F z) := by
    intro z vz
    refine (specM_bind_run _ _ (rd _ (UserAccess.variantAfter vz k))).trans ?_
    refine (specM_bind_run (modify ({ · with Next_IP := next })) _
      (s := dataAccess (afterFetches z k) "load") (value := ())
      (t := {dataAccess (afterFetches z k) "load" with Next_IP := next}) rfl).trans ?_
    have hg : (afterFetches z k).GPR = s.GPR := vz.gpr k
    have hf : (afterFetches z k).RFLAGS = s.RFLAGS := by
      obtain ⟨_,_,_,_,rfl⟩ := vz
      rfl
    exact specM_bind_run _ _ (orun _ hg hf)
  rcases UserAccess.write h2.hardware h2.holes h2.backed hs w res align lock false
      .Memory_Type_Unknown false with ⟨e2,err2,bad2⟩ | ⟨ops,hc,ok⟩
  · let tf := afterFetches (F s) 1
    refine Fx.fault_replay op d.ready tf ⟨tf.oracle,["load"],[]⟩ false
      (SafeFlags.status _ _) id (by intro _ hx; cases hx) (dataStop err2) ?_
    intro z vz
    rw [decode z vz]
    apply congrArg some
    rw [mid z vz,bad2 _ (vF z vz)]
    obtain ⟨_,_,_,_,rfl⟩ := vz
    rfl
  · let tf := UserAccess.afterStore (F s) ops
    refine Fx.success_replay op d tf ⟨tf.oracle,["store","load"],ops⟩ (SafeFlags.status _ _) id
      hc canon ?_
    intro z vz
    rw [decode z vz]
    apply congrArg some
    rw [mid z vz,ok _ (vF z vz)]
    obtain ⟨_,_,_,_,rfl⟩ := vz
    rfl

end exchange

omit inst in
theorem cmOper8 (s : BusCpu) (m : BitVec 64) :
    ∃ res G fl, ∀ t : BusCpu, t.GPR = s.GPR → t.RFLAGS = s.RFLAGS →
      (Instructions.Operations.CMPXCHG8B m : Fx.Action (BitVec 64)).run t =
        (.ok res,setFlags {t with GPR := G} fl) := by
  by_cases hc : concat32 s.GPR[gprIndex 2] s.GPR[gprIndex 0] = m
  · refine ⟨concat32 s.GPR[gprIndex 1] s.GPR[gprIndex 3],s.GPR,
      { StatusFlags.ofRFLAGS s.RFLAGS with ZF := true },fun t hg hf => ?_⟩
    rw [← hf, ← hg]
    exact cmpxchg8b_operation_eq t m (by rw [hg]; exact hc)
  · refine ⟨m,Vector.set (Vector.set s.GPR (gprIndex 2) ((m.extractLsb' 32 32).setWidth 64))
      (gprIndex 0) ((m.setWidth 32).setWidth 64),
      { StatusFlags.ofRFLAGS s.RFLAGS with ZF := false },fun t hg hf => ?_⟩
    rw [cmpxchg8b_operation_ne t m (by rw [hg]; exact hc),hg,hf]

omit inst in
theorem cmOper16 (s : BusCpu) (m : BitVec 128) :
    ∃ res G fl, ∀ t : BusCpu, t.GPR = s.GPR → t.RFLAGS = s.RFLAGS →
      (Instructions.Operations.CMPXCHG16B m : Fx.Action (BitVec 128)).run t =
        (.ok res,setFlags {t with GPR := G} fl) := by
  by_cases hc : s.GPR[gprIndex 2] ++ s.GPR[gprIndex 0] = m
  · refine ⟨s.GPR[gprIndex 1] ++ s.GPR[gprIndex 3],s.GPR,
      { StatusFlags.ofRFLAGS s.RFLAGS with ZF := true },fun t hg hf => ?_⟩
    rw [← hf, ← hg]
    exact cmpxchg16b_operation_eq t m (by rw [hg]; exact hc)
  · refine ⟨m,Vector.set (Vector.set s.GPR (gprIndex 2) (m.extractLsb' 64 64))
      (gprIndex 0) (m.setWidth 64),
      { StatusFlags.ofRFLAGS s.RFLAGS with ZF := false },fun t hg hf => ?_⟩
    rw [cmpxchg16b_operation_ne t m (by rw [hg]; exact hc),hg,hf]

set_option hygiene false in
local macro "cm_form" form:ident oper:ident size:num : tactic => `(tactic| (
  unfold $form
  refine Selected.address d hm (fun _ _ next _ _ _ canon which => ?_)
  refine Selected.relative d extra which (fun _ _ hs => ?_)
  apply Selected.branch d
  exact cmExchange d extra hs (N := $size) (by unfold UserAccess.Width; decide) _ _ next canon
    _ fun m => $oper s m))

theorem cmCmpxchg8b (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (m : BitVec 2) (rm : BitVec 3) (hm : m ≠ 3) :
    Selected op k (Instructions.CMPXCHG8B_MEMq_1 (BitVec.add ip 2#64) c m rm) := by
  cm_form Instructions.CMPXCHG8B_MEMq_1 cmOper8 64

theorem cmCmpxchg8bLock (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (m : BitVec 2) (rm : BitVec 3) (hm : m ≠ 3) :
    Selected op k (Instructions.CMPXCHG8B_LOCK_MEMq_1 (BitVec.add ip 2#64) c m rm) := by
  cm_form Instructions.CMPXCHG8B_LOCK_MEMq_1 cmOper8 64

theorem cmCmpxchg16b (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (m : BitVec 2) (rm : BitVec 3) (hm : m ≠ 3) :
    Selected op k (Instructions.CMPXCHG16B_MEMdq (BitVec.add ip 2#64) c m rm) := by
  cm_form Instructions.CMPXCHG16B_MEMdq cmOper16 128

theorem cmCmpxchg16bLock (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (m : BitVec 2) (rm : BitVec 3) (hm : m ≠ 3) :
    Selected op k (Instructions.CMPXCHG16B_LOCK_MEMdq (BitVec.add ip 2#64) c m rm) := by
  cm_form Instructions.CMPXCHG16B_LOCK_MEMdq cmOper16 128

omit inst in
theorem cmSelectC7 (c : Instruction_Context) (b : BitVec 8) (f : Bool) :
    (Select_Legacy_1_Opcode_C7 c true f b = .ok 1 ∧ b.extractLsb' 6 2 ≠ 3#2) ∨
    (Select_Legacy_1_Opcode_C7 c true f b = .ok 2 ∧ b.extractLsb' 6 2 ≠ 3#2) ∨
    (Select_Legacy_1_Opcode_C7 c true f b = .ok 3 ∧ b.extractLsb' 6 2 ≠ 3#2) ∨
    (Select_Legacy_1_Opcode_C7 c true f b = .ok 4 ∧ b.extractLsb' 6 2 ≠ 3#2) ∨
    Select_Legacy_1_Opcode_C7 c true f b = .ok (-1) ∨
    Select_Legacy_1_Opcode_C7 c true f b = .ok (-3) ∨
    Select_Legacy_1_Opcode_C7 c true f b = .ok 0 := by
  by_cases md : b.extractLsb' 6 2 = 3#2 <;> by_cases rg : b.extractLsb' 3 3 = 1#3 <;>
    cases lock : c.lock_prefix_present <;> rcases vmBit c.rex_w with hw | hw <;> cases f <;>
    simp [Select_Legacy_1_Opcode_C7,x86_runtime,pure,Except.pure,md,rg,lock,hw,
      HAnd.hAnd,AndOp.and,strictAnd]

theorem cmModC7 (op : Opcode i s true c ip 0xc7 n j keep) (d : DecoderState inst i s) :
    PathReplay i s ∨ ∃ b k, Fx.ModByte i s ip j k b := by
  obtain ⟨r,k,fault,read⟩ := d.bytes.fetch (n := j) (BitVec.add ip 1#64)
  cases r with
  | ok b => exact .inr ⟨b,k,read⟩
  | error e =>
    obtain ⟨info,rfl,vec⟩ := fault e rfl
    refine .inl (FullReplay.path (.fault d.ready k info (vec.imp_right Or.inl) ?_))
    intro z v
    apply op.error v
    change (Decode_Legacy_1 ip c).run _ = _
    rw [decodeLegacy1_run_of_opcodeC7 _ _ _ _ op.legacy.1.1.2.1 (d.mode.after v j) (op.read z v)]
    apply congrArg some
    unfold Decode_Legacy_1_Opcode_C7
    refine (specM_bind_run (liftM (Std.Bits.Add_int (n := 64) ip 1)) _
      (s := afterFetches z j) rfl).trans ?_
    exact specM_bind_run_error _ _ (read z v)

omit inst in
private theorem gpStops {α β : Type} {m : Nat} {msg : String} (code : BitVec 32)
    (rest : α → Prefix.SM β) :
    Prefix.Stops i s m msg (liftM (Report_General_Protection_Exception code) >>= rest) :=
  ⟨.raised (.Exception_Info ⟨GP_Exception,0,code⟩),m,.inl ⟨_,rfl,.inl rfl⟩,fun _ _ => rfl⟩

set_option hygiene false in
local macro "gp_start" : tactic => `(tactic| (
  refine stops op d (msg := "unimplemented feature: unselected instruction form")
    (by decide +kernel) ?_
  have mem := d.bytes
  simp -zeta only [Int.reduceNeg,Int.reduceBEq,Bool.false_eq_true,↓reduceIte]
  show Prefix.Stops i s k _ _
  head_let))

set_option hygiene false in
local macro "gp_tail" : tactic => `(tactic| (
  clear_value jp
  refine Prefix.Stops.bind _ _ (Prefix.ReadsUd.lift _ _ rfl) fun _ _ => ?_
  refine Prefix.Stops.bind _ _ (Prefix.Bytes.afterModRM mem _ _ _ 0 (by decide)) fun _ _ => ?_
  refine Prefix.Stops.bind _ _
    (by first | exact Prefix.ReadsUd.lift _ _ rfl | exact Prefix.ReadsUd.pure _) fun _ _ => ?_
  exact gpStops _ _))

theorem cmLast (op : Opcode i s true c ip 0xc7 n j keep) (d : DecoderState inst i s)
    (b : BitVec 8) :
    Selected op k (do
      Fault_Legacy_1_Opcode_C7_CPUID_1 ip c b
      Fault_Legacy_1_Opcode_C7_CPUID_2 ip c b
      Unimplemented_Feature "unselected instruction form" false true) := by
  refine stops op d (msg := "unimplemented feature: unselected instruction form")
    (by decide +kernel) ?_
  have env := d.hardware.machine.env
  have mode := d.mode
  have mem := d.bytes
  have f1 (j : Nat) : Prefix.ReadsUd i s j (Fault_Legacy_1_Opcode_C7_CPUID_1 ip c b) := by
    unfold Fault_Legacy_1_Opcode_C7_CPUID_1
    reads_ud
  have f2 (j : Nat) : Prefix.ReadsUd i s j (Fault_Legacy_1_Opcode_C7_CPUID_2 ip c b) := by
    unfold Fault_Legacy_1_Opcode_C7_CPUID_2
    reads_ud
  exact Prefix.Stops.bind _ _ (f1 _) fun _ _ => Prefix.Stops.bind _ _ (f2 _) fun _ _ =>
    Prefix.Stops.report _ fun _ => rfl

theorem cmMoveC7 (op : Opcode i s true c ip 0xc7 n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (read : Fx.ModByte i s ip j k b) : PathReplay i s := by
  obtain ⟨f,cp⟩ := cmFeature16 d k
  refine Selected.dispatch (op := op) (fun z v =>
    decodeLegacy1_run_of_opcodeC7 _ _ _ _ op.legacy.1.1.2.1 (d.mode.after v j) (op.read z v)) ?_
  unfold Decode_Legacy_1_Opcode_C7
  apply Selected.add 1
  apply Selected.modRM read
  apply Selected.mode d
  apply Selected.step f cp
  rcases cmSelectC7 c b f with ⟨sel,md⟩ | ⟨sel,md⟩ | ⟨sel,md⟩ | ⟨sel,md⟩ | sel | sel | sel
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (cmCmpxchg16b op d extra _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (cmCmpxchg8b op d extra _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (cmCmpxchg16bLock op d extra _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (cmCmpxchg8bLock op d extra _ _ md)
  · apply Selected.lift sel
    gp_start
    gp_tail
  · apply Selected.lift sel
    gp_start
    dsimp -zeta only [jp]
    clear jp
    show Prefix.Stops i s k _ _
    head_let
    gp_tail
  · apply Selected.lift sel
    repeat (first | apply Selected.mode d | apply Selected.branch d)
    exact cmLast op d b

end Kernel.Proofs.Direct.UserInstr.FxMove

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
set_option autoImplicit false

theorem Opcode.groupExchange [inst : Bindings] {s : BusCpu} {i : Fin 16}
    {c : Instruction_Context} {ip : Addr} {x : BitVec 8} {n j : Nat} {keep : Bool}
    (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (extra : OperandState s)
    (hit : x ∈ [0xc7]) : PathReplay i s := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  subst hit
  rcases FxMove.cmModC7 op d with done | ⟨b,k,read⟩
  · exact done
  · exact FxMove.cmMoveC7 op d extra read

end Kernel.Proofs.Direct.UserInstr
