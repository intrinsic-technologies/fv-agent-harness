import Kernel.Proofs.UserAccessMoves
import Kernel.Proofs.UserInstrOperandState
import Kernel.Proofs.PrepMsrUserInstrBitIndex
import X86Proofs.Step.Escape
import X86Proofs.Step.Decode.Legacy1OpcodeB0
import X86Proofs.Step.Decode.Legacy1OpcodeB1
import X86Proofs.Step.Decode.Legacy1OpcodeC0
import X86Proofs.Step.Decode.Legacy1OpcodeC1
import X86Proofs.Instructions.Cmpxchg.Operation
import X86Proofs.Instructions.Xadd.Operation

namespace Kernel.Proofs.Direct.UserInstr.Exchange
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec UserAccess BitForm
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option backward.isDefEq.lazyWhnfCore false
set_option pp.structureInstances false

variable {w : Int} {i : Fin 16} {s : BusCpu} {α : Type}

def post (z : BusCpu) (g : Runtime.Array 32 Addr) (F : Addr) : BusCpu :=
  {z with GPR := g, RFLAGS := F}

def Flagged (s : BusCpu) (b : Prefix.SM α) (x : α) (g : Runtime.Array 32 Addr)
    (f : StatusFlags) : Prop :=
  ∀ z : BusCpu, z.GPR = s.GPR → z.RFLAGS = s.RFLAGS →
    b.run z = (.ok x,post z g (f.store s.RFLAGS))

theorem Flagged.ofSet {b : Prefix.SM α} {x : α} {f : StatusFlags}
    (run : ∀ z : BusCpu, b.run z = (.ok x,setFlags z f)) : Flagged s b x s.GPR f := by
  intro z hg hr
  rw [run z,← hg,← hr]
  rfl

abbrev acc (s : BusCpu) (w : Int) : Runtime.Bits w := s.GPR[gprIndex 0].setWidth w.toNat

theorem xaddRun (width : MoveWidth w) (x y : Runtime.Bits w) (z : BusCpu) :
    (Instructions.Operations.XADD w x y).run z =
      (.ok ((xaddSpec x y).1,(xaddSpec x y).2.1),setFlags z (xaddSpec x y).2.2) := by
  rcases width with rfl|rfl|rfl|rfl
  · exact xadd_operation z 8 (.inl rfl) x y
  · exact xadd_operation z 16 (.inr (.inl rfl)) x y
  · exact xadd_operation z 32 (.inr (.inr (.inl rfl))) x y
  · exact xadd_operation z 64 (.inr (.inr (.inr rfl))) x y

theorem xaddFlagged (width : MoveWidth w) (x y : Runtime.Bits w) :
    Flagged s (Instructions.Operations.XADD w x y) ((xaddSpec x y).1,(xaddSpec x y).2.1)
      s.GPR (xaddSpec x y).2.2 :=
  Flagged.ofSet (xaddRun width x y)

theorem cmpxchgEq (width : MoveWidth w) (d src : Runtime.Bits w) (mem : Bool)
    (h : acc s w = d) :
    Flagged s (Instructions.Operations.CMPXCHG w d src mem) (src,true) s.GPR
      (cmpSpec (acc s w) d) := by
  intro z hg hr
  have hacc : z.GPR[gprIndex 0].setWidth w.toNat = acc s w := by
    show z.GPR[gprIndex 0].setWidth w.toNat = s.GPR[gprIndex 0].setWidth w.toNat
    rw [hg]
  rcases width with rfl|rfl|rfl|rfl
  all_goals
    refine (cmpxchg_operation_eq z _ (by decide) _ d src mem hacc h).trans ?_
    rw [← hg,← hr]
    rfl

theorem cmpxchgNe (width : MoveWidth w) (d src : Runtime.Bits w) (mem : Bool)
    (h : ¬ acc s w = d) :
    Flagged s (Instructions.Operations.CMPXCHG w d src mem) (d,mem)
      (Vector.set s.GPR (gprIndex 0) (mergeGPR w.toNat d s.GPR[gprIndex 0]))
      (cmpSpec (acc s w) d) := by
  intro z hg hr
  have hacc : z.GPR[gprIndex 0].setWidth w.toNat = acc s w := by
    show z.GPR[gprIndex 0].setWidth w.toNat = s.GPR[gprIndex 0].setWidth w.toNat
    rw [hg]
  rcases width with rfl|rfl|rfl|rfl
  all_goals
    refine (cmpxchg_operation_ne z _ (by decide) _ d src mem hacc h).trans ?_
    rw [← hg,← hr]
    rfl

variable [inst : Bindings] {n j k : Nat} {ip : Addr} {c : Instruction_Context} {keep : Bool}
  {byte : BitVec 8} {op : Opcode i s true c ip byte n j keep} {seg : Segment} {off addr : Addr}

omit inst in
theorem readsByte (m : Prefix.Mode s) (r : BitVec 5) (rex : Bool) :
    Prefix.Reads i s k (Read_GPR8 r rex) := by
  refine ⟨.ok ((Operand.gpr8 r rex).read s),k,(fun _ eq => by cases eq),?_⟩
  intro z v
  rw [readGPR8_run_gpr8 _ _ _ (m.after v k)]
  obtain ⟨_,_,_,_,rfl⟩ := v
  unfold Operand.gpr8
  split <;> rfl

theorem Accepts.reg8 (d : DecoderState inst i s) (r : BitVec 5) (rex : Bool)
    (cont : BitVec 8 → Prefix.SM Unit) (rest : ∀ x l, Accepts op l (cont x)) :
    Accepts op k (Read_GPR8 r rex >>= cont) :=
  Accepts.read d _ _ (readsByte d.mode r rex) rest

theorem regFinish (d : DecoderState inst i s) (k : Nat) (a : Addr) (can : Canonical a)
    {b : Prefix.SM α} {cont : α → Prefix.SM Unit} {x : α} {g : Runtime.Array 32 Addr}
    {f : StatusFlags} (step : Flagged s b x g f) (rest : GprOnly (cont x)) :
    Accepts op k (modify ({ · with Next_IP := a }) >>= fun _ => b >>= cont) := by
  intro form
  obtain ⟨regs,run⟩ := rest (post s g (f.store s.RFLAGS))
  refine (op.memory d {Regs.linear s a (f.store s.RFLAGS) with regs := regs} (.status _ _)
    ⟨(afterFetches s k).oracle,[],[]⟩ (by intro p hp; cases hp) (.straight rfl can) ?_).path
  intro z v
  have flags : ({afterFetches z k with Next_IP := a} : BusCpu).RFLAGS = s.RFLAGS := by
    obtain ⟨_,_,_,_,rfl⟩ := v
    rfl
  have mode : In64BitMode (post {afterFetches z k with Next_IP := a} g (f.store s.RFLAGS)) :=
    (d.mode.after v k).of_cs_lma_eq rfl rfl
  rw [form z v,finishNext,
    specM_bind_run _ _ (step {afterFetches z k with Next_IP := a} (v.gpr k) flags),
    run (post {afterFetches z k with Next_IP := a} g (f.store s.RFLAGS)) mode rfl]
  obtain ⟨_,_,_,_,rfl⟩ := v
  rfl

def Loaded (_op : Opcode i s true c ip byte n j keep) (k : Nat) (a : Addr)
    (tail : Prefix.SM Unit) : Prop :=
  (∀ z, Prefix.Variant i s z → (decoder true ip c).run (afterFetches z n) =
    some (tail.run {dataAccess (afterFetches z k) "load" with Next_IP := a})) → PathReplay i s

theorem Accepts.rmw (d : DecoderState inst i s) (extra : OperandState s) (a : Addr)
    (hs : SegmentOK seg off addr) (width : MoveWidth w) (lock : Bool)
    (tail : Runtime.Bits w → Prefix.SM Unit) (rest : ∀ x, Loaded op k a (tail x)) :
    Accepts op k (Logical_Mem_Read seg off w .Memory_Read_Modify_Write .Normal_Alignment lock >>=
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
    {b : Prefix.SM α} {cont : α → Prefix.SM Unit} {x : α} {g : Runtime.Array 32 Addr}
    {f : StatusFlags} (step : Flagged s b x g f) (hs : SegmentOK seg off addr)
    (width : MoveWidth w) (value : Runtime.Bits w) (lock : Bool) {after : Prefix.SM Unit}
    (shape : ∀ t, (cont x).run t = (Logical_Mem_Write (size := w) seg off value
      .Normal_Alignment lock false .Memory_Type_Unknown false >>= fun _ => after).run t)
    (rest : GprOnly after) :
    Loaded op k a (b >>= cont) := by
  intro form
  let F := f.store s.RFLAGS
  let t0 : BusCpu := post {dataAccess (afterFetches s k) "load" with Next_IP := a} g F
  have load : AccessState inst i {dataAccess (afterFetches s k) "load" with Next_IP := a} :=
    (((moveAccess d).after k).load).next a
  have acc : AccessState inst i t0 :=
    (accessUpdated load (dataAccess (afterFetches s k) "load").oracle f).transfer rfl rfl
  have vary (z : BusCpu) (v : Prefix.Variant i s z) :
      Prefix.Variant i t0 (post {dataAccess (afterFetches z k) "load" with Next_IP := a} g F) :=
    variantMap (loadVariant v k a) (fun t => post t g F) rfl (fun _ _ _ => rfl)
  have flags (z : BusCpu) (v : Prefix.Variant i s z) :
      ({dataAccess (afterFetches z k) "load" with Next_IP := a} : BusCpu).RFLAGS = s.RFLAGS := by
    obtain ⟨_,_,_,_,rfl⟩ := v
    rfl
  obtain ⟨m,wm,rfl⟩ := width.nat
  rcases UserAccess.write acc.hardware acc.holes acc.backed hs wm value .Normal_Alignment lock
      false .Memory_Type_Unknown false with ⟨e,err,fail⟩ | ⟨ops,hc,ok⟩
  · refine (op.memoryFault d {Regs.linear s a F with regs := g} (.status _ _)
      ⟨(afterFetches t0 1).oracle,["load"],[]⟩ (by intro p hp; cases hp) err ?_).path
    intro z v
    rw [form z v,
      specM_bind_run _ _ (step {dataAccess (afterFetches z k) "load" with Next_IP := a}
        (v.gpr k) (flags z v)),
      shape,specM_bind_run_error _ _ (fail _ (vary z v))]
    obtain ⟨_,_,_,_,rfl⟩ := v
    rfl
  · obtain ⟨regs,run⟩ := rest (afterStore t0 ops)
    refine (op.memory d {Regs.linear s a F with regs := regs} (.status _ _)
      ⟨(afterStore t0 ops).oracle,["store","load"],ops⟩ hc (.straight rfl can) ?_).path
    intro z v
    have mode : In64BitMode
        (afterStore (post {dataAccess (afterFetches z k) "load" with Next_IP := a} g F) ops) :=
      (d.mode.after v k).of_cs_lma_eq rfl rfl
    rw [form z v,
      specM_bind_run _ _ (step {dataAccess (afterFetches z k) "load" with Next_IP := a}
        (v.gpr k) (flags z v)),
      shape,specM_bind_run _ _ (ok _ (vary z v)),
      run (afterStore (post {dataAccess (afterFetches z k) "load" with Next_IP := a} g F) ops)
        mode rfl]
    obtain ⟨_,_,_,_,rfl⟩ := v
    rfl

end Kernel.Proofs.Direct.UserInstr.Exchange
