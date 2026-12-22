import Kernel.Proofs.UserInstrFamilies
import Kernel.Proofs.UserAccessEnterDecode
import Kernel.Proofs.UserAccessWritable
import Kernel.Proofs.UserInstrVectorMoveDecode
import X86Proofs.Step.Decode.Legacy1OpcodeF7
import X86Proofs.Instructions.Maskmovq.Operation

namespace Kernel.Proofs.Direct.UserInstr.FxMove
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open Kernel.Proofs.Direct.UserAccess (SegmentOK Confined)
open Kernel.Proofs.Direct.UserAccess.Enter (Pass)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option pp.structureInstances false
set_option backward.isDefEq.lazyWhnfCore false

variable [inst : Bindings] {i : Fin 16} {s z t : BusCpu} {ip : Addr} {c : Instruction_Context}
  {n j k : Nat} {x b : BitVec 8} {keep : Bool}

section pass
variable {seg : Segment} {off a : Addr}

theorem cmWrite8 (h : UserAccess.Enter.Ready inst i t) (hs : SegmentOK seg off a) (v : BitVec 8) :
    Pass i t (Logical_Mem_Write (size := 8) seg off v .Normal_Alignment false false
      .Memory_Type_Unknown true) := by
  rcases UserAccess.write h.hardware h.holes h.backed hs (n := 8)
      (by unfold UserAccess.Width; decide) v .Normal_Alignment false false
      .Memory_Type_Unknown true with ⟨e,err,fail⟩ | ⟨ops,hc,ok⟩
  · refine ⟨.error e,⟨oracleSkip t.oracle 464,[],[]⟩,by simp [Confined],
      (fun _ eq => by cases eq; exact err),fun z hz => (fail z hz).trans ?_⟩
    obtain ⟨_,_,_,_,rfl⟩ := hz
    rfl
  · refine ⟨.ok (),⟨oracleSkip t.oracle 464,["store"],ops⟩,hc,(fun _ eq => by cases eq),
      fun z hz => (ok z hz).trans ?_⟩
    obtain ⟨_,_,_,_,rfl⟩ := hz
    rfl

theorem cmWritable (h : UserAccess.Enter.Ready inst i t) (hs : SegmentOK seg off a) :
    Pass i t (Check_Logical_Address_Is_Writable seg off 64 .Normal_Alignment) := by
  obtain ⟨r,err,run⟩ := UserAccess.writable h.hardware h.holes h.backed hs (n := 64)
    (by unfold UserAccess.Width; decide) .Normal_Alignment
  refine ⟨r,⟨oracleSkip t.oracle 464,[],[]⟩,by simp [Confined],err,fun z hz => (run z hz).trans ?_⟩
  obtain ⟨_,_,_,_,rfl⟩ := hz
  rfl

theorem cmLoop (h : UserAccess.Enter.Ready inst i t) (xs : List Int)
    (body : Int → PUnit → Prefix.SM (ForInStep PUnit))
    (step : ∀ x ∈ xs, ∀ u, UserAccess.Enter.Ready inst i u → Pass i u (body x PUnit.unit)) :
    Pass i t (forIn xs PUnit.unit body) := by
  induction xs generalizing t with
  | nil => exact .pure _
  | cons x xs ih =>
    rw [List.forIn_cons]
    refine Pass.bind h (step x (List.mem_cons_self ..) t h) ?_
    intro p u hu
    cases p with
    | done _ => exact .pure _
    | yield _ => exact ih hu fun y hy => step y (List.mem_cons_of_mem _ hy)

omit inst in
theorem cmZero (asz : Int) (hasz : asz = 32 ∨ asz = 64) (r : BitVec 64) :
    ∃ v, ∀ u : BusCpu, (Std.Bits.Zero_Extend (source_size := asz)
      (Runtime.BitSlice.get r 0 asz) 64 : Prefix.SM (Runtime.Bits 64)).run u = (.ok v,u) := by
  rcases hasz with rfl | rfl
  · exact ⟨_,fun u => zeroExtend32_run _ u⟩
  · exact ⟨_,fun u => zeroExtend64_run _ u⟩

omit inst in
theorem cmRange {x : Int} {m : Nat} (hx : x ∈ Runtime.intRange 0 ((m : Int) - 1)) :
    0 ≤ x ∧ x < m := by
  unfold Runtime.intRange at hx
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hx
  have := List.mem_range.mp hk
  omega

theorem cmByte {N : Nat} (R : Int) (u : BusCpu) (hu : UserAccess.Enter.Ready inst i u) (seg : Segment)
    (segOK : ∀ off, ∃ a, SegmentOK seg off a) (ea : Addr) (src mask : BitVec N)
    (x : Int) (hi : x * 8 ≤ R - 8) :
    Pass i u (do
      Runtime.assert (decide (x * 8 ≤ R - 8))
      let data_byte ← pure (Runtime.sliceElement src 8 x)
      Runtime.assert (decide (x * 8 ≤ R - 8))
      let mask_byte ← pure (Runtime.sliceElement mask 8 x)
      let m := Runtime.BitSlice.get mask_byte (8 - 1) 1
      if (m == 1) = true then do
        let a ← liftM (Std.Bits.Add_int (n := 64) ea x)
        let _ ← Logical_Mem_Write (size := 8) seg a data_byte .Normal_Alignment false false
          .Memory_Type_Unknown true
        pure (ForInStep.yield PUnit.unit)
      else pure (ForInStep.yield PUnit.unit) : Prefix.SM (ForInStep PUnit)) := by
  have run (z : BusCpu) :
      (Runtime.assert (decide (x * 8 ≤ R - 8)) : Prefix.SM Unit).run z = (.ok (),z) := by
    rw [assert_of_true (decide_eq_true hi)]
    rfl
  refine Pass.step () (fun z _ => run z) ?_
  refine Pass.step _ (fun z _ => rfl) ?_
  refine Pass.step () (fun z _ => run z) ?_
  refine Pass.step _ (fun z _ => rfl) ?_
  dsimp only
  split
  · refine Pass.step _ (fun z _ => liftM_run_of_ok rfl z) ?_
    obtain ⟨a,hs⟩ := segOK (BitVec.add ea (BitVec.ofInt 64 x))
    exact Pass.bind hu (cmWrite8 hu hs _) fun _ _ _ => .pure _
  · exact .pure _

theorem cmMaskmovq (h : UserAccess.Enter.Ready inst i t) (hm64 : c.is_mode64 = true)
    (hasz : c.address_size = 32 ∨ c.address_size = 64)
    (segOK : ∀ off, ∃ a, SegmentOK (effSegment c t.DS) off a) (src mask : BitVec 64) :
    Pass i t (Instructions.Operations.MASKMOVQ c.address_size c src mask) := by
  have ha : (Runtime.assert ((c.address_size == 16 || c.address_size == 32) ||
      c.address_size == 64) : Prefix.SM Unit) = pure () :=
    assert_of_true (by rcases hasz with e | e <;> rw [e] <;> rfl)
  unfold Instructions.Operations.MASKMOVQ
  refine Pass.step () (fun z _ => by rw [ha]; rfl) ?_
  refine Pass.step _ (fun z _ => UserAccess.divide 64 z) ?_
  refine Pass.get ?_ (by rintro _ ⟨_,_,_,_,rfl⟩; rfl)
  refine Pass.step _ (fun z _ => liftM_run_of_ok (getEffectiveSegment_run_eff c _ hm64) z) ?_
  refine Pass.step (rdi.read t) (fun z hz => by
    rw [rdi_run]
    obtain ⟨_,_,_,_,rfl⟩ := hz
    rfl) ?_
  obtain ⟨ea,hea⟩ := cmZero _ hasz (rdi.read t)
  refine Pass.step ea (fun z _ => hea z) ?_
  obtain ⟨a,hs⟩ := segOK ea
  refine Pass.bind h (cmWritable h hs) fun _ u hu => ?_
  refine Pass.bind hu (cmLoop hu _ _ fun y hy u' hu' => ?_) fun _ _ _ => .pure _
  obtain ⟨_,hi⟩ := cmRange hy
  exact cmByte 64 u' hu' _ segOK ea src mask y (by omega)

theorem cmMaskmovdqu (h : UserAccess.Enter.Ready inst i t) (hm64 : c.is_mode64 = true)
    (hasz : c.address_size = 32 ∨ c.address_size = 64)
    (segOK : ∀ off, ∃ a, SegmentOK (effSegment c t.DS) off a) (src mask : BitVec 128) :
    Pass i t (Instructions.Operations.MASKMOVDQU c.address_size c src mask) := by
  have ha : (Runtime.assert ((c.address_size == 16 || c.address_size == 32) ||
      c.address_size == 64) : Prefix.SM Unit) = pure () :=
    assert_of_true (by rcases hasz with e | e <;> rw [e] <;> rfl)
  unfold Instructions.Operations.MASKMOVDQU
  refine Pass.step () (fun z _ => by rw [ha]; rfl) ?_
  refine Pass.step _ (fun z _ => UserAccess.divide 128 z) ?_
  refine Pass.get ?_ (by rintro _ ⟨_,_,_,_,rfl⟩; rfl)
  refine Pass.step _ (fun z _ => liftM_run_of_ok (getEffectiveSegment_run_eff c _ hm64) z) ?_
  refine Pass.step (rdi.read t) (fun z hz => by
    rw [rdi_run]
    obtain ⟨_,_,_,_,rfl⟩ := hz
    rfl) ?_
  obtain ⟨ea,hea⟩ := cmZero _ hasz (rdi.read t)
  refine Pass.step ea (fun z _ => hea z) ?_
  obtain ⟨a,hs⟩ := segOK ea
  refine Pass.bind h (cmWritable h hs) fun _ u hu => ?_
  refine Pass.step _ (fun z _ => liftM_run_of_ok rfl z) ?_
  obtain ⟨a',hs'⟩ := segOK (BitVec.add ea (BitVec.ofInt 64 8))
  refine Pass.bind hu (cmWritable hu hs') fun _ u' hu' => ?_
  refine Pass.bind hu' (cmLoop hu' _ _ fun y hy v hv => ?_) fun _ _ _ => .pure _
  obtain ⟨_,hi⟩ := cmRange hy
  exact cmByte 128 v hv _ segOK ea src mask y (by omega)

end pass

theorem cmMaskmovqForm (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (reg rm : BitVec 3) :
    Selected op k (Instructions.MASKMOVQ_MMXq_MMXq (BitVec.add ip 2#64) c reg rm) := by
  unfold Instructions.MASKMOVQ_MMXq_MMXq
  refine Selected.mmx _ fun v1 => ?_
  refine Selected.mmx _ fun v2 => ?_
  repeat apply Selected.branch d
  apply Selected.cr0 d
  apply Selected.pending d
  intro decode
  let F : BusCpu → BusCpu := fun z =>
    {resetTop (afterFetches z k) with FP87_Tag_Word := 0, Next_IP := BitVec.add ip 2#64}
  have sr := d.stackReady extra
  have h0 : UserAccess.Enter.Ready inst i (F s) :=
    ⟨⟨sr.toAccessState.transfer rfl rfl,sr.stack,sr.code,sr.data,sr.cs⟩,extra.rawStack d.ready⟩
  obtain ⟨r,e,hc,err,run⟩ := cmMaskmovq h0 op.legacy.1.1.1 op.legacy.address
    (fun off => extra.segment d op.legacy (.inl rfl) off)
    (Runtime.BitSlice.get v1 0 64) (Runtime.BitSlice.get v2 0 64)
  have vz : ∀ z, Prefix.Variant i s z → Prefix.Variant i (F s) (F z) := by
    rintro z ⟨st,m,ev,agree,rfl⟩
    exact ⟨st,m,ev,agree,rfl⟩
  have dec : ∀ z, Prefix.Variant i s z → (decoder true ip c).run (afterFetches z n) =
      some ((Instructions.Operations.MASKMOVQ c.address_size c (Runtime.BitSlice.get v1 0 64)
        (Runtime.BitSlice.get v2 0 64)).run (F z)) := fun z v => (decode z v).trans rfl
  cases r with
  | ok u =>
    cases u
    refine Fx.success_replay op d (e.apply (F s)) e (.refl _) id hc
      (Canonical.next (op.low d) (k := 2) (by decide)) fun z v => ?_
    rw [dec z v,run _ (vz z v)]
    obtain ⟨_,_,_,_,rfl⟩ := v
    rfl
  | error y =>
    refine Fx.fault_replay op d.ready (e.apply (F s)) e false (.refl _) id hc
      (dataStop (err y rfl)) fun z v => ?_
    rw [dec z v,run _ (vz z v)]
    obtain ⟨_,_,_,_,rfl⟩ := v
    rfl

theorem cmMaskmovdquForm (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (m : BitVec 2) (reg rm : BitVec 3) (hm : m = 3) :
    Selected op k (Instructions.MASKMOVDQU_XMMxub_XMMxub (BitVec.add ip 2#64) c m reg rm) := by
  subst hm
  unfold Instructions.MASKMOVDQU_XMMxub_XMMxub
  refine Selected.xmm d _ 128 (by decide) (by decide) fun v1 => ?_
  apply Selected.lift (calculateRM_run_of_mod3 rm c op.legacy.1.1.2.2.2.1)
  refine Selected.xmm d _ 128 (by decide) (by decide) fun v2 => ?_
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  apply Selected.next
  intro decode
  let F : BusCpu → BusCpu := fun z => {afterFetches z k with Next_IP := BitVec.add ip 2#64}
  have h0 : UserAccess.Enter.Ready inst i (F s) :=
    ⟨((d.stackReady extra).after k).next _,extra.rawStack d.ready⟩
  obtain ⟨r,e,hc,err,run⟩ := cmMaskmovdqu h0 op.legacy.1.1.1 op.legacy.address
    (fun off => extra.segment d op.legacy (.inl rfl) off) v1 v2
  have vz : ∀ z, Prefix.Variant i s z → Prefix.Variant i (F s) (F z) := by
    rintro z ⟨st,mm,ev,agree,rfl⟩
    exact ⟨st,mm,ev,agree,rfl⟩
  cases r with
  | ok u =>
    cases u
    refine Fx.success_replay op d (e.apply (F s)) e (.refl _) id hc
      (Canonical.next (op.low d) (k := 2) (by decide)) fun z v => ?_
    rw [decode z v,run _ (vz z v)]
    obtain ⟨_,_,_,_,rfl⟩ := v
    rfl
  | error y =>
    refine Fx.fault_replay op d.ready (e.apply (F s)) e false (.refl _) id hc
      (dataStop (err y rfl)) fun z v => ?_
    rw [decode z v,run _ (vz z v)]
    obtain ⟨_,_,_,_,rfl⟩ := v
    rfl

omit inst in
theorem cmSelectF7 (c : Instruction_Context) (b : BitVec 8) (mmx sse2 : Bool) :
    Select_Legacy_1_Opcode_F7 c true mmx sse2 b = .ok 1 ∨
    (Select_Legacy_1_Opcode_F7 c true mmx sse2 b = .ok 2 ∧ b.extractLsb' 6 2 = 3#2) ∨
    Select_Legacy_1_Opcode_F7 c true mmx sse2 b = .ok (-1) ∨
    Select_Legacy_1_Opcode_F7 c true mmx sse2 b = .ok (-2) ∨
    Select_Legacy_1_Opcode_F7 c true mmx sse2 b = .ok 0 := by
  by_cases md : b.extractLsb' 6 2 = 3#2 <;> cases osz : c.osz_prefix_present <;>
    cases mmx <;> cases sse2 <;>
    simp [Select_Legacy_1_Opcode_F7,x86_runtime,pure,Except.pure,md,osz,
      HAnd.hAnd,AndOp.and,strictAnd]

theorem cmModF7 (op : Opcode i s true c ip 0xf7 n j keep) (d : DecoderState inst i s) :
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
    rw [decodeLegacy1_run_of_opcodeF7 _ _ _ _ op.legacy.1.1.2.1 (d.mode.after v j) (op.read z v)]
    apply congrArg some
    unfold Decode_Legacy_1_Opcode_F7
    refine (specM_bind_run (liftM (Std.Bits.Add_int (n := 64) ip 1)) _
      (s := afterFetches z j) rfl).trans ?_
    exact specM_bind_run_error _ _ (read z v)

theorem cmMoveF7 (op : Opcode i s true c ip 0xf7 n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (read : Fx.ModByte i s ip j k b) : PathReplay i s := by
  obtain ⟨_,t,f,cp⟩ := features d k
  refine Selected.dispatch (op := op) (fun z v =>
    decodeLegacy1_run_of_opcodeF7 _ _ _ _ op.legacy.1.1.2.1 (d.mode.after v j) (op.read z v)) ?_
  unfold Decode_Legacy_1_Opcode_F7
  apply Selected.add 1
  apply Selected.modRM read
  apply Selected.mode d
  apply Selected.step f (fun z v => (cp z v).2.2)
  apply Selected.step t (fun z v => (cp z v).2.1)
  rcases cmSelectF7 c b f t with sel | ⟨sel,md⟩ | sel | sel | sel
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (cmMaskmovqForm op d extra _ _)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (cmMaskmovdquForm op d extra _ _ _ md)
  · apply Selected.lift sel
    exact Selected.unit (gap op "disabled decoder capability: CPUID_MMX" (by decide +kernel))
  · apply Selected.lift sel
    exact Selected.unit (gap op "disabled decoder capability: CPUID_SSE2" (by decide +kernel))
  · apply Selected.lift sel
    apply Selected.mode d
    apply Selected.branch d
    apply Selected.mode d
    apply Selected.branch d
    apply Selected.mode d
    apply Selected.branch d
    exact gap op "unselected instruction form" (by decide +kernel)

end Kernel.Proofs.Direct.UserInstr.FxMove

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
set_option autoImplicit false

theorem Opcode.maskStore [inst : Bindings] {s : BusCpu} {i : Fin 16}
    {c : Instruction_Context} {ip : Addr} {x : BitVec 8} {n j : Nat} {keep : Bool}
    (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (extra : OperandState s)
    (hit : x ∈ [0xf7]) : PathReplay i s := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  subst hit
  rcases FxMove.cmModF7 op d with done | ⟨b,k,read⟩
  · exact done
  · exact FxMove.cmMoveF7 op d extra read

end Kernel.Proofs.Direct.UserInstr
