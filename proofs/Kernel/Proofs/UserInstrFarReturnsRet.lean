import Kernel.Proofs.UserInstrFarReturnsRun
import Kernel.Proofs.PrepNmiUserInstrAdjust

namespace Kernel.Proofs.Direct.UserInstr.FarReturns
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Statement
open scoped X86.Machine.Hardware X86.Runtime.Syntax
open Branch GroupFive UserAccess
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.maxSteps 500
set_option pp.structureInstances false

def popBefore (b : Before) : Before := ⟨b.endIP,oracleSkip b.oracle 464,"load" :: b.events⟩

def bareSeg (v : Addr) : Segment := mkBootSeg 0 v 0 true false true false

def retGrants (v : Addr) (r : BitVec 2) : Bool :=
  match Is_Valid_Code_Segment (bareSeg v) (Runtime.Unsigned r) with
  | .ok b => (decide (Runtime.Unsigned r < 3) || !b) || (v == 0x00affb000000ffff && r == 3)
  | .error _ => false

theorem grantGpFault : DataFault grantGp := ⟨⟨GP_Exception,0,0⟩,rfl,.inl rfl⟩

variable {s z : BusCpu} {i : Fin 16}

theorem popStart (b : Before) (z : BusCpu) :
    dataAccess (b.start z) "load" = (popBefore b).start z := rfl

theorem validAt {cs t : Segment} (e : cs.descriptor = t.descriptor) (r : Int) :
    Is_Valid_Code_Segment cs r = Is_Valid_Code_Segment t r := by
  simp only [Is_Valid_Code_Segment,Is_Conforming_Code_Segment,Is_Non_Conforming_Code_Segment,
    Is_Code_Segment,e]

theorem grantsTable {v : Addr}
    (hv : v = 0x00af9b000000ffff ∨ v = 0x00cf93000000ffff ∨ v = 0x00cf13000000ffff ∨
      v = 0x00cff3000000ffff ∨ v = 0x00affb000000ffff ∨ v = 0x01008b2020002068 ∨ v = 0)
    (r : BitVec 2) : retGrants v r = true := by
  revert r
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem validCases {seg : Segment} {sel : Segment_Selector} {v : Addr}
    (hv : v = 0x00af9b000000ffff ∨ v = 0x00cf93000000ffff ∨ v = 0x00cf13000000ffff ∨
      v = 0x00cff3000000ffff ∨ v = 0x00affb000000ffff ∨ v = 0x01008b2020002068 ∨ v = 0)
    (r : BitVec 2) :
    ∃ b, Is_Valid_Code_Segment (DescriptorRead.loaded seg sel v) (Runtime.Unsigned r) = .ok b ∧
      ((decide (Runtime.Unsigned r < 3) || !b) = true ∨ (v = 0x00affb000000ffff ∧ r = 3)) := by
  have table := grantsTable hv r
  rw [validAt (cs := DescriptorRead.loaded seg sel v) (t := bareSeg v) rfl]
  unfold retGrants at table
  cases h : Is_Valid_Code_Segment (bareSeg v) (Runtime.Unsigned r) with
  | error e => rw [h] at table; cases table
  | ok b =>
    rw [h] at table
    refine ⟨b,rfl,?_⟩
    rw [Bool.or_eq_true] at table
    rcases table with left | right
    · exact .inl left
    · simp only [Bool.and_eq_true,beq_iff_eq] at right
      exact .inr right

theorem retDone (b : Before) (v : Prefix.Variant i s z) (dest sp : Addr) :
    returned (b.start z) dest sp = reloadCS ((b.success s dest sp).apply ((untouchedOf b).apply z)) := by
  rw [stillOf b v]
  rfl

variable [inst : Bindings] {c : Instruction_Context} {ip : Addr} {x : BitVec 8} {n j : Nat}
  {keep : Bool}

theorem retReplayCode (op : Opcode i s false c ip x n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (gap : WordAt s.external.ram 0x1200018 0x00cf13000000ffff)
    (b b1 b2 : Before) (src : BitVec 16) {w : Nat} (width : w = 16 ∨ w = 32 ∨ w = 64)
    (run : ∀ z, Prefix.Variant i s z → (decoder false ip c).run (afterFetches z n) =
      some ((X86.Instructions.Operations.RET_FAR (w : Int) src).run (b.start z)))
    {r r2 : Addr} {rv : BitVec w} (pop1 : ∀ z, Prefix.Variant i s z →
      (Pop_Stack (b.start z).SS (stackPtr (b.start z) + BitVec.ofNat 64 (w/8)) 16 w).run
        (b.start z) = (.ok (0x2b,r),b1.start z))
    (pop2 : ∀ z, Prefix.Variant i s z →
      (Pop_Stack (b1.start z).SS
        (stackPtr (b1.start z)) w w).run (b1.start z) =
        (.ok (rv,r2),b2.start z))
    (val : Selector.value 0x2b = 0x00affb000000ffff)
    (load : ∀ z, Selector.Source inst i z →
      (Load_Segment_Descriptor 0x2b s.CS false).run z =
        (.ok (DescriptorRead.loaded s.CS 0x2b (Selector.value 0x2b)),DescriptorRead.afterLinear z)) :
    FullReplay i s := by
  have hw (z) (v : Prefix.Variant i s z) := variantHardware (b.access d).hardware (b.variant v)
  have src0 : Selector.Source inst i s := ⟨d.hardware,d.ldtr,gap⟩
  have stack : s.SS.is_stack = some true := d.ready.fields.stack
  have access (z) (v : Prefix.Variant i s z) :
      Selector.Source inst i (b2.start z) := by
    exact (src0.variant v).transfer rfl rfl
  have csEq (z) (v : Prefix.Variant i s z) :
      (b2.start z).CS = s.CS :=
    (stackView v).2.2.1
  let t := descBefore b2 true
  have tstart (z : BusCpu) :
      DescriptorRead.afterLinear (b2.start z) =
        t.start z := by
    exact descStart b2 true z
  have h3 (z) (v : Prefix.Variant i s z) :
      UserState.Hardware inst i
        (DescriptorRead.afterLinear (b2.start z)) := by
    rw [tstart z]
    exact variantHardware (t.access d).hardware (t.variant v)
  have later (z) (v : Prefix.Variant i s z) :
      DescriptorRead.afterLinear (b2.start z) =
        (t.stay s).apply ((untouchedOf t).apply z) := by
    rw [tstart z]
    exact stillOf t v
  have code2b : DescriptorRead.loaded s.CS 0x2b (Selector.value 0x2b) = codeAt 0x2b := by
    rw [val]
    exact codeAt_loaded d.ready.ready 0x2b
  have st3 (z) (v : Prefix.Variant i s z) :
      (DescriptorRead.afterLinear (b2.start z)).SS.is_stack =
        some true := by
    have ss := (stackView v).1
    change z.SS.is_stack = some true
    rw [ss]
    exact stack
  let dest := Runtime.assignSlice (0 : BitVec 64) 0 (w : Int) rv
  let sp := released r src
  cases can : canonical48 dest with
  | false =>
    refine op.memoryFault d (t.stay s) (.refl _) (untouchedOf t) (fun _ h => by cases h)
      gpFault ?_
    intro z v
    have l := load _ (access z v)
    rw [code2b, ← csEq z v] at l
    have ck := check_target (h3 z v).machine (codeAt_flat 0x2b) dest
    rw [can] at ck
    refine (run z v).trans (congrArg some ?_)
    exact (retAccepted (hw z v) (h3 z v) width src (pop1 z v) (pop2 z v) l rfl ck
      (st3 z v)).trans (congrArg (Prod.mk _) (later z v))
  | true =>
    have target : Canonical dest := by unfold Canonical; rw [position,can]
    refine reloadFar op d extra (t.success s dest sp) (.refl _) (untouchedOf t)
      (fun _ h => by cases h) rfl target ?_
    intro z v
    have l := load _ (access z v)
    rw [code2b, ← csEq z v] at l
    have ck := check_target (h3 z v).machine (codeAt_flat 0x2b) dest
    rw [can] at ck
    have done : returned (DescriptorRead.afterLinear
        (b2.start z)) dest sp =
        reloadCS ((t.success s dest sp).apply ((untouchedOf t).apply z)) := by
      rw [tstart z]
      exact retDone t v dest sp
    refine (run z v).trans (congrArg some ?_)
    exact (retAccepted (hw z v) (h3 z v) width src (pop1 z v) (pop2 z v) l rfl ck
      (st3 z v)).trans (congrArg (Prod.mk _) done)

theorem retReplaySelector (op : Opcode i s false c ip x n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (gap : WordAt s.external.ram 0x1200018 0x00cf13000000ffff)
    (b b1 b2 : Before) (src : BitVec 16) {w : Nat} (width : w = 16 ∨ w = 32 ∨ w = 64)
    (run : ∀ z, Prefix.Variant i s z → (decoder false ip c).run (afterFetches z n) =
      some ((X86.Instructions.Operations.RET_FAR (w : Int) src).run (b.start z)))
    {r r2 : Addr} {rv : BitVec w} {sv : BitVec 16}
    (pop1 : ∀ z, Prefix.Variant i s z →
      (Pop_Stack (b.start z).SS (stackPtr (b.start z) + BitVec.ofNat 64 (w/8)) 16 w).run
        (b.start z) = (.ok (sv,r),b1.start z))
    (pop2 : ∀ z, Prefix.Variant i s z →
      (Pop_Stack (b1.start z).SS
        (stackPtr (b1.start z)) w w).run (b1.start z) =
        (.ok (rv,r2),b2.start z)) :
    FullReplay i s := by
  have hw (z) (v : Prefix.Variant i s z) := variantHardware (b.access d).hardware (b.variant v)
  have src0 : Selector.Source inst i s := ⟨d.hardware,d.ldtr,gap⟩
  have still (z) (v : Prefix.Variant i s z) :
      b2.start z =
        (b2.stay s).apply ((untouchedOf b2).apply z) := by
    exact stillOf b2 v
  have access (z) (v : Prefix.Variant i s z) :
      Selector.Source inst i (b2.start z) := by
    exact (src0.variant v).transfer rfl rfl
  have csEq (z) (v : Prefix.Variant i s z) :
      (b2.start z).CS = s.CS :=
    (stackView v).2.2.1
  rcases Selector.descriptor_cases (inst := inst) i sv s.CS with
    ⟨null,_⟩ | ⟨nn,_,rej⟩ | ⟨nn,okA,load⟩
  · refine op.memoryFault d (b2.stay s) (.refl _) (untouchedOf b2) (fun _ h => by cases h)
      grantGpFault ?_
    intro z v
    refine (run z v).trans (congrArg some ?_)
    exact (retNull (hw z v) width src (pop1 z v) (pop2 z v) null).trans
      (congrArg (Prod.mk _) (still z v))
  · refine op.memoryFault d (b2.stay s) (.refl _) (untouchedOf b2) (fun _ h => by cases h)
      (selectorError sv) ?_
    intro z v
    have l := rej _ (access z v)
    rw [← csEq z v] at l
    refine (run z v).trans (congrArg some ?_)
    exact (retLoadFault (hw z v) width src (pop1 z v) (pop2 z v) nn l).trans
      (congrArg (Prod.mk _) (still z v))
  let t := descBefore b2 true
  have tstart (z : BusCpu) :
      DescriptorRead.afterLinear (b2.start z) =
        t.start z := by
    exact descStart b2 true z
  have h3 (z) (v : Prefix.Variant i s z) :
      UserState.Hardware inst i
        (DescriptorRead.afterLinear (b2.start z)) := by
    rw [tstart z]
    exact variantHardware (t.access d).hardware (t.variant v)
  have later (z) (v : Prefix.Variant i s z) :
      DescriptorRead.afterLinear (b2.start z) =
        (t.stay s).apply ((untouchedOf t).apply z) := by
    rw [tstart z]
    exact stillOf t v
  obtain ⟨bv,valid,grant⟩ := validCases (seg := s.CS) (sel := sv) (Selector.values nn okA)
    (Segment_Selector.RPL sv)
  rcases grant with bad | ⟨val,rpl⟩
  · refine op.memoryFault d (t.stay s) (.refl _) (untouchedOf t) (fun _ h => by cases h)
      (selectorError sv) ?_
    intro z v
    have l : (Load_Segment_Descriptor sv (b2.start z).CS false).run (b2.start z) =
        (.ok (DescriptorRead.loaded s.CS sv (Selector.value sv)),DescriptorRead.afterLinear (b2.start z)) := by
      rw [csEq z v, load _ (access z v)]
    refine (run z v).trans (congrArg some ?_)
    exact (retRejected (hw z v) (h3 z v) width src (pop1 z v) (pop2 z v) nn l rfl rfl
      valid bad).trans (congrArg (Prod.mk _) (later z v))
  have user := userSelector okA val
  have eq : sv = 0x2b := user.same (by rw [rpl]; rfl)
  subst sv
  exact retReplayCode op d extra gap b b1 b2 src width run pop1 pop2 val load

theorem retReplay (op : Opcode i s false c ip x n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (gap : WordAt s.external.ram 0x1200018 0x00cf13000000ffff)
    (b : Before) (src : BitVec 16)
    (run : ∀ z, Prefix.Variant i s z → (decoder false ip c).run (afterFetches z n) =
      some ((X86.Instructions.Operations.RET_FAR c.operand_size src).run (b.start z))) :
    PathReplay i s := by
  obtain ⟨w,width,size⟩ := generalWidth op.legacy
  rw [size] at run
  have code : s.SS.is_code.isSome := by rw [extra.stackCode]; rfl
  have data : s.SS.is_64bit_mode_data_segment.isSome := by rw [extra.flatStack]; rfl
  have stack : s.SS.is_stack = some true := d.ready.fields.stack
  have a0 := b.access d
  have hw (z) (v : Prefix.Variant i s z) := variantHardware a0.hardware (b.variant v)
  let old := stackPtr s + BitVec.ofNat 64 (w/8)
  apply FullReplay.path
  rcases UserAccess.pop a0.hardware a0.holes a0.backed stack code data
      old (n := 16) (stride := w) (.inl rfl) width with
    ⟨e,err,fail⟩ | ⟨sv,ok1⟩
  · refine op.memoryFault d (b.stay s) (.refl _) (b.fault 464) (fun _ h => by cases h) err ?_
    intro z v
    obtain ⟨ss,sp,_,_⟩ := stackView (b.variant v)
    have f : (Pop_Stack (b.start z).SS (stackPtr (b.start z) + BitVec.ofNat 64 (w/8)) 16 w).run
        (b.start z) = (.error e,afterFetches (b.start z) 1) := by
      rw [ss,sp]
      exact fail _ (b.variant v)
    have miss : afterFetches (b.start z) 1 = (b.stay s).apply ((b.fault 464).apply z) :=
      b.missed v 464
    refine (run z v).trans (congrArg some ?_)
    exact (retPop1 (hw z v) width src f).trans (congrArg (Prod.mk _) miss)
  let b1 := popBefore b
  have a1 := a0.load
  have pop1 (z) (v : Prefix.Variant i s z) :
      (Pop_Stack (b.start z).SS (stackPtr (b.start z) + BitVec.ofNat 64 (w/8)) 16 w).run
        (b.start z) = (.ok (sv,old + BitVec.ofNat 64 (w/8)),dataAccess (b.start z) "load") := by
    obtain ⟨ss,sp,_,_⟩ := stackView (b.variant v)
    rw [ss,sp]
    exact ok1 _ (b.variant v)
  rcases UserAccess.pop a1.hardware a1.holes a1.backed stack code data
      (stackPtr s) (n := w) (stride := w) width width with
    ⟨e,err,fail⟩ | ⟨rv,ok2⟩
  · refine op.memoryFault d (b1.stay s) (.refl _) (b1.fault 464) (fun _ h => by cases h) err ?_
    intro z v
    obtain ⟨ss,sp,_,_⟩ := stackView (variantLoad (b.variant v))
    have f : (Pop_Stack (dataAccess (b.start z) "load").SS
        (stackPtr (dataAccess (b.start z) "load")) w w).run (dataAccess (b.start z) "load") =
        (.error e,afterFetches (dataAccess (b.start z) "load") 1) := by
      rw [ss,sp]
      exact fail _ (variantLoad (b.variant v))
    have miss : afterFetches (dataAccess (b.start z) "load") 1 =
        (b1.stay s).apply ((b1.fault 464).apply z) := by
      rw [popStart b z]
      exact b1.missed v 464
    refine (run z v).trans (congrArg some ?_)
    exact (retPop2 (hw z v) width src (pop1 z v) f).trans (congrArg (Prod.mk _) miss)
  have pop2 (z) (v : Prefix.Variant i s z) :
      (Pop_Stack (dataAccess (b.start z) "load").SS
        (stackPtr (dataAccess (b.start z) "load")) w w).run (dataAccess (b.start z) "load") =
        (.ok (rv,stackPtr s + BitVec.ofNat 64 (w/8)),
          dataAccess (dataAccess (b.start z) "load") "load") := by
    obtain ⟨ss,sp,_,_⟩ := stackView (variantLoad (b.variant v))
    rw [ss,sp]
    exact ok2 _ (variantLoad (b.variant v))
  exact retReplaySelector op d extra gap b b1 (popBefore b1) src width run pop1 pop2

theorem retFarRun (ip' : Addr) (c : Instruction_Context) (t : BusCpu)
    (lock : c.lock_prefix_present = false) :
    (X86.Instructions.RET_FAR ip' c : Prefix.SM Unit).run t =
      (X86.Instructions.Operations.RET_FAR c.operand_size 0).run (withNextIP t ip') := by
  unfold X86.Instructions.RET_FAR
  rw [lock]
  rfl

theorem retFarLocked (ip' : Addr) (c : Instruction_Context) (t : BusCpu)
    (lock : c.lock_prefix_present = true) :
    (X86.Instructions.RET_FAR ip' c : Prefix.SM Unit).run t = (.error Prefix.ud,t) := by
  unfold X86.Instructions.RET_FAR
  rw [lock]
  rfl

theorem retImmRun (ip' : Addr) (c : Instruction_Context) {t u : BusCpu} {src : BitVec 16}
    (lock : c.lock_prefix_present = false) (fetch : (Mem_Fetch ip' 16).run t = (.ok src,u)) :
    (X86.Instructions.RET_FAR_IMMw ip' c : Prefix.SM Unit).run t =
      (X86.Instructions.Operations.RET_FAR c.operand_size src).run
        (withNextIP u (BitVec.add ip' 2#64)) := by
  unfold X86.Instructions.RET_FAR_IMMw
  rw [lock]
  spec_bind_with fetch
  rfl

theorem retImmLocked (ip' : Addr) (c : Instruction_Context) {t u : BusCpu} {src : BitVec 16}
    (lock : c.lock_prefix_present = true) (fetch : (Mem_Fetch ip' 16).run t = (.ok src,u)) :
    (X86.Instructions.RET_FAR_IMMw ip' c : Prefix.SM Unit).run t = (.error Prefix.ud,u) := by
  unfold X86.Instructions.RET_FAR_IMMw
  rw [lock]
  spec_bind_with fetch
  rfl

theorem retImmFault (ip' : Addr) (c : Instruction_Context) {t u : BusCpu} {e : Prefix.Error}
    (fetch : (Mem_Fetch ip' 16).run t = (.error e,u)) :
    (X86.Instructions.RET_FAR_IMMw ip' c : Prefix.SM Unit).run t = (.error e,u) := by
  unfold X86.Instructions.RET_FAR_IMMw
  exact specM_bind_run_error _ _ fetch

set_option hygiene false in
local macro "ret_dispatch" : tactic =>
  `(tactic| (
    have rex := op.legacy.1.1.2.1
    unfold Decode_Legacy_0
    rw [ite_eq_right (fun h => Bool.false_ne_true (rex.symm.trans h)),
      partialSpecM_liftTotal_bind_run _ _ (op.read z v),
      partialSpecM_liftTotal_bind_run _ _ (d.mode.after v j)]
    rfl))

theorem dispatchCA (op : Opcode i s false c ip 0xca n j keep) (d : DecoderState inst i s)
    (z : BusCpu) (v : Prefix.Variant i s z) :
    (Decode_Legacy_0 ip c).run (afterFetches z n) =
      some ((Decode_Legacy_0_Opcode_CA ip c).run (afterFetches z j)) := by
  ret_dispatch

theorem dispatchCB (op : Opcode i s false c ip 0xcb n j keep) (d : DecoderState inst i s)
    (z : BusCpu) (v : Prefix.Variant i s z) :
    (Decode_Legacy_0 ip c).run (afterFetches z n) =
      some ((Decode_Legacy_0_Opcode_CB ip c).run (afterFetches z j)) := by
  ret_dispatch

theorem dispatchCF (op : Opcode i s false c ip 0xcf n j keep) (d : DecoderState inst i s)
    (z : BusCpu) (v : Prefix.Variant i s z) :
    (Decode_Legacy_0 ip c).run (afterFetches z n) =
      some ((Decode_Legacy_0_Opcode_CF ip c).run (afterFetches z j)) := by
  ret_dispatch

theorem decodeCB (op : Opcode i s false c ip 0xcb n j keep) (d : DecoderState inst i s)
    (v : Prefix.Variant i s z) :
    (decoder false ip c).run (afterFetches z n) =
      some ((X86.Instructions.RET_FAR (BitVec.add ip 1#64) c).run (afterFetches z j)) := by
  have m := d.mode.after v j
  have feat := features d.hardware.machine.env (afterFetches z j)
  have sel : Select_Legacy_0_Opcode_CB c true 0 = .ok 1 := rfl
  have run : (Decode_Legacy_0_Opcode_CB ip c).run (afterFetches z j) =
      (X86.Instructions.RET_FAR (BitVec.add ip 1#64) c).run (afterFetches z j) := by
    unfold Decode_Legacy_0_Opcode_CB
    decoder_select (afterFetches z j) m feat [] sel
    simp only [Int.reduceBEq,↓reduceIte]
    refine (specM_bind_run (liftM (Std.Bits.Add_int (n := 64) ip 1)) _
      (s := afterFetches z j) rfl).trans ?_
    exact specM_bind_pure_unit_run _ _
  exact (dispatchCB op d z v).trans
    (congrArg some run)

theorem decodeCA (op : Opcode i s false c ip 0xca n j keep) (d : DecoderState inst i s)
    (v : Prefix.Variant i s z) :
    (decoder false ip c).run (afterFetches z n) =
      some ((X86.Instructions.RET_FAR_IMMw (BitVec.add ip 1#64) c).run (afterFetches z j)) := by
  have m := d.mode.after v j
  have feat := features d.hardware.machine.env (afterFetches z j)
  have sel : Select_Legacy_0_Opcode_CA c true 0 = .ok 1 := rfl
  have run : (Decode_Legacy_0_Opcode_CA ip c).run (afterFetches z j) =
      (X86.Instructions.RET_FAR_IMMw (BitVec.add ip 1#64) c).run (afterFetches z j) := by
    unfold Decode_Legacy_0_Opcode_CA
    decoder_select (afterFetches z j) m feat [] sel
    simp only [Int.reduceBEq,↓reduceIte]
    refine (specM_bind_run (liftM (Std.Bits.Add_int (n := 64) ip 1)) _
      (s := afterFetches z j) rfl).trans ?_
    exact specM_bind_pure_unit_run _ _
  exact (dispatchCA op d z v).trans
    (congrArg some run)

theorem retFarCB (op : Opcode i s false c ip 0xcb n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (gap : WordAt s.external.ram 0x1200018 0x00cf13000000ffff) :
    PathReplay i s := by
  cases lock : c.lock_prefix_present with
  | true =>
    exact locked (k := j) op d fun z v =>
      (decodeCB op d v).trans (congrArg some (retFarLocked _ c _ lock))
  | false =>
    refine retReplay op d extra gap (Before.fetched s j (BitVec.add ip 1#64)) 0 ?_
    intro z v
    refine (decodeCB op d v).trans (congrArg some ?_)
    rw [retFarRun _ c _ lock,Before.fetch_start v]

theorem retFarCA (op : Opcode i s false c ip 0xca n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (gap : WordAt s.external.ram 0x1200018 0x00cf13000000ffff) :
    PathReplay i s := by
  obtain ⟨r,k,f,read⟩ := d.fetch (n := j) (BitVec.add ip 1#64) 16 (by decide)
  cases r with
  | error e =>
    exact fetchFault (k := k) op d (f e rfl) fun z v =>
      (decodeCA op d v).trans (congrArg some (retImmFault _ c (read z v)))
  | ok src =>
    cases lock : c.lock_prefix_present with
    | true =>
      exact locked (k := k) op d fun z v =>
        (decodeCA op d v).trans (congrArg some (retImmLocked _ c lock (read z v)))
    | false =>
      refine retReplay op d extra gap
        (Before.fetched s k (BitVec.add (BitVec.add ip 1#64) 2#64)) src ?_
      intro z v
      refine (decodeCA op d v).trans (congrArg some ?_)
      rw [retImmRun _ c lock (read z v),Before.fetch_start v]

end Kernel.Proofs.Direct.UserInstr.FarReturns

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.PageTable
open scoped X86.Machine.Hardware
set_option autoImplicit false

theorem Opcode.farReturnsRet [inst : Bindings] {s : BusCpu} {i : Fin 16}
    {c : Instruction_Context} {ip : Addr} {x : BitVec 8} {n j : Nat} {keep : Bool}
    (op : Opcode i s false c ip x n j keep)
    (d : DecoderState inst i s) (extra : OperandState s)
    (gdt : WordAt s.external.ram 0x1200018 0x00cf13000000ffff)
    (hit : x ∈ [0xca,0xcb]) : PathReplay i s := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl | rfl
  · exact FarReturns.retFarCA op d extra gdt
  · exact FarReturns.retFarCB op d extra gdt

end Kernel.Proofs.Direct.UserInstr
