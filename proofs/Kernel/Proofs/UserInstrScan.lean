import Kernel.Proofs.UserInstrPrefix

namespace Kernel.Proofs.Direct.UserInstr.Prefix

open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {i : Fin 16} {s z : BusCpu} {c : Instruction_Context}

private theorem legacy (ctx : Context s c) (x : Byte) (n : Nat) :
    ∃ flag d, Context s d ∧ ∀ z, Variant i s z →
      (Decode_Legacy_Prefix x c).run (afterFetches z n) =
        (.ok (flag,d),afterFetches z n) := by
  have mode := ctx.1.1
  by_cases prefixes : x ∈ ([38,46,54,62,100,101,102,103,240,242,243] : List Byte)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at prefixes
    rcases prefixes with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨true,c,ctx,?_⟩
      intro z _
      unfold Decode_Legacy_Prefix Decode_Segment_Prefix
      simp only [mode]
      rfl
    · refine ⟨true,c,ctx,?_⟩
      intro z _
      unfold Decode_Legacy_Prefix Decode_Segment_Prefix
      simp only [mode]
      rfl
    · refine ⟨true,c,ctx,?_⟩
      intro z _
      unfold Decode_Legacy_Prefix Decode_Segment_Prefix
      simp only [mode]
      rfl
    · cases hs : c.seg_prefix_present
      · refine ⟨true,{c with no_track_prefix := true}, ctx,?_⟩
        intro z _
        unfold Decode_Legacy_Prefix Decode_Segment_Prefix
        simp only [mode,hs]
        rfl
      · refine ⟨true,c,ctx,?_⟩
        intro z _
        unfold Decode_Legacy_Prefix Decode_Segment_Prefix
        simp only [mode,hs]
        rfl
    · refine ⟨true,{c with no_track_prefix := false,segment := s.FS,seg_prefix_present := true},
        ⟨ctx.1,ctx.2.1,.inr (.inl rfl)⟩,?_⟩
      rintro z ⟨_,_,_,_,rfl⟩
      rfl
    · refine ⟨true,{c with no_track_prefix := false,segment := s.GS,seg_prefix_present := true},
        ⟨ctx.1,ctx.2.1,.inr (.inr rfl)⟩,?_⟩
      rintro z ⟨_,_,_,_,rfl⟩
      rfl
    · exact ⟨true,{c with osz_prefix_present := true},ctx,fun _ _ => rfl⟩
    · exact ⟨true,{c with asz_prefix_present := true},ctx,fun _ _ => rfl⟩
    · exact ⟨true,{c with lock_prefix_present := true},ctx,fun _ _ => rfl⟩
    · exact ⟨true,{c with rep_prefix := 242},ctx,fun _ _ => rfl⟩
    · exact ⟨true,{c with rep_prefix := 243},ctx,fun _ _ => rfl⟩
  · have hn (b : Byte) (hb : b ∈ ([38,46,54,62,100,101,102,103,240,242,243] : List Byte)) :
        (x == b) = false := beq_eq_false_iff_ne.mpr fun eq => prefixes (eq.symm ▸ hb)
    refine ⟨false,c,ctx,?_⟩
    intro z _
    unfold Decode_Legacy_Prefix Decode_Segment_Prefix
    simp only [hn 38 (by decide), hn 46 (by decide), hn 54 (by decide), hn 62 (by decide),
      hn 100 (by decide), hn 101 (by decide), hn 102 (by decide), hn 103 (by decide),
      hn 240 (by decide), hn 242 (by decide), hn 243 (by decide), Bool.false_eq_true, ↓reduceIte]
    rfl

private def rex (c : Instruction_Context) (x : Byte) : Instruction_Context :=
  { c with rex_prefix_present := true, rex_w := x.extractLsb' 3 1, rex_r3 := x.extractLsb' 2 1,
           rex_x3 := x.extractLsb' 1 1, rex_b3 := x.extractLsb' 0 1 }

private theorem test (x : Byte) (z : BusCpu) :
    (do
      let b ← (Runtime.InitializedBits.read (Runtime.InitializedBits.ofValue (size := 8) x) : PM Byte)
      pure (BitVec.and b 240#8 == 64#8)).run z = some (.ok (BitVec.and x 240#8 == 64#8),z) := by
  exact (partialSpecM_bind_run _ _ (initializedBitsRead_ofValue_run x z)).trans rfl

structure Mode (s : BusCpu) : Prop where
  cs : FlatCode64 s.CS
  lma : s.IA32_EFER.LMA = 1
  paging : Prelude.CR0.ProtectedModePaging s.CR0

private theorem initial (h : Mode s) (v : Variant i s z) :
    Initial_Instruction_Context.run z =
    (.ok {legacyContext s.DS with address_size := 32, operand_size := 32},z) := by
  obtain ⟨st,m,es,_,rfl⟩ := v
  let t := perturb s st m es
  unfold Initial_Instruction_Context
  refine (specM_bind_run _ _ (show (get : Runtime.SpecM X86.Exception BusCpu BusCpu).run t =
    (.ok t,t) from rfl)).trans ?_
  refine (specM_bind_run _ _ (currentMode_run t h.paging h.lma)).trans ?_
  refine (specM_bind_run _ _ (in64BitMode_of_flatCode64 (s := t) h.cs h.lma)).trans ?_
  rfl

variable [Bindings]

private theorem start (k : Instruction_Context → PM Raw) (mode : Mode s)
    (h : Scans i s (k {legacyContext s.DS with address_size := 32, operand_size := 32})) :
    Scans i s (Runtime.liftTotal Initial_Instruction_Context >>= k) := by
  obtain ⟨r,n,f,run⟩ := h
  exact ⟨r,n,f,fun z v =>
    (partialSpecM_liftTotal_bind_run _ k (initial mode v)).trans (run z v)⟩

theorem scan (mode : Mode s) (mem : Bytes i s) :
    Scans i s (Decode_Legacy_Prefixes s.RIP) := by
  unfold Decode_Legacy_Prefixes
  apply start _ mode
  refine loop _ _ _ _ ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,.inl rfl⟩ ?_ ?_
  · intro c b k ctx bound
    obtain ⟨r,n,fault,ok,run⟩ := mem.offset k bound
    cases r with
    | error e =>
      refine ⟨.error e,n,.fault (fault e rfl),?_⟩
      intro z v
      refine (partialSpecM_bind_run (liftM (Std.Bits.Add_int (n := 64) s.RIP k)) _
        (value := BitVec.add s.RIP (BitVec.ofNat 64 k)) rfl).trans ?_
      apply partialSpecM_bind_run_error
      exact congrArg some (run z v)
    | ok x =>
      obtain ⟨lt,rfl⟩ := ok x rfl
      have active := ctx.1.1
      cases hm : (BitVec.and x 240#8 == 64#8) with
      | true =>
        refine ⟨_,_,.more (c := rex c x) (b := x) ctx lt,?_⟩
        intro z v
        refine (partialSpecM_bind_run (liftM (Std.Bits.Add_int (n := 64) s.RIP k)) _
          (value := BitVec.add s.RIP (BitVec.ofNat 64 k)) rfl).trans ?_
        refine (partialSpecM_liftTotal_bind_run _ _ (run z v)).trans ?_
        refine (partialSpecM_bind_run _ _ (test x _)).trans ?_
        simp only [active,hm,HAnd.hAnd,AndOp.and,strictAnd,Bool.true_and,↓reduceIte]
        exact (partialSpecM_bind_run _ _ (initializedBitsRead_ofValue_run x _)).trans rfl
      | false =>
        obtain ⟨flag,d,ctx',leg⟩ := legacy (i := i) ctx x (k+1)
        cases flag with
        | false =>
          refine ⟨_,_,.done (b := x) ctx' lt
            ⟨k,congrArg Prod.fst (run s (.self i s))⟩,?_⟩
          intro z v
          refine (partialSpecM_bind_run (liftM (Std.Bits.Add_int (n := 64) s.RIP k)) _
            (value := BitVec.add s.RIP (BitVec.ofNat 64 k)) rfl).trans ?_
          refine (partialSpecM_liftTotal_bind_run _ _ (run z v)).trans ?_
          refine (partialSpecM_bind_run _ _ (test x _)).trans ?_
          simp only [hm,HAnd.hAnd,AndOp.and,strictAnd,Bool.and_false,Bool.false_eq_true,↓reduceIte]
          refine (partialSpecM_bind_run _ _ (initializedBitsRead_ofValue_run x _)).trans ?_
          exact (partialSpecM_liftTotal_bind_run _ _ (leg z v)).trans rfl
        | true =>
          refine ⟨_,_,.more (c := clearRex d) (b := x) ctx' lt,?_⟩
          intro z v
          refine (partialSpecM_bind_run (liftM (Std.Bits.Add_int (n := 64) s.RIP k)) _
            (value := BitVec.add s.RIP (BitVec.ofNat 64 k)) rfl).trans ?_
          refine (partialSpecM_liftTotal_bind_run _ _ (run z v)).trans ?_
          refine (partialSpecM_bind_run _ _ (test x _)).trans ?_
          simp only [hm,HAnd.hAnd,AndOp.and,strictAnd,Bool.and_false,Bool.false_eq_true,↓reduceIte]
          refine (partialSpecM_bind_run _ _ (initializedBitsRead_ofValue_run x _)).trans ?_
          exact (partialSpecM_liftTotal_bind_run _ _ (leg z v)).trans rfl
  · intro z d x k
    exact (partialSpecM_bind_run _ _ (initializedBitsRead_ofValue_run x z)).trans rfl

end Kernel.Proofs.Direct.UserInstr.Prefix
