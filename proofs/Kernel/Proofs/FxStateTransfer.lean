import Kernel.Proofs.FxStatePayload

namespace Kernel.Proofs.Direct.FxState.Save
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Machine.Hardware Schedule.SlotMem X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option backward.isDefEq.lazyWhnfCore false
set_option exponentiation.threshold 392

variable [inst : Bindings] {s : BusCpu} {seg : Segment}

noncomputable def dispatch (seg : Segment) (p q : Address_Translation)
    (k : Int) (a : Addr) : Action Unit := do
  if k == 0 then
    let _ ← Translate_Linear_To_Physical.interpreted p .Memory_Write
  else if k == 1 then
    let _ ← Translate_Linear_To_Physical.interpreted q .Memory_Write
  else if k == 2 then
    Logical_Mem_Write (size := 16) seg a (← get).FP87_Control
  else if k == 3 then
    Logical_Mem_Write (size := 16) seg a (← get).FP87_Status
  else if k == 4 then
    let tag ← FP87.Calculate_Abridged_Tag_Word
    Logical_Mem_Write (size := 16) seg a
      (Runtime.concatBits (leftSize := 8) (rightSize := 8) reserved[44:37] tag)
  else if k == 5 then
    Logical_Mem_Write (size := 16) seg a
      (Runtime.concatBits (leftSize := 5) (rightSize := 11) reserved[36:32] (← get).FP87_FOP)
  else if k == 6 then
    Logical_Mem_Write (size := 64) seg a (← get).FP87_FIP
  else if k == 7 then
    Logical_Mem_Write (size := 64) seg a (← get).FP87_FDP
  else if k == 8 then
    let fcs : BitVec 16 ← do
      if (← CPUID_FCS_FDS_DEPRECATION) then X86.Helpers.Std.Bits.Zero 16 else pure (← get).FP87_FCS
    Logical_Mem_Write (size := 16) seg a fcs
  else if k == 9 then
    let fds : BitVec 16 ← do
      if (← CPUID_FCS_FDS_DEPRECATION) then X86.Helpers.Std.Bits.Zero 16 else pure (← get).FP87_FDS
    Logical_Mem_Write (size := 16) seg a fds
  else if decide (k ≤ 17) then
    putSt seg a (k-10)
  else if k == 18 then
    Logical_Mem_Write (size := 32) seg a (← get).FXSAVE_MXCSR_Mask
  else if k == 19 then
    Logical_Mem_Write (size := 32) seg a (← get).MXCSR
  else
    putXmm seg a (k-20)

noncomputable def action (seg : Segment) (p q : Address_Translation) (i : Fin 16)
    (k : Int) : Action Unit :=
  if enabled k then dispatch seg p q k (request (slot i) k).offset else pure ()

private theorem putTag (s : BusCpu) (seg : Segment) (a : Addr) :
    (do
      let tag ← FP87.Calculate_Abridged_Tag_Word
      Logical_Mem_Write (size := 16) seg a
        (Runtime.concatBits (leftSize := 8) (rightSize := 8) reserved[44:37] tag) : Action Unit).run s =
      (commitField seg (.store a (Runtime.concatBits (leftSize := 8) (rightSize := 8)
        reserved[44:37] (pack s.FP87_Tag_Word)))).run s := by
  refine (specM_bind_run _ _ (pack_run s)).trans ?_
  rfl

private theorem scalar_fields (h : Ready s seg) (u : BusCpu) (priv : u.CPL = 0)
    (i : Fin 16) (j : Fin 10) :
    (action seg (probeFirst u seg (slot i)) (probeLast u seg (slot i)) i j.val).run s =
      (commitField seg (field i j.val s)).run s := by
  finite_cases j <;>
    simp (config := {decide := true}) only [action,dispatch,field,↓reduceIte]
  · exact probe_first h u priv i
  · exact probe_last h u priv i
  · spec_bind_rfl; rfl
  · spec_bind_rfl; rfl
  · exact putTag s seg (request (slot i) 4).offset
  · spec_bind_rfl; rfl
  · spec_bind_rfl; rfl
  · spec_bind_rfl; rfl
  · rfl
  · rfl

private theorem action_fields (h : Ready s seg) (u : BusCpu) (priv : u.CPL = 0)
    (i : Fin 16) (k : Int) (hk : 0 ≤ k ∧ k ≤ 35) :
    (action seg (probeFirst u seg (slot i)) (probeLast u seg (slot i)) i k).run s =
      (commitField seg (field i k s)).run s := by
  by_cases small : k < 10
  · let j : Fin 10 := ⟨k.toNat,by omega⟩
    have e : k = (j.val : Int) := by dsimp [j]; omega
    rw [e]
    exact scalar_fields h u priv i j
  have en : enabled k = true := by simp [enabled,show k ≠ 8 by omega,show k ≠ 9 by omega]
  simp (disch := omega) only [action,en,dispatch,field,beq_iff_eq,decide_eq_true_eq,
    ↓reduceIte,ite_eq_right]
  split
  · exact putSt_run s seg _ _ (by omega)
  · split
    · spec_bind_rfl
      rfl
    · split
      · spec_bind_rfl
        rfl
      · exact putXmm_run s seg _ _ (by omega)

noncomputable def body (seg : Segment) (p q : Address_Translation) (i : Fin 16)
    (position : Int) (_ : PUnit) : Action (ForInStep PUnit) := do
  let k : Int := Runtime.Unsigned order[position * 6 +: 6]
  Runtime.assert (k ≤ 35)
  if (← Emulate_FXSAVE_Write_Enabled k true 3) then
    let r ← Emulate_FXSAVE_Write_Request k true (slot i) 64 reserved 0
    dispatch seg p q k r.offset
  pure (.yield ())

theorem body_run (h : Ready s seg) (u : BusCpu) (priv : u.CPL = 0) (i : Fin 16)
    (k : Int) (hk : 0 ≤ k ∧ k ≤ 35) :
    (body seg (probeFirst u seg (slot i)) (probeLast u seg (slot i)) i k ()).run s =
      (.ok (.yield ()),step i k s) := by
  obtain ⟨read,en,req,_⟩ := requests (slot i) k hk
  have run : (action seg (probeFirst u seg (slot i)) (probeLast u seg (slot i)) i k).run s =
      (.ok (),step i k s) := by
    exact (action_fields h u priv i k hk).trans (commit_run h (field_ok i k s hk))
  unfold body
  simp only [read,assert_of_true (decide_eq_true hk.2),pure_bind,en,req,liftM_ok]
  unfold action at run
  cases he : enabled k <;> simp only [he, Bool.false_eq_true, ↓reduceIte] at run ⊢
  · have eq : s = step i k s := (Prod.mk.inj run).2
    rw [← eq]
    rfl
  · refine (specM_bind_run _ _ run).trans ?_
    rfl

def runFields (i : Fin 16) (s : BusCpu) : BusCpu :=
  (Runtime.intRange 0 35).foldl (fun t k => step i k t) s

omit inst in
private theorem ite_bind {α β : Type} (c : Prop) [Decidable c] (x y : Action α) (f : α → Action β) :
    ((if c then x else y) >>= f) = (if c then x >>= f else y >>= f) := by
  split <;> rfl

private theorem as_loop (seg : Segment) (p q : Address_Translation) (i : Fin 16) :
    Emulate_FXSAVE_Write_Transfer true seg (slot i) 64 p q reserved 0 3 order =
    (do
      let _ ← forIn (Runtime.intRange 0 35) PUnit.unit (body seg p q i)
      pure ()) := by
  unfold body
  simp (config := {decide := true}) only [Emulate_FXSAVE_Write_Transfer,dispatch,
    putSt,putXmm,assert_of_true,↓reduceIte,ite_bind,bind_assoc,pure_bind]
  rfl

theorem transfer_run (h : Ready s seg) (u : BusCpu) (priv : u.CPL = 0) (i : Fin 16) :
    (Emulate_FXSAVE_Write_Transfer true seg (slot i) 64 (probeFirst u seg (slot i))
      (probeLast u seg (slot i)) reserved 0 3 order).run s = (.ok (),runFields i s) := by
  have loop := specM_forIn_foldl_run (Runtime.intRange 0 35)
    (body seg (probeFirst u seg (slot i)) (probeLast u seg (slot i)) i)
    (step i) (fun t => Ready t seg) s h
    (fun k hk _ ready => body_run ready u priv i k (in_loop hk))
    (fun k hk t ready => ready.next (field_ok i k t (in_loop hk)))
  rw [as_loop]
  refine (specM_bind_run _ _ loop).trans ?_
  rfl

end Kernel.Proofs.Direct.FxState.Save
