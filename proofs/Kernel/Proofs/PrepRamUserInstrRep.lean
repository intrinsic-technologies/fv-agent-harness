import Kernel.Proofs.PrepRamUserInstrCount

namespace Kernel.Proofs.Direct.UserInstr.Strings
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec UserAccess
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 370000
set_option pp.maxSteps 500

variable {a : Int} {i : Fin 16} {s z : BusCpu} {act : Walk.Action Unit}

def positive (a : Int) (act : Walk.Action Unit) : Walk.Action Unit := do
  act
  decrement a
  checkCount a

def empty (a : Int) : Walk.Action Unit := do
  modify ({ · with Repeat_String_Operation := false })
  checkCount a

def Change.rep (d : Change) (a : Int) : Change := (d.downCX a).checked a
def Change.clear (d : Change) : Change := {d with again := false}

theorem empty_run (ha : AddressSize a) (d : Change) (z : BusCpu) :
    (empty a).run (d.apply z) = (.ok (),(d.clear.checked a).apply z) := by
  unfold empty
  refine (specM_bind_run (modify (fun t : BusCpu => { t with Repeat_String_Operation := false }) :
    Walk.Action Unit) _ (s := d.apply z) rfl).trans ?_
  exact checkCount_run ha d.clear z

theorem positive_ok (ha : AddressSize a) {d : Change} (ok : act.run z = (.ok (),d.apply z)) :
    (positive a act).run z = (.ok (),(d.rep a).apply z) := by
  unfold positive
  rw [specM_bind_run _ _ ok,specM_bind_run _ _ (downCX_apply ha d z)]
  exact checkCount_run ha _ z

theorem positive_error {e : UserAccess.Fault} {t : BusCpu} (err : act.run z = (.error e,t)) :
    (positive a act).run z = (.error e,t) := by
  unfold positive
  exact specM_bind_run_error _ _ err

variable [inst : Bindings]

open scoped X86.Runtime.Syntax in
noncomputable def repTail (a : Int) (width : Nat) (act : Walk.Action Unit) : Walk.Action Unit := do
  let n : Int := Runtime.Unsigned (← (do
    Runtime.assert (a ≤ 64)
    Runtime.assert (0 ≤ a)
    pure (Runtime.BitSlice.get (← RCX) 0 a)))
  if (n == 0) then
    modify ({ · with Repeat_String_Operation := false })
  else
    let stride : Int ← Get_Repeat_String_Stride width n
    for _i in Runtime.intRange (0 : Int) (stride - 1) do
      act
      Write_RCX (size := a) (← Std.Bits.Subtract_int (n := a) (← (do
        Runtime.assert (a ≤ 64)
        Runtime.assert (0 ≤ a)
        pure (Runtime.BitSlice.get (← RCX) 0 a))) 1)
  Repeat_String_Operation.assign (not (← Std.Bits.Is_Zero (size := a) (← (do
    Runtime.assert (a ≤ 64)
    Runtime.assert (0 ≤ a)
    pure (Runtime.BitSlice.get (← RCX) 0 a)))))

theorem repTail_run (hs : Prelude.UnitStringStride inst) (s : BusCpu) (ha : AddressSize a)
    (width : Nat) (act : Walk.Action Unit) :
    (repTail a width act).run s =
      (if count a (rcx.read s) == 0 then empty a else positive a act).run s := by
  unfold repTail
  simp only [assert_of_true ha.le,assert_of_true ha.ge,pure_bind,bind_assoc]
  rw [specM_bind_run _ _ (rcx_run s)]
  cases hc : (count a (rcx.read s) == 0) with
  | true =>
    unfold count at hc
    simp only [hc,↓reduceIte]
    unfold empty checkCount
    rfl
  | false =>
    have pos := count_pos hc
    unfold count at hc pos
    simp only [hc,Bool.false_eq_true,↓reduceIte]
    rw [specM_bind_run _ _ (getRepeatStringStride_run hs s width _ pos)]
    simp only [show Runtime.intRange 0 ((1 : Int) - 1) = [0] from rfl,List.forIn_cons,
      List.forIn_nil,bind_assoc,pure_bind,positive,decrement,checkCount]

theorem rep (hs : Prelude.UnitStringStride inst) (ha : AddressSize a)
    (width : Nat) (it : Iteration i s act) : Iteration i s (repTail a width act) := by
  have run (z : BusCpu) (v : Prefix.Variant i s z) :
      (repTail a width act).run z =
      (if count a (rcx.read s) == 0 then empty a else positive a act).run z := by
    obtain ⟨_,_,_,_,rfl⟩ := v
    exact repTail_run hs _ ha width act
  cases hc : (count a (rcx.read s) == 0) with
  | true =>
    have ok := unchanged s i
    refine ⟨.ok (),((initial s).clear.checked a),⟨ok.allowed,ok.flags,ok.stores⟩,?_⟩
    intro z v
    rw [run z v,hc,ite_eq_left rfl]
    have done := empty_run ha (initial s) z
    rwa [initial_apply v] at done
  | false =>
    obtain ⟨r,d,ok,step⟩ := it
    cases r with
    | ok _ =>
      refine ⟨.ok (),d.rep a,⟨ok.allowed,ok.flags,ok.stores⟩,?_⟩
      intro z v
      rw [run z v,hc,ite_eq_right Bool.false_ne_true]
      exact positive_ok ha (step z v)
    | error e =>
      refine ⟨.error e,d,ok,?_⟩
      intro z v
      rw [run z v,hc,ite_eq_right Bool.false_ne_true]
      exact positive_error (step z v)

end Kernel.Proofs.Direct.UserInstr.Strings
