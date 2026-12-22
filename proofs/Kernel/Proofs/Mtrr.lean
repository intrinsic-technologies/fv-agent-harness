import Kernel.Proofs.MemoryMask

namespace Kernel.Proofs.Direct.Cache
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement
open scoped X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
set_option pp.maxSteps 350

abbrev Check := Except (Runtime.Error Empty)
theorem next {α β : Type} {x : α} (a : Check α) (f : α → Check β) (h : a = .ok x) :
    (a >>= f) = f x := by rw [h]; rfl

variable {p : Addr} {w : Int} {t : Memory_Type}

theorem hw_assert (hw : 46 ≤ w ∧ w ≤ 52) :
    (Runtime.assert (strictAnd (decide (w ≥ 12)) (decide (w ≤ 52))) : Check Unit) = .ok () := by
  rw [decide_eq_true (by omega : w ≥ 12),decide_eq_true hw.2]
  rfl

theorem exp2 (hw : 46 ≤ w ∧ w ≤ 52) :
    Std.Integer.Exp 2 w = .ok (Int.ofNat (2^w.toNat)) := by
  rcases Walk.width_cases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem top (hw : 46 ≤ w ∧ w ≤ 52) (hp : p.toNat < 2^38) :
    (Runtime.assert (p &&& ~~~addressMask w == 0#64) : Check Unit) = .ok () := by
  rw [valid_address hp hw]
  rfl

theorem fixed (hp : 0x100000 ≤ p.toNat) :
    strictAnd (strictAnd (decide (Runtime.Unsigned p < 1048576)) true) true = false := by
  rw [decide_eq_false (by unfold Runtime.Unsigned; omega : ¬ Runtime.Unsigned p < 1048576)]
  rfl

abbrev Seen := Bool × Bool × Bool × Bool × Bool

def hits (w : Int) (p mask base : Addr) : Bool :=
  let compare_mask := mask &&& addressMask w &&& 0xfffffffffffff000#64
  strictAnd (mask[11 +: 1] == 1) (p &&& compare_mask == base &&& compare_mask)

def visit (w : Int) (p : Addr) (i : Int) (s : Seen) : Check (ForInStep Seen) := do
  let mask ← Runtime.Array.get (size := 256) c6iMetalMtrrMask i
  let base ← Runtime.Array.get (size := 256) c6iMetalMtrrBase i
  if hits w p mask base then
    let kind ← Emulate_Memory.Decode_MTRR base[7:0]
    return .yield (s.1 or kind == .Memory_Type_Strong_Uncacheable,
      s.2.1 or kind == .Memory_Type_Write_Combining,
      s.2.2.1 or kind == .Memory_Type_Write_Through,
      s.2.2.2.1 or kind == .Memory_Type_Write_Protected,
      s.2.2.2.2 or kind == .Memory_Type_Write_Back)
  else return .yield (s.1,s.2.1,s.2.2.1,s.2.2.2.1,s.2.2.2.2)

def seen (io : Bool) : Seen := (io,false,false,false,true)

theorem match_zero (hw : 46 ≤ w ∧ w ≤ 52) (hp : p.toNat < 2^38) :
    hits w p 0x00003f8000000800#64 6#64 = true := by
  unfold hits
  rw [(mask_equal hw).1]
  dsimp only
  rw [low_mask hp]
  rfl

theorem match_one (hw : 46 ≤ w ∧ w ≤ 52) (hp : p.toNat < 2^38) :
    hits w p 0x00003fff80000800#64 0x80000000#64 = true ↔ device p := by
  unfold hits
  rw [(mask_equal hw).2.1]
  change (p &&& 0x00003fff80000000#64 == 0x80000000#64) = true ↔ _
  exact beq_iff_eq.trans (io_mask hp)

theorem v0 (hw : 46 ≤ w ∧ w ≤ 52) (hp : p.toNat < 2^38) :
    visit w p 0 (false,false,false,false,false) = .ok (.yield (seen false)) := by
  unfold visit
  refine Eq.trans (next _ _ (x := 0x00003f8000000800#64) (by rfl)) ?_
  refine Eq.trans (next _ _ (x := 6#64) (by rfl)) ?_
  rw [match_zero hw hp]
  rfl

theorem v1 (hw : 46 ≤ w ∧ w ≤ 52) (hp : p.toNat < 2^38) (u : Bool)
    (hu : device p ↔ u = true) :
    visit w p 1 (seen false) = .ok (.yield (seen u)) := by
  unfold visit
  refine Eq.trans (next _ _ (x := 0x00003fff80000800#64) (by rfl)) ?_
  refine Eq.trans (next _ _ (x := 0x80000000#64) (by rfl)) ?_
  rw [Bool.eq_iff_iff.mpr ((match_one hw hp).trans hu)]
  cases u <;> rfl

theorem skip (w : Int) (p : Addr) (u : Bool) :
    forIn [2,3,4,5,6,7] (seen u) (visit w p) = .ok (seen u) := rfl

theorem visits (hw : 46 ≤ w ∧ w ≤ 52) (hp : p.toNat < 2^38) (u : Bool)
    (hu : device p ↔ u = true) :
    forIn [0,1,2,3,4,5,6,7] (false,false,false,false,false) (visit w p) = .ok (seen u) := by
  rw [List.forIn_cons,next _ _ (v0 hw hp)]
  dsimp only
  rw [List.forIn_cons,next _ _ (v1 hw hp u hu)]
  exact skip w p u

theorem no {α : Type} {c : Bool} (x y : α) (hc : c=false) : (if c then x else y) = y :=
  ite_eq_right (by simp [hc])

theorem mtrr (hw : 46 ≤ w ∧ w ≤ 52) (atom : Bool) (smrr smask : Addr) (smm : Bool)
    (h : Range p t) :
    Emulate_Memory.MTRR_Type (inputs w atom smrr smask smm) p = .ok t := by
  unfold Emulate_Memory.MTRR_Type
  refine Eq.trans (next _ _ (hw_assert hw)) ?_
  refine Eq.trans (next _ _ (exp2 hw)) ?_
  refine Eq.trans (next _ _ (top hw h.size.2)) ?_
  have on : (c6iMetalMtrrDefType[11 +: 1] == 0) = false := rfl
  have cap : ((0x508 : Addr)[8 +: 1] == 1) = true := rfl
  have fe : (c6iMetalMtrrDefType[10 +: 1] == 1) = true := rfl
  refine Eq.trans (no _ _ on) ?_
  have fx : (decide (Runtime.Unsigned p < 1048576) and
      (0x508 : Addr)[8 +: 1] == 1 and c6iMetalMtrrDefType[10 +: 1] == 1) = false := by
    rw [cap,fe]
    exact fixed h.size.1
  refine Eq.trans (no _ _ fx) ?_
  have ok : (Runtime.assert (decide (Runtime.Unsigned (Runtime.sliceInclusive (0x508 : Addr) 7 0) ≤ 10)) :
      Check Unit) = .ok () := rfl
  refine Eq.trans (next _ _ ok) ?_
  dsimp only [inputs]
  rw [show Runtime.intRange 0
      (Runtime.Unsigned (Runtime.sliceInclusive (0x508 : Addr) 7 0) - 1) = [0,1,2,3,4,5,6,7] by rfl]
  have hp := h.size.2
  cases h with
  | ram h =>
    refine Eq.trans (next _ _ (visits hw hp false (by simp [h.2.2]))) ?_
    rfl
  | io h =>
    refine Eq.trans (next _ _ (visits hw hp true (by simp [h]))) ?_
    rfl

end Kernel.Proofs.Direct.Cache
