import Kernel.Proofs.MemoryType

namespace Kernel.Proofs.Direct.PrepRam
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement
open scoped X86.Machine.Hardware
open scoped X86.Runtime.Syntax
open Cache (inputs selector next hw_assert exp2 top no Firmware get_inputs)
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

variable {p : Addr} {w : Int}

theorem slots {i : Int} (h : 0 ≤ i ∧ i < 8) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega

theorem fixedMtrr (hw : 46 ≤ w ∧ w ≤ 52) (atom : Bool) (smrr smask : Addr) (smm : Bool)
    (h : p.toNat < 0xa0000) :
    Emulate_Memory.MTRR_Type (inputs w atom smrr smask smm) p = .ok .Memory_Type_Write_Back := by
  unfold Emulate_Memory.MTRR_Type
  refine Eq.trans (next _ _ (hw_assert hw)) ?_
  refine Eq.trans (next _ _ (exp2 hw)) ?_
  refine Eq.trans (next _ _ (top hw (show p.toNat < 2^38 by omega))) ?_
  have on : (c6iMetalMtrrDefType[11 +: 1] == 0) = false := rfl
  refine Eq.trans (no _ _ on) ?_
  have fx : (decide (Runtime.Unsigned p < 1048576) and
      (0x508 : Addr)[8 +: 1] == 1 and c6iMetalMtrrDefType[10 +: 1] == 1) = true := by
    rw [decide_eq_true (by unfold Runtime.Unsigned; omega : Runtime.Unsigned p < 1048576)]
    rfl
  refine Eq.trans (ite_eq_left fx) ?_
  have bounds : 0 ≤ Runtime.Unsigned p ∧ Runtime.Unsigned p < 655360 := by
    unfold Runtime.Unsigned
    omega
  by_cases ha : Runtime.Unsigned p < 524288
  · simp only [decide_eq_true ha, ↓reduceIte,
      stdPositiveDivide_eq_pure bounds.1 (by decide : (0 : Int) < 65536), pure_bind]
    generalize hi : Runtime.Unsigned p / 65536 = i
    dsimp only [inputs]
    rcases slots (i := i) (by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp (config := {decide := true}) only [assert_of_true, arrayGet_eq_pure, pure_bind] <;>
      first | rfl | decide +kernel
  · have hb : Runtime.Unsigned p < 786432 := by omega
    have hc : 0 ≤ Runtime.Unsigned p - 524288 := by omega
    have hd : (Runtime.Unsigned p - 524288) / 131072 = 0 := by omega
    have he : 0 ≤ (Runtime.Unsigned p - 524288) / 16384 := by omega
    simp only [decide_eq_false ha, Bool.false_eq_true, decide_eq_true hb, ↓reduceIte,
      stdPositiveDivide_eq_pure hc (by decide : (0 : Int) < 131072),
      stdPositiveDivide_eq_pure hc (by decide : (0 : Int) < 16384),
      stdPositiveRemainder_eq_pure he (by decide : (0 : Int) < 8), hd, pure_bind]
    generalize hi : (Runtime.Unsigned p - 524288) / 16384 % 8 = i
    dsimp only [inputs]
    rcases slots (i := i) (by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp (config := {decide := true}) only [assert_of_true, arrayGet_eq_pure, pure_bind] <;>
      first | rfl | decide +kernel

theorem fixedNormal (hw : 46 ≤ w ∧ w ≤ 52) (atom : Bool) (smrr smask : Addr) (smm : Bool)
    (h : p.toNat < 0xa0000) :
    Emulate_Memory.Normal_Type (inputs w atom smrr smask smm) p (selector .Memory_Type_Write_Back) = .ok .Memory_Type_Write_Back := by
  unfold Emulate_Memory.Normal_Type
  refine Eq.trans (next _ _ (fixedMtrr hw atom smrr smask smm h)) ?_
  have on : (c6iMetalMtrrDefType[11 +: 1] == 0) = false := rfl
  refine Eq.trans (no _ _ on) ?_
  dsimp only [inputs]
  rw [show c6iMetalPat[Runtime.Unsigned (selector .Memory_Type_Write_Back) * 8 +: 8] = (6 : BitVec 8) from rfl]
  rfl

theorem fixedSelect (hw : 46 ≤ w ∧ w ≤ 52) (atom : Bool) (smrr smask : Addr) (smm : Bool)
    (h : p.toNat < 0xa0000) :
    Emulate_Get_Memory_Type (inputs w atom smrr smask smm) p (selector .Memory_Type_Write_Back) =
    .ok ⟨false,.Memory_Type_Write_Back⟩ := by
  have ok : (Runtime.assert true : Cache.Check Unit) = .ok () := rfl
  unfold Emulate_Get_Memory_Type
  refine Eq.trans (next _ _ ok) ?_
  have cr : (Runtime.assert (Runtime.sliceInclusive (0x80010033 : Addr) 30 29 != 1) :
      Cache.Check Unit) = .ok () := rfl
  have cp : (Runtime.assert ((0x508 : Addr)[12 +: 1] == 0 and (0x508 : Addr)[15 +: 1] == 0) :
      Cache.Check Unit) = .ok () := rfl
  refine Eq.trans (next _ _ cr) ?_
  refine Eq.trans (next _ _ cp) ?_
  refine Eq.trans (next _ _ (hw_assert hw)) ?_
  refine Eq.trans (next _ _ (exp2 hw)) ?_
  refine Eq.trans (next _ _ (top hw (show p.toNat < 2^38 by omega))) ?_
  have no_cache : strictAnd ((0x80010033 : Addr)[30 +: 1] == 1) atom = false := rfl
  refine Eq.trans (no _ _ no_cache) ?_
  have no_match : Emulate_Memory.SMRR_Matches 0x508 smrr smask p = .ok false := rfl
  refine Eq.trans (next _ _ no_match) ?_
  refine Eq.trans (no _ _ (show strictAnd false (!smm) = false from rfl)) ?_
  refine Eq.trans (no _ _ (show ((0x80010033 : Addr)[30 +: 1] == 1) = false from rfl)) ?_
  refine Eq.trans (no _ _ (show false = false from rfl)) ?_
  refine Eq.trans (next _ _ (fixedNormal hw atom smrr smask smm h)) ?_
  rfl

variable {σ : Type} {e : PlatformEnv}

theorem fixedResolve [inst : Bindings] (s : X86.State σ)
    (hw : 46 ≤ w ∧ w ≤ 52) (atom : Bool) (smrr smask : Addr) (smm : Bool)
    (h : p.toNat < 0xa0000) :
    (Resolve_Memory_Type (inputs w atom smrr smask smm) p (selector .Memory_Type_Write_Back)).run s = (.ok .Memory_Type_Write_Back,s) := by
  unfold Resolve_Memory_Type
  rw [fixedSelect hw atom smrr smask smm h]
  rfl

theorem fixedGet [inst : Bindings] (s : X86.State σ) (hf : Firmware s)
    (hinst : ∃ e : PlatformEnv, EnvValid c6iMetalLayout e ∧
      inst.processor = e.staticBindings.processor ∧ inst.memoryType = e.staticBindings.memoryType)
    (h : p.toNat < 0xa0000) :
    (Get_Memory_Type p (selector .Memory_Type_Write_Back)).run s = (.ok .Memory_Type_Write_Back,s) := by
  obtain ⟨e,he,proc,mt⟩ := hinst
  have mem := memory_features he s
  rw [← proc] at mem
  obtain ⟨hl,a,b,c,d,hr,hm,hp⟩ := mem
  have hw : Walk.Width inst := by
    unfold Walk.Width
    rw [proc]
    exact ⟨he.1.2.1,he.1.2.2.1⟩
  have hi := get_inputs s hf hw (mt.trans he.1.2.2.2.2.2.1) hl hr hm hp
  unfold Get_Memory_Type
  spec_bind_with hi
  exact fixedResolve s hw _ _ _ _ h

end Kernel.Proofs.Direct.PrepRam
