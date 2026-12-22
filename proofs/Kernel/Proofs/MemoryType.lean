import Kernel.Proofs.Mtrr
import Kernel.Proofs.WalkPermission

namespace Kernel.Proofs.Direct.Cache
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement
open scoped X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

def selector (t : Memory_Type) : BitVec 3 :=
  if t = .Memory_Type_Strong_Uncacheable then 3 else 0

variable {p : Addr} {w : Int} {t : Memory_Type}

theorem normal (hw : 46 ≤ w ∧ w ≤ 52) (atom : Bool) (smrr smask : Addr) (smm : Bool)
    (h : Range p t) :
    Emulate_Memory.Normal_Type (inputs w atom smrr smask smm) p (selector t) = .ok t := by
  unfold Emulate_Memory.Normal_Type
  refine Eq.trans (next _ _ (mtrr hw atom smrr smask smm h)) ?_
  have on : (c6iMetalMtrrDefType[11 +: 1] == 0) = false := rfl
  refine Eq.trans (no _ _ on) ?_
  dsimp only [inputs]
  cases h
  · rw [show c6iMetalPat[Runtime.Unsigned (selector .Memory_Type_Write_Back) * 8 +: 8] = (6 : BitVec 8) from rfl]
    rfl
  · rw [show c6iMetalPat[Runtime.Unsigned (selector .Memory_Type_Strong_Uncacheable) * 8 +: 8] = (0 : BitVec 8) from rfl]
    rfl

theorem select (hw : 46 ≤ w ∧ w ≤ 52) (atom : Bool) (smrr smask : Addr) (smm : Bool)
    (h : Range p t) :
    Emulate_Get_Memory_Type (inputs w atom smrr smask smm) p (selector t) =
    .ok ⟨false,t⟩ := by
  have ok : (Runtime.assert true : Check Unit) = .ok () := rfl
  unfold Emulate_Get_Memory_Type
  refine Eq.trans (next _ _ ok) ?_
  have cr : (Runtime.assert (Runtime.sliceInclusive (0x80010033 : Addr) 30 29 != 1) :
      Check Unit) = .ok () := rfl
  have cp : (Runtime.assert ((0x508 : Addr)[12 +: 1] == 0 and (0x508 : Addr)[15 +: 1] == 0) :
      Check Unit) = .ok () := rfl
  refine Eq.trans (next _ _ cr) ?_
  refine Eq.trans (next _ _ cp) ?_
  refine Eq.trans (next _ _ (hw_assert hw)) ?_
  refine Eq.trans (next _ _ (exp2 hw)) ?_
  refine Eq.trans (next _ _ (top hw h.size.2)) ?_
  have no_cache : strictAnd ((0x80010033 : Addr)[30 +: 1] == 1) atom = false := rfl
  refine Eq.trans (no _ _ no_cache) ?_
  have no_match : Emulate_Memory.SMRR_Matches 0x508 smrr smask p = .ok false := rfl
  refine Eq.trans (next _ _ no_match) ?_
  refine Eq.trans (no _ _ (show strictAnd false (!smm) = false from rfl)) ?_
  refine Eq.trans (no _ _ (show ((0x80010033 : Addr)[30 +: 1] == 1) = false from rfl)) ?_
  refine Eq.trans (no _ _ (show false = false from rfl)) ?_
  refine Eq.trans (next _ _ (normal hw atom smrr smask smm h)) ?_
  cases h <;> rfl

variable {σ : Type} {e : PlatformEnv}

theorem resolve [inst : Bindings] (s : X86.State σ)
    (hw : 46 ≤ w ∧ w ≤ 52) (atom : Bool) (smrr smask : Addr) (smm : Bool)
    (h : Range p t) :
    (Resolve_Memory_Type (inputs w atom smrr smask smm) p (selector t)).run s = (.ok t,s) := by
  unfold Resolve_Memory_Type
  rw [select hw atom smrr smask smm h]
  rfl

theorem get [inst : Bindings] (s : X86.State σ) (hf : Firmware s)
    (hinst : ∃ e : PlatformEnv, EnvValid c6iMetalLayout e ∧
      inst.processor = e.staticBindings.processor ∧ inst.memoryType = e.staticBindings.memoryType)
    (h : Range p t) :
    (Get_Memory_Type p (selector t)).run s = (.ok t,s) := by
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
  exact resolve s hw _ _ _ _ h

end Kernel.Proofs.Direct.Cache
