import Kernel.Proofs.UserAccessLinear

namespace Kernel.Proofs.Direct.UserAccess
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

set_option hygiene false in
local macro "oversize " nb:num : tactic => `(tactic| (
  simp only [Int.cast_ofNat_Int, assert_of_true, Int.reduceLE, decide_true, ↓reduceIte, pure_bind,
    Int.reduceBEq, Bool.or_true, Bool.true_or, Nat.reduceDiv] at huge ⊢
  rw [specM_bind_run _ _ hg]
  refine (specM_bind_run _ _ (value := $nb) rfl).trans ?_
  refine (specM_bind_run _ _
    (value := BitVec.add (BitVec.sub ip s.RIP) (BitVec.ofNat 64 $nb)) rfl).trans ?_
  have over : X86.Runtime.Unsigned
      (BitVec.add (BitVec.sub ip s.RIP) (BitVec.ofNat 64 $nb)) > 15 := by
    change (↑(BitVec.add (BitVec.sub ip s.RIP) (BitVec.ofNat 64 $nb)).toNat : Int) > 15
    omega
  simp only [over, decide_true, ↓reduceIte]
  rfl))

theorem fetchGuard [Bindings] (s : BusCpu) (ip : Addr) (n : Nat)
    (width : n = 8 ∨ n = 16 ∨ n = 32 ∨ n = 64)
    (huge : 15 < (BitVec.add (BitVec.sub ip s.RIP) (BitVec.ofNat 64 (n / 8))).toNat) :
    (Mem_Fetch ip n).run s = (.error gp,s) := by
  have hg : (get : Walk.Action BusCpu).run s = (.ok s,s) := rfl
  unfold Mem_Fetch
  rw [accelerated_eq_self]
  unfold Mem_Fetch.source
  rcases width with rfl | rfl | rfl | rfl
  · oversize 1
  · oversize 2
  · oversize 4
  · oversize 8

end Kernel.Proofs.Direct.UserAccess
