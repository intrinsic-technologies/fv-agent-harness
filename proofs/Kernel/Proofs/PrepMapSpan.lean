import Kernel.Proofs.PrepMapFacts
import Kernel.Proofs.Loop

namespace Kernel.Proofs.Direct.PrepMap
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

def spanLo (r : PhysRange) := r.base.setWidth 32
def spanLen (r : PhysRange) := BitVec.ofNat 32 r.size
def spanHi (r : PhysRange) := spanLen r + spanLo r

variable {r : PhysRange} {a : Addr} {n : Nat}

theorem spanLo_value (safe : SafeSpan r) : (spanLo r).toNat = r.base.toNat := by
  have := LoaderSpan.safe_bound safe
  rw [spanLo,BitVec.toNat_setWidth,Nat.mod_eq_of_lt (by omega)]

theorem spanLen_value (safe : SafeSpan r) : (spanLen r).toNat = r.size := by
  have := LoaderSpan.safe_bound safe
  rw [spanLen,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

theorem spanHi_value (safe : SafeSpan r) : (spanHi r).toNat = r.base.toNat + r.size := by
  have := LoaderSpan.safe_bound safe
  rw [spanHi,BitVec.toNat_add,spanLo_value safe,spanLen_value safe,Nat.mod_eq_of_lt (by omega),
    Nat.add_comm]

theorem spanLo_wide (safe : SafeSpan r) : (spanLo r).setWidth 64 = r.base := by
  have := LoaderSpan.safe_bound safe
  apply BitVec.setWidth_setWidth_eq_self
  change r.base.toNat < 2^32
  omega

theorem spanHi_wide (safe : SafeSpan r) : (spanHi r).setWidth 64 = r.base + bump r.size := by
  have := LoaderSpan.safe_bound safe
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth,spanHi_value safe,bump,addr_sum _ _ (by omega)]
  exact Nat.mod_eq_of_lt (by omega)

def Windows (r : PhysRange) : Prop :=
  condHolds 2 (cmpSpec (spanHi r) 0x9e001) = true ∨
  (condHolds 2 (cmpSpec (spanHi r) 0x9e001) = false ∧
   condHolds 2 (cmpSpec (spanLo r) 0x100000) = false ∧
   (condHolds 3 (cmpSpec (spanHi r) 0x200001) = false ∨
    (condHolds 3 (cmpSpec (spanHi r) 0x200001) = true ∧
     condHolds 2 (cmpSpec r.base 0x62b000) = false ∧
     (condHolds 2 (cmpSpec (spanHi r) 0x1200001) = true ∨
      (condHolds 2 (cmpSpec (spanHi r) 0x1200001) = false ∧
       condHolds 3 (cmpSpec (spanLo r) 0x21a00000) = true)))))

theorem below (x y : BitVec n) : condHolds 2 (cmpSpec x y) = decide (x.toNat < y.toNat) := rfl

theorem atLeast (x y : BitVec n) :
    condHolds 3 (cmpSpec x y) = decide (y.toNat ≤ x.toNat) := by
  change (!decide (x.toNat < y.toNat)) = _
  rw [← decide_not]
  simp only [Nat.not_lt]

theorem windows (safe : SafeSpan r) : Windows r := by
  have area := safe.2.2
  change r.base.toNat + r.size ≤ 0x9e000 ∨
    (0x100000 ≤ r.base.toNat ∧ r.base.toNat + r.size ≤ 0x200000) ∨
    (0x62b000 ≤ r.base.toNat ∧ r.base.toNat + r.size ≤ 0x1200000) ∨
    0x21a00000 ≤ r.base.toNat at area
  simp only [Windows,below,atLeast,spanLo_value safe,spanHi_value safe,BitVec.reduceToNat,
    decide_eq_true_eq,decide_eq_false_iff_not]
  omega

theorem nonempty (safe : SafeSpan r) (pos : 0 < r.size) (af : Bool) :
    condHolds 4 (testSpec af (spanLen r) (spanLen r)) = false := by
  change (spanLen r &&& spanLen r == 0) = false
  rw [BitVec.and_self]
  apply beq_eq_false_iff_ne.mpr
  intro eq
  have len := spanLen_value safe
  rw [eq] at len
  change 0 = r.size at len
  omega

theorem span_base_check (safe : SafeSpan r) (pos : 0 < r.size) :
    condHolds 2 (cmpSpec ((r.base + 0xffffffffc0000000#64).setWidth 32) 0xc0001000) = false := by
  have lo := safe.1
  have hi := LoaderSpan.safe_bound safe
  rw [below,decide_eq_false_iff_not,BitVec.setWidth_add _ _ (by decide)]
  change ¬ (spanLo r + 0xc0000000#32).toNat < 0xc0001000
  rw [BitVec.toNat_add,spanLo_value safe]
  change ¬ (r.base.toNat + 0xc0000000) % 2^32 < 0xc0001000
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem span_room_check (safe : SafeSpan r) :
    condHolds 2 (cmpSpec (0x40000000#32 - spanLo r) (spanLen r)) = false := by
  have hi := LoaderSpan.safe_bound safe
  rw [below,decide_eq_false_iff_not,BitVec.toNat_sub,spanLo_value safe,spanLen_value safe]
  change ¬ (2^32 - r.base.toNat + 0x40000000) % 2^32 < r.size
  omega

theorem info_base_check (safe : SafeSpan ⟨a,52⟩) :
    condHolds 3 (cmpSpec ((a + 0xffffffffc0000033#64).setWidth 32) 0xc0001033) = true := by
  have lo : 4096 ≤ a.toNat := safe.1
  have hi : a.toNat + 52 ≤ 0x40000000 := LoaderSpan.safe_bound safe
  rw [atLeast,decide_eq_true_eq,BitVec.setWidth_add _ _ (by decide)]
  change 0xc0001033 ≤ (spanLo ⟨a,52⟩ + 0xc0000033#32).toNat
  rw [BitVec.toNat_add,spanLo_value safe]
  change 0xc0001033 ≤ (a.toNat + 0xc0000033) % 2^32
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

end Kernel.Proofs.Direct.PrepMap
