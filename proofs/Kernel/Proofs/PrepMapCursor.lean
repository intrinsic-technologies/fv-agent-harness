import Kernel.Proofs.PrepMapScan
import Kernel.Proofs.PrepMapHeader

namespace Kernel.Proofs.Direct.PrepMap
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {l : Loader} {w : InitialWorld} {env : PlatformEnv} {m : Ram}
variable {i : Nat} {e : Entry} {s : Scan} {p : Addr}

def remaining (l : Loader) (i : Nat) : BitVec 32 :=
  BitVec.ofNat 32 (24 * (l.entries.length - i))

theorem remaining_nat (h : l.Valid w env m) (i : Nat) :
    (remaining l i).toNat = 24 * (l.entries.length - i) := by
  have := (map_length h).2
  rw [remaining,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

theorem cursor_low (h : l.Valid w env m) (hi : i ≤ l.entries.length) :
    ((cursor l i).setWidth 32).toNat = l.map.toNat + 24*i := by
  have lim : l.map.toNat + 24*l.entries.length ≤ 0x40000000 :=
    LoaderSpan.safe_bound (LoaderSpan.map_ok h).1
  rw [BitVec.toNat_setWidth,cursor_nat h hi,Nat.mod_eq_of_lt (by omega)]

theorem cursor_wide (h : l.Valid w env m) (hi : i ≤ l.entries.length) :
    ((cursor l i).setWidth 32).setWidth 64 = cursor l i := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth,cursor_low h hi,← cursor_nat h hi]
  exact Nat.mod_eq_of_lt (cursor l i).isLt

theorem cursor_add (h : l.Valid w env m) (hi : i < l.entries.length) :
    ((cursor l i).setWidth 32 + 20 + 4).setWidth 64 = cursor l (i+1) := by
  rw [BitVec.add_assoc]
  have eq : (cursor l (i+1)).setWidth 32 = (cursor l i).setWidth 32 + (20+4) := by
    rw [cursor_next,BitVec.setWidth_add _ _ (by decide)]
    rfl
  rw [← eq]
  exact cursor_wide h hi

theorem cursor_end (h : l.Valid w env m) :
    (spanHi ⟨l.map,24*l.entries.length⟩).setWidth 64 = cursor l l.entries.length :=
  spanHi_wide (LoaderSpan.map_ok h).1

theorem record_room (h : l.Valid w env m) (hi : i < l.entries.length) :
    condHolds 7 (cmpSpec 20 (remaining l i + 0xfffffffc)) = false := by
  have small := (map_length h).2
  rw [PrepParams.cmp_ja,decide_eq_false_iff_not,BitVec.toNat_add,remaining_nat h]
  change ¬ (24*(l.entries.length-i) + 0xfffffffc) % 2^32 < 20
  have wrap : 24*(l.entries.length-i) + 0xfffffffc =
      24*(l.entries.length-i) - 4 + 2^32 := by omega
  rw [wrap, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  omega

theorem remaining_diff (h : l.Valid w env m) (hi : i ≤ l.entries.length) :
    (cursor l l.entries.length).setWidth 32 - (cursor l i).setWidth 32 =
      remaining l i := by
  have small := (map_length h).2
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub,cursor_low h (Nat.le_refl _),cursor_low h hi,remaining_nat h]
  have lim : l.map.toNat + 24*l.entries.length ≤ 0x40000000 :=
    LoaderSpan.safe_bound (LoaderSpan.map_ok h).1
  omega

theorem more_records (h : l.Valid w env m) (hi : i ≤ l.entries.length) :
    condHolds 7 (cmpSpec ((cursor l l.entries.length).setWidth 32)
      ((cursor l i).setWidth 32)) = decide (i < l.entries.length) := by
  rw [PrepParams.cmp_ja,cursor_low h (Nat.le_refl _),cursor_low h hi]
  rw [decide_eq_decide]
  omega

theorem short_tail (h : l.Valid w env m) (hi : i ≤ l.entries.length) :
    condHolds 2 (cmpSpec (remaining l i) 24) = decide (i = l.entries.length) := by
  rw [below,remaining_nat h]
  change decide (24*(l.entries.length-i) < 24) = _
  rw [decide_eq_decide]
  omega

def endAddr (e : Entry) := e.1.base + bump e.1.size

theorem Record.end_nat (read : Record m p e) :
    (endAddr e).toNat = e.1.base.toNat + e.1.size :=
  addr_sum _ _ read.fits

theorem Record.no_carry (read : Record m p e) :
    condHolds 2 (addSpec e.1.base (bump e.1.size)).2 = false := by
  have := read.fits
  change decide ((endAddr e).toNat ≠ e.1.base.toNat + (bump e.1.size).toNat) = false
  rw [read.end_nat,bump,addr_nat (by omega)]
  simp

theorem Record.nonzero (read : Record m p e) (af : Bool) :
    condHolds 4 (testSpec af (bump e.1.size) (bump e.1.size)) = false := by
  rw [PrepParams.test_je,beq_eq_false_iff_ne]
  intro eq
  have := read.fits
  have pos := read.pos
  have ne := congrArg BitVec.toNat eq
  rw [bump,addr_nat (by omega)] at ne
  change e.1.size = 0 at ne
  omega

theorem Scan.Seen.ordered_test (seen : Seen l i s) (atIndex : l.entries[i]? = some e) :
    condHolds 3 (cmpSpec e.1.base (bump s.last)) = true := by
  rw [atLeast,bump,addr_nat seen.lastBound,decide_eq_true_eq]
  exact seen.next (Nat.le_refl _) atIndex

theorem kind_test (e : Entry) :
    condHolds 5 (cmpSpec e.2.toBitVec 1) = decide (e.2 ≠ 1) := by
  rw [neq_branch]
  by_cases kind : e.2 = 1
  · rw [kind]
    decide
  · have ne : e.2.toBitVec ≠ 1 := fun eq => kind (UInt32.toBitVec_inj.mp eq)
    rw [beq_eq_false_iff_ne.mpr ne,decide_eq_true kind]
    rfl

theorem Record.next_last (read : Record m p e) (s : Scan) :
    endAddr e = bump (s.advance e).last := by
  apply BitVec.eq_of_toNat_eq
  rw [read.end_nat]
  have eq : (s.advance e).last = e.1.base.toNat + e.1.size := by
    unfold Scan.advance
    dsimp only
    split <;> rfl
  rw [eq,bump,addr_nat read.fits]

end Kernel.Proofs.Direct.PrepMap
