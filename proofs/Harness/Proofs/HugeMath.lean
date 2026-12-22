import Harness.Proofs.HybridWalk
import Harness.Spec.Startup
import Harness.Proofs.FamilyChoice

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.Low.VmClock
open Harness.Spec.Runtime Kernel.Spec.Layout Kernel.Spec.PageTable

variable {s : Fin 16} {i : Nat} {v : BitVec 64}

def hugeIndex (v : BitVec 64) := (v.toNat - hugeVaBase) / hugePageSize
def hugeVaAt (i : Nat) := BitVec.ofNat 64 (hugeVaBase + i * hugePageSize)
def hugePde (s : Fin 16) (i : Nat) :=
  c6iMetalLayout.slotPml4 s + 0x23000 + BitVec.ofNat 64 (8*i)
def hugePhys (s : Fin 16) (i : Nat) :=
  c6iMetalLayout.slotBase s + BitVec.ofNat 64 (userWindowSize + i * hugePageSize)

instance (s : Fin 16) (v : Nat) : Decidable (hugeVa s v) := by
  unfold hugeVa
  infer_instance

theorem hugeSlot32 (s : Fin 16) :
    (BitVec.ofInt 32 ((((Roles.procAddr s - 0x20d210) >>> 4).setWidth 32).toInt *
      (0xb823ee09#32).toInt)).setWidth 64 = BitVec.ofNat 64 s.val := by
  revert s
  decide +kernel

def availablePages (sz : BitVec 64) : BitVec 64 := (sz + 0xfffffffffc000000) >>> 21

theorem hugeSize (s : Fin 16) :
    0x4000001 ≤ (BitVec.ofNat 64 (c6iMetalLayout.slotSize s)).toNat ∧
    (let n := availablePages (BitVec.ofNat 64 (c6iMetalLayout.slotSize s))
     (if n.toNat < 0x4000 then n else 0x4000) = BitVec.ofNat 64 (Hybrid.hugePages s)) ∧
    BitVec.ofNat 64 (Hybrid.hugePages s) <<< 21 = BitVec.ofNat 64 (hugeBytes s) := by
  revert s
  decide +kernel

theorem hugeVaNat (bd : i ≤ 16384) :
    (hugeVaAt i).toNat = hugeVaBase + i * hugePageSize := by
  unfold hugeVaAt hugeVaBase hugePageSize
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem hugeVaIndex (bd : i ≤ 16384) : hugeIndex (hugeVaAt i) = i := by
  rw [hugeIndex,hugeVaNat bd,Nat.add_sub_cancel_left]
  exact Nat.mul_div_cancel i (by decide)

theorem hugeInRange (bd : i < Hybrid.hugePages s) : hugeVa s (hugeVaAt i).toNat := by
  rw [Hybrid.huge_index]
  have lt := Nat.le_trans (Nat.le_of_lt bd) (Hybrid.hugePages_le s)
  constructor
  · rw [hugeVaNat lt]
    exact Nat.le_add_right _ _
  · change hugeIndex (hugeVaAt i) < Hybrid.hugePages s
    rw [hugeVaIndex lt]
    exact bd

theorem hugeBaseTest (v : BitVec 64) :
    v >>> 33 = 0 ↔ v.toNat < hugeVaBase := by
  rw [← BitVec.toNat_inj,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
  change v.toNat / 8589934592 = 0 ↔ v.toNat < 8589934592
  omega

theorem hugeDisplacement (lo : hugeVaBase ≤ v.toNat) :
    (v + 0xfffffffe00000000) >>> 21 = BitVec.ofNat 64 (hugeIndex v) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,BitVec.toNat_add,BitVec.toNat_ofNat]
  have hi := v.isLt
  unfold hugeIndex hugePageSize
  unfold hugeVaBase at *
  change (v.toNat + 18446744065119617024) % 2^64 / 2^21 =
    (v.toNat - 8589934592) / 2097152 % 2^64
  omega

theorem hugeBelow (s : Fin 16) (v : BitVec 64) :
    (BitVec.ofNat 64 (hugeIndex v)).toNat < (BitVec.ofNat 64 (Hybrid.hugePages s)).toNat ↔
      hugeIndex v < Hybrid.hugePages s := by
  have := Hybrid.hugePages_le s
  have := v.isLt
  unfold hugeIndex hugePageSize
  rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat]
  omega

theorem hugePdeEq (ok : hugeVa s v.toNat) :
    hugePde s (hugeIndex v) = Hybrid.entryAddr s v.toNat := by
  rw [Hybrid.entryAddr,ite_eq_right (Hybrid.huge_not_base ok)]
  rfl

theorem hugePdeBounds (s : Fin 16) (bd : i < 16384) :
    (hugePde s i).toNat = (c6iMetalLayout.slotPml4 s).toNat + 0x23000 + 8*i ∧
    0x1a00000 ≤ (hugePde s i).toNat ∧ (hugePde s i).toNat + 8 ≤ 0x21a00000 := by
  have lim : 0x1a00000 ≤ (c6iMetalLayout.slotPml4 s).toNat ∧
      (c6iMetalLayout.slotPml4 s).toNat + 0x48000 ≤ 0x2090000 :=
    c6iMetalLayout_slotTables.2.2.2.2.1 s
  unfold hugePde
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have eq : (c6iMetalLayout.slotPml4 s + 0x23000).toNat =
      (c6iMetalLayout.slotPml4 s).toNat + 0x23000 := Hybrid.addrNat s 0x23000 (by decide)
  rw [eq]
  omega

theorem hugePhysBounds (bd : i < Hybrid.hugePages s) :
    (hugePhys s i).toNat = (c6iMetalLayout.slotBase s).toNat + userWindowSize + i * hugePageSize ∧
    hugePageInside s (hugePhys s i) ∧ 2^32 ≤ (hugePhys s i).toNat ∧
    (hugePhys s i).toNat + hugePageSize ≤ 2^38 := by
  have lim := c6iMetalLayout_slotBounds s
  unfold hugePageInside
  simp only [LayoutConfig.slotRange] at lim ⊢
  unfold Hybrid.hugePages hugePageSize userWindowSize at bd
  unfold hugePhys hugePageSize userWindowSize
  rw [BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

end JobChannel.HTTPS.Agent.Low.VmClock
