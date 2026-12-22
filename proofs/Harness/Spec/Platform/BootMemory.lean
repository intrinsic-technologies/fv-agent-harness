import Harness.Spec.KernelRun

/-! 0x1600000 is the start of the ENA DMA window, at the end of the boot table region. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
namespace JobChannel.HTTPS.Agent.Device
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Layout
open Harness.Spec.Runtime Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution Kernel.Spec.Guarantees Kernel.Spec.Statement

namespace Boot
variable {w : InitialWorld} {a p : BitVec 64} {m : Ram} {val : Option UInt8}

def Holds (a : BitVec 64) (v : Option UInt8) (m : Ram) : Prop := m[a]? = v

theorem keep_byte {x : UInt8} (ha : 0x1600000 ≤ a.toNat) (hp : p.toNat < 0x1600000)
    (h : Holds a val m) : Holds a val (PhysicalMemory.write m p x) := by
  have ne : p ≠ a := by intro e; subst p; omega
  simpa [Holds, PhysicalMemory.write, Std.ExtHashMap.getElem?_insert, ne] using h

theorem keep_fold {n : Nat} {f : ∀ i, i < n → Ram → Ram}
    (step : ∀ i hi r, Holds a val r → Holds a val (f i hi r)) (h : Holds a val m) :
    Holds a val (Nat.fold n f m) := by
  induction n with
  | zero => exact h
  | succ k ih =>
    rw [Nat.fold_succ]
    apply step k (Nat.lt_succ_self k)
    apply ih
    exact fun i hi => step i (Nat.lt_succ_of_lt hi)

theorem keep_list {α : Type} {xs : List α} {f : Ram → α → Ram}
    (step : ∀ r i, i ∈ xs → Holds a val r → Holds a val (f r i)) (h : Holds a val m) :
    Holds a val (xs.foldl f m) := by
  induction xs generalizing m with
  | nil => exact h
  | cons x xs ih =>
    exact ih (fun r i hi => step r i (List.mem_cons_of_mem _ hi)) (step m x List.mem_cons_self h)

theorem plus {n : Nat} (h : p.toNat+n ≤ 0x100000000) :
    (p + BitVec.ofNat 64 n).toNat = p.toNat+n := by
  simp only [BitVec.toNat_add,BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]

theorem keep16 {x : UInt16} (ha : 0x1600000 ≤ a.toNat) (hp : p.toNat+2 ≤ 0x1600000)
    (h : Holds a val m) : Holds a val (ramWriteU16 m p x) := by
  refine keep_byte ha ?_ (keep_byte ha (by omega) h)
  erw [plus (p := p) (n := 1) (by omega)]
  omega

theorem keep32 {x : UInt32} (ha : 0x1600000 ≤ a.toNat) (hp : p.toNat+4 ≤ 0x1600000)
    (h : Holds a val m) : Holds a val (ramWriteU32 m p x) := by
  refine keep16 ha ?_ (keep16 ha (by omega) h)
  erw [plus (p := p) (n := 2) (by omega)]
  omega

theorem keep64 {x : BitVec 64} (ha : 0x1600000 ≤ a.toNat) (hp : p.toNat+8 ≤ 0x1600000)
    (h : Holds a val m) : Holds a val (ramWriteU64 m p x) := by
  refine keep32 ha ?_ (keep32 ha (by omega) h)
  erw [plus (p := p) (n := 4) (by omega)]
  omega

theorem keep_bytes {x : ByteArray} (ha : 0x1600000 ≤ a.toNat)
    (hp : p.toNat+x.size ≤ 0x1600000) (h : Holds a val m) : Holds a val (ramWriteBytes m p x) := by
  refine keep_list (fun _ i hi => keep_byte ha ?_) h
  have := List.mem_range.mp hi
  rw [plus (by omega)]
  omega

theorem keep_zeros {n : Nat} (ha : 0x1600000 ≤ a.toNat)
    (hp : p.toNat+n ≤ 0x1600000) (h : Holds a val m) : Holds a val (ramWriteZeros m p n) := by
  refine keep_list (fun _ i hi => keep_byte ha ?_) h
  have := List.mem_range.mp hi
  rw [plus (by omega)]
  omega

theorem keep_pinned (hw : w.Valid)
    (ha : 0x1600000 ≤ a.toNat) (h : Holds a val m) (n : Nat) :
    Holds a val (installBootModules w 0x802000 n m).1 := by
  have len : w.elfController.size ≤ 0x180000 := hw.controllerElfValid.2.1
  unfold installBootModules
  dsimp only
  refine keep_zeros ha (by decide) (keep32 ha (by decide) (keep32 ha (by decide) ?_))
  refine keep_bytes ha ?_ (keep32 ha (by decide) (keep_zeros ha (by decide) h))
  change 0xd00000 + w.elfController.size ≤ 0x1600000
  omega

end Boot
end JobChannel.HTTPS.Agent.Device
