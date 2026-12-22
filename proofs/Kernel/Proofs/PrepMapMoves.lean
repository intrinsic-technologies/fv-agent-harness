import Kernel.Proofs.PrepMapCursor

namespace Kernel.Proofs.Direct.PrepMap
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {l : Loader} {w : InitialWorld} {env : PlatformEnv} {m : Ram}
variable {i : Nat} {e : Entry} {s : Scan} {p : Addr}

def mark (b : Bool) : BitVec 32 := if b then 1 else 0

theorem move_conv (kind : e.2 = 1) (s : Scan) (af : Bool) :
    cmovSpec (condHolds 4 (testSpec af e.1.base e.1.base)) (bump s.conventional)
      (bump e.1.size) = bump (s.advance e).conventional := by
  rw [PrepParams.test_je]
  simp only [Scan.advance,kind,ite_true,cmovSpec,beq_iff_eq]
  split <;> rfl

theorem Record.move_low (read : Record m p e) (kind : e.2 = 1) (s : Scan) :
    cmovSpec (condHolds 3 (cmpSpec e.1.base 0x100001))
      (cmovSpec (condHolds 3 (cmpSpec (endAddr e) 0x40000000)) (mark s.low) 1)
      (mark s.low) = mark (s.advance e).low := by
  simp only [Scan.advance,kind,ite_true,cmovSpec,atLeast,read.end_nat,
    BitVec.reduceToNat,decide_eq_true_eq]
  split
  · rfl
  · split <;> rfl

theorem Record.move_high (read : Record m p e) (kind : e.2 = 1) (s : Scan) :
    cmovSpec (condHolds 3 (cmpSpec e.1.base 0x100000001))
      (cmovSpec (condHolds 7 (cmpSpec (endAddr e) 0x3fffffffff)) (mark s.high) 1)
      (mark s.high) = mark (s.advance e).high := by
  simp only [Scan.advance,kind,ite_true,cmovSpec,atLeast,PrepParams.cmp_ja,read.end_nat,
    BitVec.reduceToNat,decide_eq_true_eq]
  split
  · rfl
  · split <;> rfl

def DeviceClear (e : Entry) (top first : Addr) (cc : BitVec 4) (take : Bool) : Prop :=
  condHolds 7 (cmpSpec e.1.base top) = true ∨
  (condHolds 7 (cmpSpec e.1.base top) = false ∧
    condHolds cc (cmpSpec (endAddr e) first) = take)

theorem device_checks (h : l.Valid w env m) (atIndex : l.entries[i]? = some e)
    (kind : e.2 = 1) :
    DeviceClear e 0xa81fffff 0xa8000001 3 false ∧
    DeviceClear e 0xea600fff 0xea600001 2 true ∧
    DeviceClear e 0x22fffdffffff 0x22fffd000001 3 false := by
  have disjoint := usable h atIndex kind
  have read := record_at h atIndex
  simp only [DeviceClear,PrepParams.cmp_ja,atLeast,below,read.end_nat,
    BitVec.reduceToNat,decide_eq_true_eq,decide_eq_false_iff_not]
  omega

def MetadataClear (e : Entry) (r : PhysRange) : Prop :=
  condHolds 3 (cmpSpec e.1.base (r.base + bump r.size)) = true ∨
  (condHolds 3 (cmpSpec e.1.base (r.base + bump r.size)) = false ∧
    condHolds 2 (cmpSpec r.base (endAddr e)) = false)

theorem reserved_checks (h : l.Valid w env m) (atIndex : l.entries[i]? = some e)
    (kind : e.2 ≠ 1) :
    (condHolds 7 (cmpSpec e.1.base 0x3fffffff) = true ∨
      (condHolds 7 (cmpSpec e.1.base 0x3fffffff) = false ∧
       condHolds 7 (cmpSpec (endAddr e) 0x100000) = false)) ∧
    DeviceClear e 0x3fffffffff 0x100000001 3 false ∧
    MetadataClear e ⟨l.map,24*l.entries.length⟩ ∧ MetadataClear e ⟨l.info,52⟩ := by
  have disjoint := reserved h atIndex kind
  have read := record_at h atIndex
  have mp : (l.map + bump (24*l.entries.length)).toNat =
      l.map.toNat + 24*l.entries.length :=
    addr_sum _ _ (by
      have hi : l.map.toNat + 24*l.entries.length ≤ 0x40000000 :=
        LoaderSpan.safe_bound (LoaderSpan.map_ok h).1
      omega)
  have ip : (l.info + bump 52).toNat = l.info.toNat + 52 :=
    addr_sum _ _ (by
      have hi : l.info.toNat + 52 ≤ 0x40000000 :=
        LoaderSpan.safe_bound (LoaderSpan.info_ok h).1
      omega)
  simp only [DeviceClear,MetadataClear,PrepParams.cmp_ja,atLeast,below,read.end_nat,
    mp,ip,BitVec.reduceToNat,decide_eq_true_eq,decide_eq_false_iff_not]
  omega

end Kernel.Proofs.Direct.PrepMap
