import Kernel.Proofs.PrepMapRead
import Kernel.Proofs.PrepParamsBranches
import X86Proofs.Instructions.Not.Operation

namespace Kernel.Proofs.Direct.PrepMap
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1900000

variable {l : Loader} {w : InitialWorld} {env : PlatformEnv} {m : Ram} {a : Addr}

def InfoWindows (a : Addr) : Prop :=
  condHolds 2 (cmpSpec (a.setWidth 32) 0x9dfcd) = true ∨
  (condHolds 2 (cmpSpec (a.setWidth 32) 0x9dfcd) = false ∧
   (condHolds 2 (cmpSpec ((a+0xfffffffffff00000).setWidth 32) 0xfffcd) = true ∨
    (condHolds 2 (cmpSpec ((a+0xfffffffffff00000).setWidth 32) 0xfffcd) = false ∧
     ((condHolds 7 (cmpSpec (a.setWidth 32) 0x11fffcc) = false ∧
       condHolds 3 (cmpSpec a 0x62b000) = true) ∨
      (condHolds 7 (cmpSpec (a.setWidth 32) 0x11fffcc) = true ∧
       condHolds 3 (cmpSpec (a.setWidth 32) 0x21a00000) = true)))))

theorem info_windows (safe : SafeSpan ⟨a,52⟩) : InfoWindows a := by
  have area := safe.2.2
  have hi : a.toNat + 52 ≤ 0x40000000 := LoaderSpan.safe_bound safe
  change a.toNat + 52 ≤ 0x9e000 ∨
    (0x100000 ≤ a.toNat ∧ a.toNat + 52 ≤ 0x200000) ∨
    (0x62b000 ≤ a.toNat ∧ a.toNat + 52 ≤ 0x1200000) ∨
    0x21a00000 ≤ a.toNat at area
  have lo : (a.setWidth 32).toNat = a.toNat := spanLo_value safe
  have mid : ((a+0xfffffffffff00000).setWidth 32).toNat =
      (a.toNat + 0xfff00000) % 2^32 := by
    rw [BitVec.setWidth_add _ _ (by decide),BitVec.toNat_add,lo]
    rfl
  simp only [InfoWindows,below,atLeast,PrepParams.cmp_ja,lo,mid,BitVec.reduceToNat,
    decide_eq_true_eq,decide_eq_false_iff_not]
  omega

theorem info_end (a : Addr) :
    (a+52).setWidth 32 = spanHi ⟨a,52⟩ := by
  rw [BitVec.setWidth_add _ _ (by decide),BitVec.add_comm]
  rfl

theorem aligned32 (a : Addr) (h : a.toNat % 4 = 0) :
    a.setWidth 32 &&& 3 = 0 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and,BitVec.toNat_setWidth]
  change a.toNat % 2^32 &&& (2^2-1) = 0
  rw [Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem info_align (h : l.Valid w env m) (af : Bool) :
    condHolds 5 (andSpec af (l.info.setWidth 32) 3).2 = false := by
  change (!(l.info.setWidth 32 &&& 3 == 0)) = false
  rw [aligned32 _ h.mbiHeader.1]
  rfl

theorem mods_align (h : l.Valid w env m) (af : Bool) :
    condHolds 5 (testSpec af (l.mods.setWidth 8) 3) = false := by
  change (!(l.mods.setWidth 8 &&& 3 == 0)) = false
  have eq := congrArg (BitVec.setWidth 8) (aligned32 _ h.mbiHeader.2.1)
  generalize l.mods = a at eq ⊢
  bv_kernel

theorem flag_test (h : Header l m) (af : Bool) :
    condHolds 5 (testSpec af ((notSpec (memLoad m l.info 32)).setWidth 8) 0x4c) =
      false := by
  have mask := h.flags
  change (!((~~~(memLoad m l.info 32)).setWidth 8 &&& 0x4c == 0)) = false
  generalize memLoad m l.info 32 = flags at mask ⊢
  bv_kernel

theorem count_check (h : l.Valid w env m) :
    condHolds 5 (cmpSpec ((bump l.sources.length + 0xfffffffffffffffc).setWidth 32) 0) = false := by
  rw [count h] <;> decide

theorem map_size_check (h : l.Valid w env m) :
    condHolds 7 (cmpSpec (spanLen ⟨l.map,24*l.entries.length⟩) 0x1000) = false := by
  rw [PrepParams.cmp_ja,spanLen_value (LoaderSpan.map_ok h).1,decide_eq_false_iff_not]
  exact Nat.not_lt.mpr (map_length h).2

theorem map_diff (l : Loader) :
    spanHi ⟨l.map,24*l.entries.length⟩ - spanLo ⟨l.map,24*l.entries.length⟩ =
      spanLen ⟨l.map,24*l.entries.length⟩ := by
  rw [spanHi,BitVec.add_sub_cancel]

theorem map_positive (h : l.Valid w env m) :
    condHolds 6 (subSpec (spanHi ⟨l.map,24*l.entries.length⟩)
      (spanLo ⟨l.map,24*l.entries.length⟩)).2 = false := by
  have safe := (LoaderSpan.map_ok h).1
  have pos := (map_length h).1
  change condHolds 6 (cmpSpec (spanHi ⟨l.map,24*l.entries.length⟩)
    (spanLo ⟨l.map,24*l.entries.length⟩)) = false
  rw [PrepParams.cmp_jbe,spanHi_value safe,spanLo_value safe,
    decide_eq_false_iff_not]
  change ¬ l.map.toNat + 24*l.entries.length ≤ l.map.toNat
  omega

theorem map_first_record (h : l.Valid w env m) :
    condHolds 3 (cmpSpec (spanLen ⟨l.map,24*l.entries.length⟩) 24) = true := by
  rw [atLeast,spanLen_value (LoaderSpan.map_ok h).1,decide_eq_true_eq]
  change 24 ≤ 24*l.entries.length
  have pos := (map_length h).1
  omega

end Kernel.Proofs.Direct.PrepMap
