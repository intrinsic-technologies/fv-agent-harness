import Kernel.Proofs.NanoTimeOrigin
import Kernel.Proofs.UserMapRunAccess
import Kernel.Proofs.PrepMemoryExit

namespace Kernel.Proofs.Direct.SlotModel.ProcessClock
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.PageTable Kernel.Proofs.Direct.UserCopy.Leaf
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {m : Ram} {i : Fin 16} {va stop pa : Addr} {wr w huge : Bool} {len : Nat}

private theorem window {n : Nat} (hit : userByteAddress m i n w pa) :
    (0x100000000 ≤ n ∧ n < 0x104000000) ∨ (0x200000000 ≤ n ∧ n < (cap i).toNat) := by
  unfold userByteAddress at hit
  split at hit
  · exact .inl ⟨hit.2.1,hit.2.2.1⟩
  · have size : ∀ s : Fin 16, (cap s).toNat = hugeVaBase + hugeBytes s := by decide +kernel
    rw [size]
    exact .inr hit.2.1
  · contradiction

private theorem smallMask (a b : Addr) (wr : Bool) (low : a.toNat + 8 ≤ 2^30)
    (word : WordAt m a (b ||| 0x67)) : denied false wr m a = false := by
  rw [denied,PrepMemory.low_dword _ _ low,word.read]
  cases wr <;> simp only [Direct.UserCopy.mask,Bool.false_eq_true,ite_false,ite_true] <;> bv_kernel

private theorem largeMask (a b : Addr) (wr : Bool) (low : a.toNat + 8 ≤ 2^30)
    (word : WordAt m a (b ||| 0xe7)) : denied true wr m a = false := by
  rw [denied,PrepMemory.low_dword _ _ low,word.read]
  cases wr <;> simp only [Direct.UserCopy.mask,Bool.false_eq_true,ite_false,ite_true] <;> bv_kernel

private theorem smallCheck (tree : UserState.Tree m i) (hit : userByteAddress m i va.toNat w pa)
    (lo : origin false ≤ va.toNat) (lt : va.toNat < stop.toNat)
    (hi : stop.toNat ≤ limit false) (wr : Bool) :
    denied false wr m (address false i (page false va)) = false := by
  have small : UserMap.Small va := ⟨lo,Nat.lt_of_lt_of_le lt hi⟩
  rw [small_addr small (page_bounds lo lt hi)]
  rcases tree.leaf4K (UserMap.dir va) (UserMap.idx va) small.dir_lt with empty | word
  · unfold userByteAddress at hit
    rw [small.hole tree.holds empty] at hit
    exact False.elim hit
  have low := (SlotMap.cell_geometry i (p := 3+(UserMap.dir va).val)
    (by have := small.dir_lt; omega) (UserMap.idx va)).2
  exact smallMask _ _ wr (Nat.le_trans low (by decide)) word

private theorem largeCheck (tree : UserState.Tree m i) (hit : userByteAddress m i va.toNat w pa)
    (lo : origin true ≤ va.toNat) (lt : va.toNat < stop.toNat)
    (hi : stop.toNat ≤ (cap i).toNat) (wr : Bool) :
    denied true wr m (address true i (page true va)) = false := by
  have big : UserMap.Large i va := by
    refine ⟨lo,?_⟩
    rw [cap_eq] at hi
    have lower : 0x200000000 ≤ va.toNat := lo
    simp only [UserMap.largeIndex,hugeVaBase,hugePageSize] at hi ⊢
    omega
  rw [large_addr big (page_bounds lo lt (Nat.le_trans hi (cap_limit i)))]
  rcases tree.leaf2M (UserMap.largeDir va) (UserMap.largeIdx va) big.dir_lt with empty | word
  · unfold userByteAddress at hit
    rw [big.hole tree.holds empty] at hit
    exact False.elim hit
  have low := (SlotMap.cell_geometry i (p := 35+UserMap.largeDir va)
    (by have := big.dir_lt; omega) (UserMap.largeIdx va)).2
  exact largeMask _ _ wr (Nat.le_trans low (by decide)) word.2

private theorem permitted (lt : va.toNat < stop.toNat)
    (probe : ∀ a : Addr, va.toNat ≤ a.toNat → a.toNat < stop.toNat →
      denied huge wr m (address huge i (page huge a)) = false) :
    Permitted huge wr m i (page huge va) stop := by
  intro p start last aligned
  have touch : ∃ a : Addr, va.toNat ≤ a.toNat ∧ a.toNat < stop.toNat ∧ page huge a = p := by
    rw [page_nat] at start
    by_cases le : va.toNat ≤ p.toNat
    · refine ⟨p,le,last,BitVec.eq_of_toNat_eq ?_⟩
      rw [page_nat]
      cases huge <;> simp only [stride,Bool.false_eq_true,ite_false,ite_true] at aligned ⊢ <;> omega
    · refine ⟨va,Nat.le_refl _,lt,BitVec.eq_of_toNat_eq ?_⟩
      rw [page_nat]
      cases huge <;> simp only [stride,Bool.false_eq_true,ite_false,ite_true] at aligned start ⊢ <;> omega
  obtain ⟨a,first,before,rfl⟩ := touch
  exact probe a first before

private theorem interval {v top : Nat} (pos : 0 < len) (bound : top ≤ 0xa00000000)
    (bytes : ∀ d < len, (0x100000000 ≤ v+d ∧ v+d < 0x104000000) ∨
      (0x200000000 ≤ v+d ∧ v+d < top)) :
    v + len < 2^64 ∧ ((0x100000000 ≤ v ∧ v + len ≤ 0x104000000) ∨
      (0x200000000 ≤ v ∧ v + len ≤ top)) := by
  have first := bytes 0 pos
  have last := bytes (len-1) (by omega)
  refine ⟨by omega,?_⟩
  by_cases v + len ≤ 0x104000000
  · omega
  by_cases v < 0x104000000
  · have gap := bytes (0x104000000 - v) (by omega)
    omega
  omega

private theorem covered (tree : UserState.Tree m i)
    (bytes : ∀ d < len, ∃ w p, userByteAddress m i (va.toNat+d) w p) (wr : Bool)
    (lt : va.toNat < stop.toNat) (endpt : stop.toNat = va.toNat + len)
    (range : (origin false ≤ va.toNat ∧ stop.toNat ≤ limit false) ∨
      (origin true ≤ va.toNat ∧ stop.toNat ≤ (cap i).toNat)) :
    Direct.UserCopy.Leaf.Allowed m wr i va stop := by
  have allBytes (a : Addr) (l : va.toNat ≤ a.toNat) (h : a.toNat < stop.toNat) :
      ∃ w p, userByteAddress m i a.toNat w p := by
    obtain ⟨w,p,hit⟩ := bytes (a.toNat - va.toNat) (by omega)
    rw [Nat.add_sub_of_le l] at hit
    exact ⟨w,p,hit⟩
  rcases range with ⟨small,hi⟩ | ⟨big,hi⟩
  · refine .inl ⟨small,hi,permitted lt ?_⟩
    intro a l h
    obtain ⟨_,_,hit⟩ := allBytes a l h
    exact smallCheck tree hit (Nat.le_trans small l) h hi wr
  · refine .inr ⟨big,hi,permitted lt ?_⟩
    intro a l h
    obtain ⟨_,_,hit⟩ := allBytes a l h
    exact largeCheck tree hit (Nat.le_trans big l) h hi wr

theorem allowedOfBytes (tree : UserState.Tree m i) (pos : 0 < len)
    (bytes : ∀ d < len, ∃ w p, userByteAddress m i (va.toNat+d) w p) (wr : Bool) :
    va.toNat + len < 2^64 ∧ Direct.UserCopy.Leaf.Allowed m wr i va (va + BitVec.ofNat 64 len) := by
  obtain ⟨fit,range⟩ := interval (v := va.toNat) pos (cap_limit i) (by
    intro d hd
    obtain ⟨_,_,hit⟩ := bytes d hd
    exact window hit)
  have endpt := addr_sum va len fit
  refine ⟨fit,covered tree bytes wr (by omega) endpt ?_⟩
  rw [endpt]
  exact range

theorem allowedIff (tree : UserState.Tree m i) (pos : 0 < len) (wr : Bool) :
    (va.toNat + len < 2^64 ∧ Direct.UserCopy.Leaf.Allowed m wr i va (va + BitVec.ofNat 64 len)) ↔
      ∀ d < len, ∃ w p, userByteAddress m i (va.toNat+d) w p ∧ (wr = true → w = true) := by
  constructor
  · rintro ⟨fit,ok⟩ d hd
    have last := addr_sum va len fit
    have atD := addr_sum va d (by omega)
    refine ⟨true,UserMap.translatePA m i (va + BitVec.ofNat 64 d),?_,fun _ => rfl⟩
    rw [← atD]
    exact ok.byte tree (by omega) (by omega)
  · exact fun bytes => allowedOfBytes tree pos
      (fun d hd => by obtain ⟨w,p,h,_⟩ := bytes d hd; exact ⟨w,p,h⟩) wr

theorem faultInaccessible (tree : UserState.Tree m i) (fault : ¬ NanoTime.Sys.Accepts m i va) :
    ¬ ∀ d < 16, ∃ w p, userByteAddress m i (va.toNat+d) w p ∧ (true = true → w = true) :=
  fun h => fault ((allowedIff (va := va) (len := 16) tree (by decide) true).mpr h)

end Kernel.Proofs.Direct.SlotModel.ProcessClock
