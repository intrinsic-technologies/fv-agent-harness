import Kernel.Proofs.UserCopyRunLeaves
import Kernel.Proofs.UserMapRunVa

namespace Kernel.Proofs.Direct.UserCopy.Leaf
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.PageTable Kernel.Spec.Elf SlotMap
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1900000

variable {m : Ram} {i : Fin 16} {huge wr : Bool} {a va stop p : Addr}

theorem cap_eq : ∀ slot : Fin 16, (cap slot).toNat =
    hugeVaBase + UserImage.hugePages slot * hugePageSize := by decide +kernel

theorem zero_denied (empty : WordAt m a 0) (huge wr : Bool) :
    denied huge wr m a = true := by
  have bytes : BusMemory.ValueAt m a (0#32) := by
    intro j hj
    have same : ∀ k : Fin 4, octet 0 k.val = storedByte (0#32) k.val := by decide
    exact (empty j (by omega)).trans (congrArg some (same ⟨j,hj⟩))
  rw [denied,bytes.ram rfl]
  cases huge <;> cases wr <;> decide

theorem Permitted.present (h : Permitted huge wr m i (page huge a) stop)
    (first : a.toNat ≤ va.toNat) (b : Bounds huge (page huge va) stop) :
    ¬ WordAt m (address huge i (page huge va)) 0 := by
  have le : (page huge a).toNat ≤ (page huge va).toNat := by
    rw [page_nat,page_nat]
    exact Nat.mul_le_mul_left _ (Nat.div_le_div_right first)
  have ok := h _ le b.before b.aligned
  intro empty
  rw [zero_denied empty] at ok
  contradiction

theorem small_addr (small : UserMap.Small va) (b : Bounds false (page false va) stop) :
    address false i (page false va) = UserMap.pte i va := by
  apply BitVec.eq_of_toNat_eq
  rw [b.location,small.pte_nat,page_nat]
  simp only [origin,stride,Bool.false_eq_true,ite_false]
  omega

theorem large_addr (big : UserMap.Large i va) (b : Bounds true (page true va) stop) :
    address true i (page true va) = UserMap.pde i va := by
  apply BitVec.eq_of_toNat_eq
  rw [b.location,page_nat,UserMap.pde,(cell_geometry i (p := 35 + UserMap.largeDir va)
    (by have := big.dir_lt; omega) (UserMap.largeIdx va)).1]
  simp only [origin,stride,ite_true,UserMap.largeDir,UserMap.largeIdx,UserMap.largeIndex,
    hugeVaBase,hugePageSize]
  omega

theorem large_range (h : UserMap.Large i va) : hugeVa i va.toNat := by
  refine ⟨h.1,?_⟩
  have fit := (UserImage.hugePages_fit _ _).mp h.2
  unfold UserMap.largeIndex hugeVaBase hugePageSize at fit
  unfold hugeVaBase
  omega

theorem large_indices (h : UserMap.Large i va) :
    vaIndices va.toNat =
      (0,⟨8+UserMap.largeDir va,by have := h.dir_lt; omega⟩,UserMap.largeIdx va,UserMap.idx va) := by
  have lo := h.1
  have hi := (large_range h).2
  have bound : hugeBytes i ≤ 32*2^30 := Nat.min_le_left _ _
  simp only [vaIndices,Prod.mk.injEq,Fin.ext_iff,UserMap.largeDir,UserMap.largeIdx,
    UserMap.largeIndex,UserMap.idx,hugePageSize,hugeVaBase] at *
  exact ⟨by omega,by omega,by omega,trivial⟩

theorem large_walk (h : UserMap.Large i va) (ok : UserMap.LargeMapped m i va)
    (tree : Holds m i) :
    walkUserVa m (c6iMetalLayout.slotPml4 i) va.toNat =
      .ok (some (.page2M (UserMap.largeBase i va) true)) := by
  let j : Fin 512 := ⟨8+UserMap.largeDir va,by have := h.dir_lt; omega⟩
  have large : (0 : Fin 512).val = 0 ∧ 8 ≤ j.val ∧ j.val < 40 :=
    ⟨rfl,by simp [j],by simp [j]; have := h.dir_lt; omega⟩
  have small : ¬ ((0 : Fin 512).val = 0 ∧ j.val = 4 ∧ (UserMap.largeIdx va).val < 32) :=
    fun e => by have := large.2.1; omega
  have k : j.val - 8 = UserMap.largeDir va := by simp [j]
  have word : SlotMap.entry m i (35+UserMap.largeDir va) (UserMap.largeIdx va) =
      UserMap.largeBase i va ||| 0xe7 := WordAt.value ok
  have bits (v : Addr) : ((v ||| 0xe7) &&& 5 == 5) = true := by bv_kernel
  unfold walkUserVa
  rw [large_indices h]
  change walkUserIndices m (c6iMetalLayout.slotPml4 i) 0 j (UserMap.largeIdx va)
    (UserMap.idx va) = _
  rw [tree.walk,lookup,ite_eq_right small,ite_eq_left large,k,word,ite_eq_left (bits _)]
  rfl

theorem large_byte (h : UserMap.Large i va) (ok : UserMap.LargeMapped m i va)
    (tree : Holds m i) : userByteAddress m i va.toNat true (UserMap.translatePA m i va) := by
  rw [UserMap.translatePA,ite_eq_right h.not_small,ite_eq_left h,ite_eq_right ok.present]
  unfold userByteAddress
  rw [large_walk h ok tree]
  exact ⟨rfl,large_range h,h.inside,rfl⟩

theorem Allowed.byte (h : Allowed m wr i a stop) (tree : UserState.Tree m i)
    (first : a.toNat ≤ va.toNat) (last : va.toNat < stop.toNat) :
    userByteAddress m i va.toNat true (UserMap.translatePA m i va) := by
  rcases h with ⟨lo,hi,good⟩ | ⟨lo,hi,good⟩
  · have b := page_bounds (Nat.le_trans lo first) last hi
    have small : UserMap.Small va := ⟨Nat.le_trans lo first,Nat.lt_of_lt_of_le last hi⟩
    have present := good.present first b
    rw [small_addr small b] at present
    have mapped : UserMap.Mapped m i va :=
      (tree.leaf4K (UserMap.dir va) (UserMap.idx va) small.dir_lt).resolve_left present
    rw [mapped.translate small]
    exact mapped.byte small tree.holds
  · have b := page_bounds (Nat.le_trans lo first) last (Nat.le_trans hi (cap_limit i))
    have big : UserMap.Large i va := by
      refine ⟨Nat.le_trans lo first,?_⟩
      rw [cap_eq] at hi
      unfold UserMap.largeIndex
      have lower : 0x200000000 ≤ va.toNat := Nat.le_trans lo first
      simp only [hugeVaBase,hugePageSize] at hi ⊢
      omega
    have present := good.present first b
    rw [large_addr big b] at present
    have mapped : UserMap.LargeMapped m i va :=
      ((tree.leaf2M (UserMap.largeDir va) (UserMap.largeIdx va) big.dir_lt).resolve_left present).2
    exact large_byte big mapped tree.holds

end Kernel.Proofs.Direct.UserCopy.Leaf
