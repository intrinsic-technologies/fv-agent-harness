import Kernel.Proofs.Loop

namespace Kernel.Proofs.Direct.PrepCopy
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

def index (rev : Bool) (n k : Nat) : Nat := if rev then n - (k+1) else k

def completed (rev : Bool) (n k i : Nat) : Prop :=
  if rev then n - k ≤ i else i < k

def Ordered (rev : Bool) (d a : Addr) (n : Nat) : Prop :=
  if rev then a.toNat ≤ d.toNat else d.toNat ≤ a.toNat ∨ a.toNat + n ≤ d.toNat

def outside (s d : Addr) (n : Nat) (p : Addr) :=
  ¬ Window d.toNat n p ∧ ¬ Window s.toNat 8 p

def Copied (orig m : Ram) (d a : Addr) (n : Nat) : Prop :=
  ∀ i, i < n → peek m (d + bump i) = some ((peek orig (a + bump i)).getD 0)

structure Progress (orig saved m : Ram) (d a : Addr) (n : Nat) (rev : Bool) (k : Nat) : Prop where
  copied : ∀ i, i < n → completed rev n k i →
    peek m (d + bump i) = some ((peek orig (a + bump i)).getD 0)
  unread : ∀ i, i < n → ¬ completed rev n k i →
    peek m (a + bump i) = peek orig (a + bump i)
  frame : Frame (fun p => ¬ Window d.toNat n p) saved m
  present : ∀ p, (peek orig p).isSome → (peek m p).isSome

variable {orig saved m : Ram} {s d a : Addr} {n i k : Nat} {rev : Bool}

theorem index_lt (hi : k < n) : index rev n k < n := by
  unfold index
  split <;> omega

theorem Progress.start (orig : Ram) (s d a bp : Addr) (n : Nat) (rev : Bool)
    (sep : n ≠ 0 → Separate s 8 a n) :
    Progress orig (memStore orig s bp) (memStore orig s bp) d a n rev 0 := by
  refine ⟨?_,?_,Frame.refl _,fun p => memStore_isSome orig s bp p⟩
  · intro i hi h
    unfold completed at h
    split at h <;> omega
  · intro i hi _
    obtain ⟨hs,ha,disj⟩ := sep (by omega)
    apply memStore_getElem?_of_ne
    intro j hj eq
    change j < 8 at hj
    have e := congrArg BitVec.toNat eq
    unfold bump at e
    rw [addr_sum _ _ (by omega),addr_sum _ _ (by omega)] at e
    omega

theorem kept (m : Ram) (b p : Addr) (v : BitVec 8) (ne : p.toNat ≠ b.toNat) :
    peek (memStore m b v) p = peek m p := by
  apply memStore_getElem?_of_ne
  intro j hj eq
  have z : j = 0 := by omega
  subst j
  apply ne
  simp at eq
  exact congrArg BitVec.toNat eq.symm

theorem stored (m : Ram) (d a : Addr) :
    peek (memStore m d (memLoad m a 8)) d = some ((peek m a).getD 0) := by
  have h := memStore_getElem?_self m d (memLoad m a 8) (by decide) 0 (by decide)
  rw [storedByte_memLoad _ _ 0 (by decide)] at h
  simp only [BitVec.add_zero] at h
  exact h

theorem Progress.step (h : Progress orig saved m d a n rev k)
    (hd : d.toNat + n ≤ 2^64) (ha : a.toNat + n ≤ 2^64)
    (order : Ordered rev d a n) (hk : k < n) (eq : i = index rev n k) :
    Progress orig saved (memStore m (d + bump i) (memLoad m (a + bump i) 8)) d a n rev (k+1) := by
  have hi : i < n := by rw [eq]; exact index_lt hk
  have dest : (d + bump i).toNat = d.toNat + i := addr_sum _ _ (by omega)
  refine ⟨?_,?_,?_,fun p hp => memStore_isSome _ _ _ _ (h.present p hp)⟩
  · intro j hj done
    by_cases same : j = i
    · subst j
      rw [stored,h.unread i hi]
      unfold completed
      unfold index at eq
      cases rev <;> simp only [Bool.false_eq_true,ite_false,ite_true] at eq ⊢ <;> omega
    · rw [kept]
      · apply h.copied j hj
        unfold completed at done ⊢
        unfold index at eq
        cases rev <;> simp only [Bool.false_eq_true,ite_false,ite_true] at eq done ⊢ <;> omega
      · rw [dest,show (d + bump j).toNat = d.toNat + j from addr_sum _ _ (by omega)]
        omega
  · intro j hj todo
    rw [kept]
    · apply h.unread j hj
      unfold completed at todo ⊢
      cases rev <;> simp only [Bool.false_eq_true,ite_false,ite_true] at todo ⊢ <;> omega
    · rw [dest,show (a + bump j).toNat = a.toNat + j from addr_sum _ _ (by omega)]
      unfold index at eq
      unfold Ordered at order
      unfold completed at todo
      cases rev <;> simp only [Bool.false_eq_true,ite_false,ite_true] at eq order todo <;> omega
  · refine Frame.afterWrite _ _ _ h.frame (by omega) ?_
    intro p hp lo up
    apply hp
    unfold Window
    omega

theorem Progress.finish (h : Progress orig saved m d a n rev n) : Copied orig m d a n := by
  intro i hi
  apply h.copied _ hi
  unfold completed
  split <;> omega

theorem Progress.outside_frame {bp : Addr} (h : Progress orig (memStore orig s bp) m d a n rev k)
    (hs : s.toNat + 8 ≤ 2^64) : Frame (outside s d n) orig m := by
  refine Frame.trans ?_ (h.frame.mono fun _ hp => hp.1)
  exact Frame.afterWrite _ _ _ (Frame.refl _) hs fun _ hp lo hi => hp.2 ⟨lo,hi⟩

theorem Copied.bytes {f : Nat → UInt8} (h : Copied orig m d a n) (src : Bytes orig a.toNat n f) :
    Bytes m d.toNat n f := by
  intro i hi
  have val := src i hi
  rw [BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.setWidth_eq] at val ⊢
  unfold Copied bump at h
  rw [h i hi,val]
  rfl

end Kernel.Proofs.Direct.PrepCopy
