import Kernel.Proofs.Memory

namespace Kernel.Proofs.Direct
open X86.Machine Kernel.Spec.Layout Kernel.Spec.Platform
set_option autoImplicit false

def Apart (P : Addr → Prop) (a : Addr) (n : Nat) : Prop :=
  a.toNat + n ≤ 2^64 ∧ ∀ p, P p → p.toNat < a.toNat ∨ a.toNat+n ≤ p.toNat

variable {P : Addr → Prop} {a : Addr} {n : Nat}

theorem addr_sum (a : Addr) (i : Nat) (h : a.toNat+i < 2^64) :
    (a + BitVec.ofNat 64 i).toNat = a.toNat + i := by
  have ha : BitVec.ofNat 64 a.toNat = a := by simp
  conv => lhs; rw [← ha, ← BitVec.ofNat_add]
  exact addr_nat h

theorem Apart.sub (h : Apart P a n) (i k : Nat) (hk : 0 < k) (hs : i+k ≤ n) :
    Apart P (a + BitVec.ofNat 64 i) k := by
  obtain ⟨hn, sep⟩ := h
  have eq := addr_sum a i (by omega)
  refine ⟨by omega,?_⟩
  intro p hp
  have := sep p hp
  omega

theorem Apart.first (h : Apart P a n) (k : Nat) (hk : k ≤ n) : Apart P a k := by
  obtain ⟨hb, sep⟩ := h
  refine ⟨by omega,?_⟩
  intro p hp
  have := sep p hp
  omega

theorem Apart.not_mem (h : Apart P a n) (hn : 0 < n) : ¬ P a := by
  intro hp
  have := h.2 a hp
  omega

namespace Frame

theorem u16 (m : Ram) (v : UInt16) (sep : Apart P a 2) :
    Frame P m (ramWriteU16 m a v) := by
  unfold ramWriteU16
  exact (write _ _ _ (sep.not_mem (by decide))).trans
    (write _ _ _ ((sep.sub 1 1 (by decide) (by decide)).not_mem (by decide)))

theorem u32 (m : Ram) (v : UInt32) (sep : Apart P a 4) :
    Frame P m (ramWriteU32 m a v) := by
  unfold ramWriteU32
  exact (u16 _ _ (sep.first 2 (by decide))).trans (u16 _ _ (sep.sub 2 2 (by decide) (by decide)))

theorem u64 (m : Ram) (v : Addr) (sep : Apart P a 8) :
    Frame P m (ramWriteU64 m a v) := by
  unfold ramWriteU64
  exact (u32 _ _ (sep.first 4 (by decide))).trans (u32 _ _ (sep.sub 4 4 (by decide) (by decide)))

theorem bytes (m : Ram) (v : ByteArray) (sep : Apart P a v.size) :
    Frame P m (ramWriteBytes m a v) := by
  rw [writeBytes_eq]
  exact block _ _ _ _ sep.1 sep.2

theorem zeros (m : Ram) (sep : Apart P a n) :
    Frame P m (ramWriteZeros m a n) := by
  rw [writeZeros_eq]
  exact block _ _ _ _ sep.1 sep.2

theorem zero_range (m : Ram) (s : PhysRange) (sep : Apart P s.base s.size) :
    Frame P m (zeroPhysRange s m) := by
  unfold zeroPhysRange
  apply fold
  intro i hi r
  exact write _ _ _ ((sep.sub i 1 (by decide) hi).not_mem (by decide))

theorem list {α : Type} (m : Ram) (l : List α) (f : Ram → α → Ram)
    (step : ∀ x ∈ l, ∀ r, Frame P r (f r x)) :
    Frame P m (l.foldl f m) := by
  induction l generalizing m with
  | nil => exact refl _
  | cons x xs ih =>
    exact (step x (.head _) m).trans (ih _ (fun y hy => step y (.tail _ hy)))

theorem table (m : Ram) (v : Nat → Addr) (sep : Apart P a (8*n)) :
    Frame P m (Nat.fold n (fun i _ r => ramWriteU64 r (a + BitVec.ofNat 64 (8*i)) (v i)) m) := by
  apply fold
  intro i hi r
  exact u64 _ _ (sep.sub _ 8 (by decide) (by omega))

end Frame

theorem peek_zero_range (m : Ram) (s : PhysRange) (p : Addr)
    (h : s.base.toNat + s.size ≤ 2^64) :
    peek (zeroPhysRange s m) p = if s.contains p then some 0 else peek m p := by
  have he : zeroPhysRange s m = put m s.base.toNat s.size (fun _ => 0) := by
    unfold zeroPhysRange put
    simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [he]
  exact peek_put m _ _ _ _ h

end Kernel.Proofs.Direct
