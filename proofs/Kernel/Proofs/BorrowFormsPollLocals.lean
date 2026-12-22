import Kernel.Proofs.BorrowFormsPollInit

namespace Kernel.Proofs.Direct.SlotModel.Borrow.Poll
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {t a v : Addr} {m n : Ram} {x : View}

structure Arguments (t : Addr) (x : View) (m : Ram) : Prop where
  time : WordAt m (t-72) (timeout x)
  ptr : WordAt m (t-64) (buffer x)
  len : WordAt m (t-56) (bytes x)
  size : count x ≠ 0 → WordAt m (t-80) (count x)

theorem low_word (h : WordAt m a v) : memLoad m a 32 = v.setWidth 32 := by
  apply memLoad_eq_of_memByte (by decide)
  intro j hj
  rw [← storedByte_memLoad m a (n := 64) j (by omega),h.read]
  apply UInt8.toBitVec_inj.mp
  change v.extractLsb' (8*j) 8 = (v.setWidth 32).extractLsb' (8*j) 8
  have cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases cases with rfl | rfl | rfl | rfl <;> bv_kernel

theorem Stack.separated (st : Stack t) (k l : Nat) (hk : k ≤ 440) (hl : l ≤ 440)
    (apart : k+8 ≤ l ∨ l+8 ≤ k) : Separate (t-bump k) 8 (t-bump l) 8 := by
  unfold Separate
  rw [st.down k hk,st.down l hl]
  have := st.lo
  have := st.hi
  omega

theorem Stack.arguments (st : Stack t) (x : View) (m : Ram) : Arguments t x (locals t x m) := by
  have a : WordAt (spill t x m) (t-72) (timeout x) :=
    ((WordAt.write _ _ _).past _ _ (st.separated 56 72 (by decide) (by decide) (by decide))).past
      _ _ (st.separated 64 72 (by decide) (by decide) (by decide))
  have b : WordAt (spill t x m) (t-64) (buffer x) := WordAt.write _ _ _
  have c : WordAt (spill t x m) (t-56) (bytes x) :=
    (WordAt.write _ _ _).past _ _ (st.separated 64 56 (by decide) (by decide) (by decide))
  unfold locals
  split
  · rename_i empty
    exact ⟨a,b,c,fun ne => (ne empty).elim⟩
  · exact ⟨a.past _ _ (st.separated 80 72 (by decide) (by decide) (by decide)),
      b.past _ _ (st.separated 80 64 (by decide) (by decide) (by decide)),
      c.past _ _ (st.separated 80 56 (by decide) (by decide) (by decide)),
      fun _ => WordAt.write _ _ _⟩

theorem Stack.local_word (st : Stack t) (k : Nat) (lo : 56 ≤ k) (hi : k ≤ 80) :
    Inside (Window (t.toNat-80) 32) (t-bump k) 8 := by
  have := st.lo
  have := st.hi
  unfold Inside Window
  rw [st.down k (by omega)]
  exact ⟨by omega,by omega,fun _ _ _ => by omega⟩

theorem Arguments.frame (h : Arguments t x m) (st : Stack t)
    (fr : Frame (Window (t.toNat-80) 32) m n) : Arguments t x n :=
  ⟨h.time.frame fr (st.local_word 72 (by decide) (by decide)).byte,
    h.ptr.frame fr (st.local_word 64 (by decide) (by decide)).byte,
    h.len.frame fr (st.local_word 56 (by decide) (by decide)).byte,
    fun ne => (h.size ne).frame fr (st.local_word 80 (by decide) (by decide)).byte⟩

theorem Arguments.dword (h : Arguments t x m) :
    memLoad m (t-72) 32 = (timeout x).setWidth 32 := low_word h.time

end Kernel.Proofs.Direct.SlotModel.Borrow.Poll
