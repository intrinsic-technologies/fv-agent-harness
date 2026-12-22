import Kernel.Proofs.AllocationMaps

namespace Kernel.Proofs.Direct.Allocation
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {m r : Ram} {w : InitialWorld} {i j k n l : Nat} {a : Addr} {x : BitVec n}

theorem value_past (h : BusMemory.ValueAt m a x) (b : Addr) (v : BitVec l)
    (sep : Separate b (l/8) a (n/8)) : BusMemory.ValueAt (memStore m b v) a x := by
  obtain ⟨lo,hi,disj⟩ := sep
  intro u hu
  rw [← h u hu]
  apply memStore_getElem?_of_ne
  intro t ht eq
  have he := congrArg BitVec.toNat eq
  rw [addr_sum _ _ (by omega),addr_sum _ _ (by omega)] at he
  omega

theorem store_frame (m : Ram) (a : Addr) (v : BitVec n) (inside : Inside Region a (n/8)) :
    Frame (fun p => ¬ Region p) m (memStore m a v) := by
  intro p hp
  apply memStore_getElem?_of_ne
  intro j hj eq
  subst p
  exact hp (inside.byte j hj)

theorem bitmap_frame (m : Ram) (v : Addr) (hj : j < 0x40000) :
    Frame (fun p => ¬ Region p) m (memStore m (bitmap j) v) :=
  store_frame m _ v (bitmap_inside hj)

theorem pointer_frame (m : Ram) (v : BitVec 32) (hk : k < 2048) :
    Frame (fun p => ¬ Region p) m (memStore m (pointer k) v) :=
  store_frame m _ v (pointer_inside hk)

theorem next_frame (m : Ram) (hi : i < 2048) :
    Frame (fun p => ¬ Region p) m
      (memStore (memStore m (bitmap (i/64))
        (memLoad m (bitmap (i/64)) 64 ||| (1#64 <<< (i%64))))
        (pointer i) (BitVec.ofNat 32 (i+1))) :=
  (bitmap_frame (j := i/64) m _ (by omega)).trans (pointer_frame _ _ hi)

theorem Maps.assign (h : Maps i m) (hi : i < 2048) :
    Maps (i+1) (memStore (memStore m (bitmap (i/64)) (bits (i+1) (i/64)))
      (pointer i) (BitVec.ofNat 32 (i+1))) := by
  have size : i/64 < 0x40000 := by omega
  constructor
  · intro j hj
    obtain ⟨lo,up,disj⟩ := arrays_separate hj hi
    refine value_past (x := bits (i+1) j) ?_ _ _ ⟨up,lo,disj.symm⟩
    by_cases eq : j = i/64
    · subst j
      exact WordAt.write _ _ _
    · rw [bits_other eq]
      exact (h.bit j hj).past _ _ (bitmap_separate size hj (Ne.symm eq))
  · intro k hk
    by_cases eq : k = i
    · subst k
      rw [ite_eq_left (Nat.lt_succ_self i)]
      exact memStore_getElem?_self_of_le _ _ _ (by decide)
    · simp only [show k < i+1 ↔ k < i by omega]
      exact value_past (value_past (h.ptr k hk) _ _ (arrays_separate size hk))
        _ _ (pointer_separate hi hk (Ne.symm eq))

theorem Maps.next (h : Maps i m) (hi : i < 2048) :
    Maps (i+1) (memStore (memStore m (bitmap (i/64))
      (memLoad m (bitmap (i/64)) 64 ||| (1#64 <<< (i%64))))
      (pointer i) (BitVec.ofNat 32 (i+1))) := by
  rw [h.read (i/64) (by omega), bits_next]
  exact h.assign hi

end Kernel.Proofs.Direct.Allocation
