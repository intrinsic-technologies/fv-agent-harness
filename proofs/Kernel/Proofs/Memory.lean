import Kernel.Spec.Platform

namespace Kernel.Proofs.Direct

open X86.Machine Kernel.Spec.Platform
set_option autoImplicit false

abbrev Addr := BitVec 64
abbrev peek := PhysicalMemory.read (σ := Ram)

theorem peek_write (m : Ram) (a p : Addr) (v : UInt8) :
    peek (PhysicalMemory.write m a v) p = if a = p then some v else peek m p := by
  change (m.insert a v)[p]? = if a = p then some v else m[p]?
  simp [Std.ExtHashMap.getElem?_insert]

theorem addr_eq {a p : Addr} : a = p ↔ a.toNat = p.toNat :=
  ⟨fun h => congrArg BitVec.toNat h, BitVec.eq_of_toNat_eq⟩

theorem addr_nat {n : Nat} (h : n < 2^64) :
    (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

def put (m : Ram) (a n : Nat) (v : Nat → UInt8) : Ram :=
  Nat.fold n (fun i _ r => PhysicalMemory.write r
    (BitVec.ofNat 64 a + BitVec.ofNat 64 i) (v i)) m

theorem put_succ (m : Ram) (a n : Nat) (v : Nat → UInt8) :
    put m a (n+1) v =
      PhysicalMemory.write (put m a n v) (BitVec.ofNat 64 (a+n)) (v n) := by
  unfold put
  rw [Nat.fold_succ, BitVec.ofNat_add]

theorem peek_put (m : Ram) (a n : Nat) (v : Nat → UInt8) (p : Addr)
    (h : a+n ≤ 2^64) :
    peek (put m a n v) p =
      if a ≤ p.toNat ∧ p.toNat < a+n then some (v (p.toNat-a)) else peek m p := by
  induction n with
  | zero =>
    rw [ite_eq_right (by omega)]
    rfl
  | succ n ih =>
    rw [put_succ, peek_write, ih (by omega)]
    simp only [addr_eq, addr_nat (n := a+n) (by omega)]
    split
    · rename_i heq
      rw [ite_eq_left (by omega), show p.toNat-a = n by omega]
    · split
      · rw [ite_eq_left (by omega)]
      · rw [ite_eq_right (by omega)]

theorem put_range (m : Ram) (a n : Nat) (v : Nat → UInt8) :
    (List.range n).foldl (fun r i => PhysicalMemory.write r
      (BitVec.ofNat 64 a + BitVec.ofNat 64 i) (v i)) m = put m a n v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih, put_succ, BitVec.ofNat_add]
    rfl

theorem writeBytes_eq (m : Ram) (a : Addr) (bs : ByteArray) :
    ramWriteBytes m a bs = put m a.toNat bs.size (fun i => bs.get! i) := by
  rw [← put_range, BitVec.ofNat_toNat]
  rfl

theorem writeZeros_eq (m : Ram) (a : Addr) (n : Nat) :
    ramWriteZeros m a n = put m a.toNat n (fun _ => 0) := by
  rw [← put_range, BitVec.ofNat_toNat]
  rfl

def Frame (P : Addr → Prop) (m m' : Ram) : Prop :=
  ∀ p, P p → peek m' p = peek m p

namespace Frame
variable {P Q : Addr → Prop} {m m' m'' : Ram}

theorem refl (m : Ram) : Frame P m m := fun _ _ => rfl

theorem trans (h : Frame P m m') (h' : Frame P m' m'') : Frame P m m'' :=
  fun p hp => (h' p hp).trans (h p hp)

theorem mono (h : Frame P m m') (imp : ∀ p, Q p → P p) : Frame Q m m' :=
  fun p hp => h p (imp p hp)

theorem write (m : Ram) (a : Addr) (v : UInt8) (h : ¬ P a) :
    Frame P m (PhysicalMemory.write m a v) := by
  intro p hp
  rw [peek_write, ite_eq_right (show a ≠ p from fun he => h (he.symm ▸ hp))]

theorem block (m : Ram) (a n : Nat) (v : Nat → UInt8)
    (bound : a+n ≤ 2^64) (sep : ∀ p, P p → p.toNat < a ∨ a+n ≤ p.toNat) :
    Frame P m (put m a n v) := by
  intro p hp
  have := sep p hp
  rw [peek_put m a n v p bound, ite_eq_right (by omega)]

theorem fold {n : Nat} (m : Ram) (f : (i : Nat) → i < n → Ram → Ram)
    (step : ∀ i hi r, Frame P r (f i hi r)) :
    Frame P m (Nat.fold n f m) := by
  induction n with
  | zero => exact refl m
  | succ n ih =>
    rw [Nat.fold_succ]
    exact (ih _ (fun i hi r => step i _ r)).trans (step n _ _)

end Frame

end Kernel.Proofs.Direct
