import Kernel.Proofs.Memory

namespace Kernel.Proofs.Direct

open X86.Machine Kernel.Spec.Platform

set_option autoImplicit false
set_option maxRecDepth 8192

def slice (f : Nat → UInt8) (n : Nat) : ByteArray :=
  (List.range n).foldl (fun r i => r.push (f i)) (ByteArray.emptyWithCapacity n)

theorem read_slice (m : Ram) (a : Addr) (n : Nat) :
    ramReadBytes m a n = slice (fun i => ramReadByte m (a + BitVec.ofNat 64 i)) n := by
  simp only [ramReadBytes, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    List.forIn_pure_yield_eq_foldl, Nat.sub_zero, Nat.add_sub_cancel,
    Nat.div_one, slice, List.range_eq_range']
  rfl

private theorem slice_fold {f g : Nat → UInt8} (l : List Nat) (init : ByteArray)
    (eq : ∀ i ∈ l, f i = g i) :
    l.foldl (fun r i => r.push (f i)) init = l.foldl (fun r i => r.push (g i)) init := by
  induction l generalizing init with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons, List.foldl_cons, eq x (.head _)]
    exact ih _ (fun i hi => eq i (.tail _ hi))

theorem read_slice_of_peek (m : Ram) (a : Addr) (n : Nat) (f : Nat → UInt8)
    (h : ∀ i, i < n → peek m (a + BitVec.ofNat 64 i) = some (f i)) :
    ramReadBytes m a n = slice f n := by
  rw [read_slice]
  apply slice_fold
  intro i hi
  change (peek m _).getD 0 = _
  rw [h _ (List.mem_range.mp hi)]
  rfl

theorem Frame.read_slice {m m' : Ram} {P : Addr → Prop}
    (frame : Frame P m m') (a : Addr) (n : Nat)
    (inside : ∀ i, i < n → P (a + BitVec.ofNat 64 i)) :
    ramReadBytes m' a n = ramReadBytes m a n := by
  rw [Direct.read_slice, Direct.read_slice]
  apply slice_fold
  intro i hi
  exact congrArg (fun b : Option UInt8 => b.getD 0) (frame _ (inside _ (List.mem_range.mp hi)))

def word4 (f : Nat → UInt8) (i : Nat) : UInt32 :=
  (f i).toUInt32 ||| ((f (i+1)).toUInt32 <<< 8) |||
  ((f (i+2)).toUInt32 <<< 16) ||| ((f (i+3)).toUInt32 <<< 24)

def word8 (f : Nat → UInt8) : Addr :=
  BitVec.zeroExtend 64 (BitVec.ofNat 32 (word4 f 0).toNat) |||
    (BitVec.zeroExtend 64 (BitVec.ofNat 32 (word4 f 4).toNat) <<< 32)

theorem read_word8 (m : Ram) (a : Addr) (f : Nat → UInt8)
    (h : ∀ i, i < 8 → ramReadByte m (a + BitVec.ofNat 64 i) = f i) :
    ramReadU64 m a = word8 f := by
  have h0 := h 0 (by decide)
  rw [show a + BitVec.ofNat 64 0 = a from BitVec.add_zero a] at h0
  have h1 : ramReadByte m (a+1) = f 1 := h 1 (by decide)
  have h2 : ramReadByte m (a+2) = f 2 := h 2 (by decide)
  have h3 : ramReadByte m (a+3) = f 3 := h 3 (by decide)
  have h4 : ramReadByte m (a+4) = f 4 := h 4 (by decide)
  have h5 : ramReadByte m (a+4+1) = f 5 := by rw [BitVec.add_assoc]; exact h 5 (by decide)
  have h6 : ramReadByte m (a+4+2) = f 6 := by rw [BitVec.add_assoc]; exact h 6 (by decide)
  have h7 : ramReadByte m (a+4+3) = f 7 := by rw [BitVec.add_assoc]; exact h 7 (by decide)
  unfold ramReadU64 ramReadU32
  rw [h0,h1,h2,h3,h4,h5,h6,h7]
  rfl

theorem read_word8_of_peek (m : Ram) (a : Addr) (f : Nat → UInt8)
    (h : ∀ i, i < 8 → peek m (a + BitVec.ofNat 64 i) = some (f i)) :
    ramReadU64 m a = word8 f := by
  apply read_word8
  intro i hi
  change (peek m _).getD 0 = _
  rw [h i hi]
  rfl

theorem Frame.read_word8 {m m' : Ram} {P : Addr → Prop}
    (frame : Frame P m m') (a : Addr)
    (inside : ∀ i, i < 8 → P (a + BitVec.ofNat 64 i)) :
    ramReadU64 m' a = ramReadU64 m a := by
  let f := fun i => ramReadByte m (a + BitVec.ofNat 64 i)
  rw [Direct.read_word8 m a f (fun _ _ => rfl)]
  apply Direct.read_word8
  intro i hi
  exact congrArg (fun b : Option UInt8 => b.getD 0) (frame _ (inside i hi))

end Kernel.Proofs.Direct
