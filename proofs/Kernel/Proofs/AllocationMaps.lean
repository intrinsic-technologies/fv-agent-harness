import Kernel.Proofs.AllocationLayout

namespace Kernel.Proofs.Direct.Allocation
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

structure Maps (i : Nat) (m : Ram) : Prop where
  bit : ∀ j < 0x40000, WordAt m (bitmap j) (bits i j)
  ptr : ∀ k < 2048, BusMemory.ValueAt m (pointer k) (BitVec.ofNat 32 (if k < i then k+1 else 0))

variable {m r : Ram} {i j k : Nat}

theorem zero_field {a n offset width : Nat} (h : Bytes m a n (fun _ => 0))
    (bound : offset + width / 8 ≤ n) :
    BusMemory.ValueAt m (bump (a+offset)) (0 : BitVec width) := by
  intro index hi
  rw [bump, ← BitVec.ofNat_add, Nat.add_assoc, h _ (by omega)]
  simp [storedByte]

theorem Maps.zero (b : Bytes m 0x429300 0x200000 (fun _ => 0))
    (p : Bytes m 0x226c18 8192 (fun _ => 0)) : Maps 0 m := by
  constructor
  · intro j hj
    rw [bitmap_addr, bits_zero]
    exact zero_field (width := 64) b (by omega)
  · intro k hk
    rw [pointer_addr, ite_eq_right (Nat.not_lt_zero k)]
    exact zero_field (width := 32) p (by omega)

theorem Maps.frame (h : Maps i m) (hf : Frame Region m r) : Maps i r :=
  ⟨fun j hj => (h.bit j hj).frame hf (bitmap_inside hj).byte,
    fun k hk => (h.ptr k hk).frame hf (pointer_inside hk).byte⟩

theorem Maps.read (h : Maps i m) (j : Nat) (hj : j < 0x40000) :
    memLoad m (bitmap j) 64 = bits i j :=
  (h.bit j hj).read

theorem Maps.present (h : Maps i m) (hj : j < 0x40000) (hk : k < 64) :
    (memLoad m (bitmap j) 64).getLsbD k = true ↔ 64*j+k < i := by
  rw [h.read j hj, bits_present i j hk]

theorem Maps.read_ptr (h : Maps i m) (k : Nat) (hk : k < 2048) :
    memLoad m (pointer k) 32 = BitVec.ofNat 32 (if k < i then k+1 else 0) :=
  (h.ptr k hk).ram rfl

theorem Maps.ptr_nat (h : Maps i m) (hk : k < 2048) :
    (memLoad m (pointer k) 32).toNat = if k < i then k+1 else 0 := by
  rw [h.read_ptr k hk, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by split <;> omega)]

end Kernel.Proofs.Direct.Allocation
