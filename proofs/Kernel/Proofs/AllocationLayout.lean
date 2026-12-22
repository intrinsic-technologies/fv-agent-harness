import Kernel.Proofs.AllocationBits
import Kernel.Proofs.Loop
import Kernel.Proofs.ByteFrame

namespace Kernel.Proofs.Direct.Allocation
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def bitmap (j : Nat) : Addr := 0x429300 + bump (8*j)
def pointer (k : Nat) : Addr := 0x226c18 + bump (4*k)

def Region (p : Addr) : Prop :=
  Window 0x429300 0x200000 p ∨ Window 0x226c18 8192 p

variable {i j k : Nat} {p : Addr} {w : InitialWorld} {id : InodeId}

theorem bitmap_addr (j : Nat) : bitmap j = bump (0x429300 + 8*j) :=
  bump_add 0x429300 (8*j)

theorem pointer_addr (k : Nat) : pointer k = bump (0x226c18 + 4*k) :=
  bump_add 0x226c18 (4*k)

theorem bitmap_nat (hj : j < 0x40000) : (bitmap j).toNat = 0x429300 + 8*j := by
  rw [bitmap_addr, bump, addr_nat (by omega)]

theorem pointer_nat (hk : k < 2048) : (pointer k).toNat = 0x226c18 + 4*k := by
  rw [pointer_addr, bump, addr_nat (by omega)]

theorem bitmap_inside (hj : j < 0x40000) : Inside Region (bitmap j) 8 := by
  unfold Inside
  rw [bitmap_nat hj]
  exact ⟨by omega,by omega,fun _ lo hi => .inl (by unfold Window; omega)⟩

theorem pointer_inside (hk : k < 2048) : Inside Region (pointer k) 4 := by
  unfold Inside
  rw [pointer_nat hk]
  exact ⟨by omega,by omega,fun _ lo hi => .inr (by unfold Window; omega)⟩

theorem workspace (p : Addr) (hp : Region p) : Workspace p := by
  unfold Region Window at hp
  exact .inl (by omega)

theorem bitmap_guard (hj : j < 0x40000) : Inside Workspace (bitmap j) 8 :=
  (bitmap_inside hj).mono workspace

theorem pointer_guard (hk : k < 2048) : Inside Workspace (pointer k) 4 :=
  (pointer_inside hk).mono workspace

theorem guards (hi : i < 2048) :
    Inside Workspace (bitmap (i/64)) 8 ∧ Inside Workspace (pointer i) 4 :=
  ⟨bitmap_guard (by omega),pointer_guard hi⟩

theorem bitmap_separate (hi : i < 0x40000) (hj : j < 0x40000) (ne : i ≠ j) :
    Separate (bitmap i) 8 (bitmap j) 8 := by
  unfold Separate
  rw [bitmap_nat hi, bitmap_nat hj]
  omega

theorem pointer_separate (hi : i < 2048) (hk : k < 2048) (ne : i ≠ k) :
    Separate (pointer i) 4 (pointer k) 4 := by
  unfold Separate
  rw [pointer_nat hi, pointer_nat hk]
  omega

theorem arrays_separate (hj : j < 0x40000) (hk : k < 2048) :
    Separate (bitmap j) 8 (pointer k) 4 := by
  unfold Separate
  rw [bitmap_nat hj, pointer_nat hk]
  omega

end Kernel.Proofs.Direct.Allocation
