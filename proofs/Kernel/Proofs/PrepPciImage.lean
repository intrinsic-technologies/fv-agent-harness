import Kernel.Proofs.PrepPciBars
import Kernel.Proofs.Image
import X86Proofs.Core.Operand

noncomputable section

namespace Kernel.Proofs.Direct.PrepPci
open X86.Machine X86Proofs Kernel.Spec.GrubBoot

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {m : Ram} {a i : Nat}

private def dword (f : Nat → UInt8) : BitVec 32 :=
  (List.range 4).foldl (fun acc i =>
    acc ||| (BitVec.ofNat 32 (f i).toNat <<< (8*i))) 0

private def fileWord (a : Nat) := dword (fun i => pinnedByte (a-0x1ff000+i))

private theorem read_dword (m : Ram) (a : Addr) (f : Nat → UInt8)
    (bytes : ∀ k, k < 4 → peek m (a + BitVec.ofNat 64 k) = some (f k)) :
    memLoad m a 32 = dword f := by
  have byte (k : Nat) (hk : k < 4) : memByte m (a + BitVec.ofNat 64 k) = f k :=
    congrArg (fun b : Option UInt8 => b.getD 0) (bytes k hk)
  unfold memLoad dword
  simp only [show 32 / 8 = 4 by rfl,show List.range 4 = [0,1,2,3] by rfl,
    List.foldl_cons,List.foldl_nil,byte 0 (by decide),byte 1 (by decide),
    byte 2 (by decide),byte 3 (by decide)]

variable [Kernel.Proofs.NetworkConfig]

private theorem ro_load (code : Immutable m) (lo : 0x20c3d6 ≤ a) (hi : a + 4 ≤ 0x20c578) :
    memLoad m (BitVec.ofNat 64 a) 32 = fileWord a := by
  have bytes := peek_fixed_window (r := m) (a := a) (n := 4) (by omega) (by omega)
    (fun p h₁ h₂ => code p (.inr (by unfold inRO; omega)))
    (by intro j hj; unfold Kernel.Spec.Guarantees.configurable Kernel.Spec.Guarantees.filterOffset; omega)
  exact read_dword m (BitVec.ofNat 64 a) (fun k => pinnedByte (a-0x1ff000+k)) bytes

def slot (base i : Nat) : Addr := BitVec.ofNat 64 (base + 4*i)

theorem reset_load (code : Immutable m) (hi : i < 6) :
    memLoad m (slot 0x20c520 i) 32 = (resetBars.getD i 0).toBitVec := by
  have table : ∀ j : Fin 6, fileWord (0x20c520 + 4*j.val) = (resetBars.getD j.val 0).toBitVec :=
    by decide +kernel
  exact (ro_load (a := 0x20c520 + 4*i) code (by omega) (by omega)).trans (table ⟨i,hi⟩)

theorem mask_load (code : Immutable m) (hi : i < 6) :
    memLoad m (slot 0x20c540 i) 32 = (masks.getD i 0).toBitVec := by
  have table : ∀ j : Fin 6, fileWord (0x20c540 + 4*j.val) = (masks.getD j.val 0).toBitVec :=
    by decide +kernel
  exact (ro_load (a := 0x20c540 + 4*i) code (by omega) (by omega)).trans (table ⟨i,hi⟩)

theorem placed_load (code : Immutable m) (hi : i < 6) :
    memLoad m (slot 0x20c560 i) 32 = (placed.getD i 0).toBitVec := by
  have table : ∀ j : Fin 6, fileWord (0x20c560 + 4*j.val) = (placed.getD j.val 0).toBitVec :=
    by decide +kernel
  exact (ro_load (a := 0x20c560 + 4*i) code (by omega) (by omega)).trans (table ⟨i,hi⟩)

end Kernel.Proofs.Direct.PrepPci
