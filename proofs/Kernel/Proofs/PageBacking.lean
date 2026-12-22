import Kernel.Proofs.PageBackingPresent
import Kernel.Proofs.PageBackingData

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PageBacking
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {w : InitialWorld} {e : PlatformEnv} {b : PlatformState}

theorem word (hb : Booted pin w e b) {a x : Addr}
    (lo : 0x20d000 ≤ a.toNat) (hi : a.toNat + 8 ≤ 0x20d208)
    (bytes : ∀ i : Fin 8, pinnedByte (a.toNat - 0x1ff000 + i.val) = octet x i.val) :
    WordAt b.cpu.external a x := by
  intro i hi'
  have read := peek_fixed_window (r := b.cpu.external) (a := a.toNat) (n := 8)
    (by omega) (by omega) (fun p h₁ h₂ =>
      data_prefix hb (by unfold inData; omega) (by omega))
    (by intro j hj; unfold configurable filterOffset; omega) i hi'
  rw [BitVec.ofNat_toNat,BitVec.setWidth_eq] at read
  exact read.trans (congrArg some (bytes ⟨i,hi'⟩))

theorem base (hb : Booted pin w e b) : WordAt b.cpu.external 0x20d010 0x1a00000 :=
  word hb (by decide) (by decide) (by decide +kernel)

omit [Kernel.Proofs.NetworkConfig] in
theorem file_slots : ∀ i : Fin 16, ∀ j : Fin 8,
    pinnedByte (0xe120 + 8*i.val + j.val) = octet (c6iMetalLayout.slotPml4 i) j.val := by
  decide +kernel

theorem slot (hb : Booted pin w e b) (i : Fin 16) :
    WordAt b.cpu.external (0x20d120 + BitVec.ofNat 64 (8*i.val)) (c6iMetalLayout.slotPml4 i) := by
  have addr : (0x20d120 + BitVec.ofNat 64 (8*i.val)).toNat = 0x20d120 + 8*i.val :=
    addr_sum _ _ (by simp only [BitVec.reduceToNat]; omega)
  refine word hb (by omega) (by omega) ?_
  rw [addr,show 0x20d120 + 8*i.val - 0x1ff000 = 0xe120 + 8*i.val by omega]
  exact file_slots i

end Kernel.Proofs.Direct.PageBacking
