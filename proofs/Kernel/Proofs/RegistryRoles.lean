import Kernel.Proofs.RegistryTables
import Kernel.Proofs.ByteFrame

namespace Kernel.Proofs.Registry

open X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Direct FieldRegions SymbolRegions

set_option autoImplicit false

variable {m n : Ram} {W : List Prelude.MemoryRegion}

abbrev roleBytes (p : Addr) : Prop :=
  ∃ i : Fin 16, Window (0x20d210 + 912 * i.val + 688) 28 p

theorem role_below {p : Addr} (hp : roleBytes p) : p.toNat < 0x210b10 := by
  obtain ⟨i, hi⟩ := hp
  unfold Window at hi
  omega

theorem role_outside_fd (c : Fin 16) {p : Addr} (hp : roleBytes p) :
    p.toNat < 0x20d210 + 912 * c.val + 776 ∨
    0x20d210 + 912 * c.val + 904 ≤ p.toNat := by
  obtain ⟨i, hi⟩ := hp
  unfold Window at hi
  by_cases h : i.val ≤ c.val
  · left
    omega
  · right
    omega

theorem frame_of_agree {r : Prelude.MemoryRegion} (h : AgreeOn W m n) (hr : r ∈ W) :
    Frame (Window r.start r.size) m n := by
  intro p hp
  unfold Window at hp
  have eq := h r hr (p.toNat - r.start) (by omega)
  rw [Nat.add_sub_of_le hp.1, BitVec.ofNat_toNat, BitVec.setWidth_eq] at eq
  exact eq.symm

theorem roles_of_cores (h : AgreeOn procCoreSupport m n) : Frame roleBytes m n := by
  rintro p ⟨i, hp⟩
  have hi : procCoreRegion i ∈ procCoreSupport :=
    List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
  apply frame_of_agree h hi
  change Window (0x20d210 + 912 * i.val) 776 p
  unfold Window at hp ⊢
  omega

theorem roles_of_tables (h : AgreeOn tables m n) : Frame roleBytes m n := by
  apply roles_of_cores
  refine AgreeOn.of_within ?_ procCoreSupport_within_procs
  apply h.of_subset
  intro r hr
  exact List.mem_append_left _ (List.mem_append_left _ hr)

end Kernel.Proofs.Registry
