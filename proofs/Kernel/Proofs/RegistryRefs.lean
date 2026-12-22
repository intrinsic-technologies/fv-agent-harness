import Kernel.Proofs.Registry

namespace Kernel.Proofs.Registry

open X86.Machine X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Direct FieldRegions SymbolRegions
set_option autoImplicit false

variable {m n : Ram}

theorem fd_fields (h : AgreeOn fdInvSupport m n) : AgreeOn fdInvFieldSupport m n := by
  apply h.of_within
  intro r hr
  rcases List.mem_append.mp hr with inside | file
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp inside
    exact ⟨procsRegion, List.mem_cons_self, procFds_within_procs i⟩
  · exact ⟨r, List.mem_cons_of_mem _ file, Nat.le_refl _, Nat.le_refl _⟩

theorem read16_eq {a : Nat}
    (h : ∀ j < 2, peek m (BitVec.ofNat 64 (a+j)) = peek n (BitVec.ofNat 64 (a+j))) :
    ramReadU16 m (BitVec.ofNat 64 a) = ramReadU16 n (BitVec.ofNat 64 a) := by
  have e0 : ramReadByte m (BitVec.ofNat 64 a) = ramReadByte n (BitVec.ofNat 64 a) :=
    congrArg (fun b : Option UInt8 => b.getD 0) (h 0 (by decide))
  have e1 : ramReadByte m (BitVec.ofNat 64 a + 1) = ramReadByte n (BitVec.ofNat 64 a + 1) := by
    have e := h 1 (by decide)
    rw [BitVec.ofNat_add] at e
    exact congrArg (fun b : Option UInt8 => b.getD 0) e
  unfold ramReadU16
  rw [e0, e1]

theorem fd_reads (h : AgreeOn fdInvFieldSupport m n) (i : Fin 16) (k : Fin 32) :
    ramReadU16 m (Transport.fdAddr KernelLinkMap.pinned i k) =
    ramReadU16 n (Transport.fdAddr KernelLinkMap.pinned i k) := by
  have hi : procFdsRegion i ∈ procFdsSupport :=
    List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
  have small : AgreeOn [procFdEntryRegion i k] m n := by
    apply h.of_within
    intro r hr
    rw [List.mem_singleton.mp hr]
    exact ⟨_, List.mem_append_left _ hi, procFdEntry_within_procFds i k⟩
  rw [fd_address]
  apply read16_eq
  intro j hj
  exact small _ List.mem_cons_self j (show j < 4 by omega)

theorem ofile_reads (h : AgreeOn fdInvFieldSupport m n) (j : Fin 128) :
    ramReadU32 m (Transport.openFileAddr KernelLinkMap.pinned j.val) =
    ramReadU32 n (Transport.openFileAddr KernelLinkMap.pinned j.val) := by
  have small : AgreeOn [ofileSlotRegion j] m n := by
    apply h.of_within
    intro r hr
    rw [List.mem_singleton.mp hr]
    exact ⟨ofilesRegion, List.mem_append_right _ List.mem_cons_self, ofileSlot_within_ofiles j⟩
  rw [ofile_address]
  apply read32_eq
  intro k hk
  exact small _ List.mem_cons_self k (show k < 24 by omega)

end Kernel.Proofs.Registry
