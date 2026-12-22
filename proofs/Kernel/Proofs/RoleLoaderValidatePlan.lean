import Kernel.Proofs.RoleLoaderValidateRun
import Kernel.Proofs.RoleLoaderExecInodePhysMap
import Kernel.Proofs.FamilyVmMapLoggedPlan
import Kernel.Proofs.HighCertSelected

namespace Kernel.Proofs.Direct.SlotModel.HighCert
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
set_option autoImplicit false

theorem physKeep_off_elf {p : Addr} (h : physKeep p) :
    ¬ (0x629580 ≤ p.toNat ∧ p.toNat < 0x629940) := by
  rcases h with ((k|e)|f)|mac|flag
  · rcases k with role | files
    · have := Kernel.Proofs.Registry.role_below role
      omega
    · have := Kernel.Proofs.Registry.file_bounds files
      omega
  · rcases Kernel.Proofs.Registry.PC.MapJournal.extra_bounds (.inl e) with h|h|⟨i,h⟩|h|h|h
    all_goals (try have := i.isLt)
    all_goals omega
  · unfold Window at f
    omega
  · unfold Window at mac
    omega
  · unfold Window at flag
    omega

end Kernel.Proofs.Direct.SlotModel.HighCert
