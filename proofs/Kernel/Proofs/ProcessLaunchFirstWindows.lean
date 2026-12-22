import Kernel.Proofs.ProcessLaunchFirstImages
import Kernel.Proofs.ProcessLaunchInitial
import Kernel.Proofs.AssemblySliceLayoutFirst

namespace Kernel.Proofs.Direct.ProcessLaunch
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Guarantees
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

theorem keptAtSlot {w : InitialWorld} {m : Ram} (all : Images w m)
    (i : ProcessView.Slot) (small : i.val < 3) : KeptImage m i (ProcessView.image w i) := by
  obtain ⟨r,hr⟩ : ∃ r : RoleLoader.Role, r.slot = i := by
    have cases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
    rcases cases with h | h | h
    · exact ⟨.service,Fin.ext h.symm⟩
    · exact ⟨.tools,Fin.ext h.symm⟩
    · exact ⟨.core,Fin.ext h.symm⟩
  rw [← hr,image_role]
  exact all r

variable [Kernel.Proofs.NetworkConfig]

theorem windowsOfImages (images : FirstImages) : FirstWindows := by
  intro w e sig b k boot first i small
  have kept := keptAtSlot (images boot first) i small
  obtain ⟨checked,state,same⟩ := chosen boot first
  rw [same k (Nat.le_refl k)] at kept ⊢
  exact window ⟨(BootLayout.firstWords boot checked).1,kept.tree,state.1.cpu.ready.memory.slots i⟩
    kept.pages

theorem loadedOfImages (images : FirstImages) : FirstLoaded := by
  intro w e sig b k boot first i small
  exact (keptAtSlot (images boot first) i small).loaded

end Kernel.Proofs.Direct.ProcessLaunch
