import Kernel.Proofs.ProcessLaunchCore
import Kernel.Proofs.ProcessLaunchFirstImages

namespace Kernel.Proofs.Direct.ProcessLaunch
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open RoleLoader
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {x y : PlatformState} {i u : Fin 16} {elf : ByteArray}
  {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState} {t : Nat}

theorem KeptImage.unchanged (h : KeptImage x.cpu.external i elf)
    (same : ProcessView.Unchanged i x y) : KeptImage y.cpu.external i elf := by
  apply h.frame
  intro p hp
  rcases hp with tables | data
  · exact same.tables p tables.bounds
  · refine same.bytes p ?_ (by simp)
    have sizes : ∀ j : Fin 16, 0x2000007 ≤ c6iMetalLayout.slotSize j := by decide
    have enough := sizes i
    change (c6iMetalLayout.slotBase i).toNat ≤ p.toNat ∧
      p.toNat < (c6iMetalLayout.slotBase i).toNat + c6iMetalLayout.slotSize i
    unfold ProgramData Window at data
    omega

variable [Kernel.Proofs.NetworkConfig]

theorem KeptImage.userWindow (h : KeptImage (traceWith e sig b t).cpu.external i elf)
    (boot : Booted pin w e b) (cov : CoveredPrefix e sig b t)
    (user : ProcessView.User (traceWith e sig b) t u) :
    ProcessView.InitialWindow (traceWith e sig b t).cpu.external i elf := by
  have layout : UserMap.LayoutWords (traceWith e sig b t).cpu.external := by
    rw [(ProcessBoundary.replay boot).state cov]
    exact (ProcessBoundary.visit boot cov user).2.resources.words.1
  exact window ⟨layout,h.tree,(ProcessBoundary.ready boot cov user).memory.slots i⟩ h.pages

theorem coreLaunch (images : FirstImages) (visits : FreshVisits) : CoreLaunch := by
  intro w e sig b k n boot first cov
  have h : KeptImage (traceWith e sig b k).cpu.external 2 w.elfController :=
    images boot first .core
  refine ⟨h.userWindow boot first.covered (firstUser boot first),h.loaded,?_⟩
  intro t le visit
  obtain ⟨fresh,same⟩ := initial visits boot first cov 2 (by decide) t le visit
  have kept := h.unchanged same
  exact ⟨fresh,same,kept.userWindow boot (cov.mono le) visit.1,kept.loaded⟩

end Kernel.Proofs.Direct.ProcessLaunch
