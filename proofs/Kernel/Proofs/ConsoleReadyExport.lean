import Kernel.Proofs.ConfiguredImage
import Kernel.Proofs.GuaranteesFromCoverage
import Kernel.Proofs.UserCopyCoverage
import Kernel.Proofs.ConsoleReady
import Kernel.Proofs.Guarantees.CoveredRun.Witness

namespace Kernel.Proofs.Guarantees
open Kernel.Spec.Guarantees
set_option autoImplicit false

theorem everyDestinationAll : ∀ d, ExecutionProperties d := by
  intro d
  letI : NetworkConfig := ⟨d⟩
  exact ⟨guaranteesOfCoverage Direct.CopyGuard.coverage,
    (fun {w e sig b₀ k} hb uart user =>
      Direct.Console.readyWrites (w := w) (e := e) (sig := sig) (b₀ := b₀) (k := k) hb uart user),
    Kernel.Proofs.CoveredRun.reachesUser⟩

theorem reachesUser_everyDestination : ∀ d, ReachesUser (configured d) :=
  fun d => (everyDestinationAll d).2.2

theorem readyWrites_everyDestination : ∀ d, ReadyWrites d :=
  fun d => (everyDestinationAll d).2.1

theorem readyWrites_pinned
    {w : Kernel.Spec.World.InitialWorld} {e : Kernel.Spec.Platform.PlatformEnv}
    {sig : Kernel.Spec.Execution.SignalSchedule} {b₀ : Kernel.Spec.Platform.PlatformState}
    {k : Nat}
    (hb : Booted Kernel.Spec.PinnedKernel.pinnedKernel w e b₀)
    (uart : ∀ t, e.uartStatus t = 0x60)
    (user : (Kernel.Spec.Execution.traceWith e sig b₀ k).cpu.CPL = 3) :
    prefixEvents
      (fun j => (Kernel.Spec.Execution.obsWith e sig b₀ j).uartWrites) k ≠ [] := by
  rw [← Configured.pinned] at hb
  exact readyWrites_everyDestination Definitions.testDestination hb uart user

end Kernel.Proofs.Guarantees
