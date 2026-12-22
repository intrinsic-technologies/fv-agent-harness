import Harness.Proofs.ProcessWorkOpenSpec
import Kernel.Proofs.ProcessFilesSelect

set_option autoImplicit false

namespace Harness.Proofs.ProcessWorkspace
open JobChannel.HTTPS.Agent Harness.Spec.Runtime
open Kernel.Spec.Platform Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open Kernel.Proofs.Direct.ProcessFiles (FreeTwo)

def OpenVacancy (r : KernelRun) (k n : Nat) : Prop :=
  ∀ j, k ≤ j → j < k+n → Call large r.state 1 j → (r.state j).cpu.GPR[0] = 4 →
    FreeTwo (r.state j).cpu.external 1

def OpenFrame (r : KernelRun) (stop : Nat) : Prop :=
  ∀ j t, t ≤ stop → Call large r.state 1 j → (r.state j).cpu.GPR[0] = 4 →
    Files.Applied r.state j t → ∀ d : Fin 32, (r.state t).cpu.GPR[0].toNat ≠ d.val →
      ramReadU16 (r.state t).cpu.external (Transport.fdAddr link 1 d) =
      ramReadU16 (r.state j).cpu.external (Transport.fdAddr link 1 d)

end Harness.Proofs.ProcessWorkspace
