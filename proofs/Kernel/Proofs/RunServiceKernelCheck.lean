import Kernel.Proofs.RunServiceSpan
import Kernel.Proofs.DmaRunKernelReady

namespace Kernel.Proofs.Direct.RunService
open X86.Machine Kernel.Spec Kernel.Proofs.Checked.Ena Kernel.Spec.Platform
open Kernel.Spec.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {e : PlatformEnv} {sig : SignalSchedule} {b x y : PlatformState}
  {k j h : Nat} {o : StepObs} {live : List RxCompletion} {K : Check}

theorem Active.kernelCheck (a : Active e sig b h live k x) (edge : Edge e sig k x y o)
    (safe : Preserves e sig k x y o) : DmaRun.KernelCheck e sig k x y o :=
  .of_targets a.admin a.tx safe.register fun bus => a.targets edge bus safe

theorem Active.kernelChecks (a : Active e sig b h live k x)
    (path : Span e sig K k x j y)
    (safe : ∀ {i u z obs}, K i u z obs → Preserves e sig i u z obs) :
    Span e sig (fun i u z obs => K i u z obs ∧ DmaRun.KernelCheck e sig i u z obs) k x j y := by
  have out := path.fold (fun l d => Active e sig b h live l d ∧
      Span e sig (fun i u z obs => K i u z obs ∧ DmaRun.KernelCheck e sig i u z obs) k x l d)
    ⟨a,.zero _ _⟩ (by
      rintro _ _ _ _ ⟨active,prior⟩ edge step
      exact ⟨(active.edge edge (safe step)).1,
        prior.snoc edge ⟨step,active.kernelCheck edge (safe step)⟩⟩)
  exact out.2

end Kernel.Proofs.Direct.RunService
