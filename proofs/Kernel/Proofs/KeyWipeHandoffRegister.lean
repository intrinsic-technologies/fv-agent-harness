import Kernel.Proofs.KeyWipePairHistoryCore
import Kernel.Proofs.EgressRunRegisters

namespace Kernel.Proofs.Direct.KeyHandoff
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.Execution
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false

variable {e : PlatformEnv} {sig : SignalSchedule} {a c : PlatformState} {k : Nat} {o : StepObs}

theorem HandoffStep.register (h : HandoffStep e sig k a c o) :
    EgressRun.RegisterStep e sig k a c o := by
  obtain ⟨m,ret,fr⟩ := h.retired
  refine ⟨?_,m,ret,fr.mono fun _ hp => .inr (hp.bar _)⟩
  rw [h.quiet.2.2]
  intro _ hit
  contradiction

end Kernel.Proofs.Direct.KeyHandoff
