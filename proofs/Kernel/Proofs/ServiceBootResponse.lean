import Kernel.Proofs.ServiceBootConfig
import Kernel.Proofs.RunGuardJoin

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Execution
open RunIngress

set_option autoImplicit false
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {model a b : PlatformState} {l i : Nat}

theorem Response.bootSpan (out : Response w e sig model l a i b)
    (start : NicExec.Start w e a) : Span e sig (BootCheck e sig) l a i b := by
  obtain ⟨_,_,cpu,before,bar⟩ := out.boot.history
  have pre := BootCheck.cold cpu start.cold (fun g => g.1.tracked.quiet.2.2)
  exact pre.trans (NicBar.responseStores.bootSpan bar before.ready out.boot.read.ready
    before.pc before.setup.base out.boot.read.pc (by rw [before.cold.idle]))

end Kernel.Proofs.Direct.RunGuardCold
