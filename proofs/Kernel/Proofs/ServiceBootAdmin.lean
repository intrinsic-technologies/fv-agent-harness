import Kernel.Proofs.ServiceBootConfig
import Kernel.Proofs.NicExecAdmin

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicExec
open Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Execution
open RunIngress

set_option autoImplicit false
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c : PlatformState} {i j : Nat}

theorem AdminStart.bootSpan (out : AdminStart w e sig i b j c)
    (ready : NicBar.Ready w e b) (cold : DmaCold.Ready b)
    (base : b.cpu.GPR[14] = 0xa8000040) : Span e sig (BootCheck e sig) i b j c := by
  obtain ⟨_,_,_,_,hist⟩ := out.history
  have cleared := BootCheck.afterReset hist.zero cold (fun g => g.1.live.quiet.2.2)
  have bar := NicBar.adminStores.bootSpan hist.bar (clearedReady ready hist.zero hist.cleared)
    hist.programmed.ready hist.cleared.pc ((hist.cleared.regs 14 (by decide) (by decide)).trans base)
    hist.programmed.pc (by rw [hist.cleared.ready.dev]; rfl)
  have call := BootCheck.afterReset hist.call hist.configured (fun g => g.1.tracked.quiet.2.2)
  exact (cleared.trans bar).trans call

end Kernel.Proofs.Direct.NicExec
