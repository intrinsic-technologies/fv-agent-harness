import Kernel.Proofs.EgressRunBootRing
import Kernel.Proofs.RunServiceCpuFrameDma

namespace Kernel.Proofs.Direct.EgressRun
open Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Execution
set_option autoImplicit false

variable {e : PlatformEnv} {sig : SignalSchedule} {k : Nat} {x : PlatformState}

theorem CqCpu.dma (cpu : RunService.CpuDma e sig k x) : CqCpu e sig k x := by
  obtain ⟨r,ret,fr⟩ := cpu
  exact ⟨r,ret,fr.mono fun _ hp => cq_dma hp⟩

end Kernel.Proofs.Direct.EgressRun
