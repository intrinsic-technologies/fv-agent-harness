import Kernel.Proofs.UserFaultLeafReturnPlans
import Kernel.Proofs.RunGuardPhysicalReclaimEndpoint

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open SlotModel.Schedule (InstallBytes)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x f a y : PlatformState} {k l : Nat} {v : Fin 16} {fs : Addr}

theorem ReapStable.install {p : Addr} (hp : ReapStable p) : InstallBytes p := by
  refine ⟨⟨hp.input,?_,?_⟩,?_⟩
  all_goals rcases hp with h | ⟨v,h⟩ | ⟨v,h⟩ <;>
    simp only [SlotModel.ProcessRun.fdBytes, Window] at h ⊢ <;> omega

variable [Kernel.Proofs.NetworkConfig]

theorem _root_.Kernel.Proofs.Direct.SlotModel.FaultDispatch.FaultLoaded.reapMemory (h : SlotModel.FaultDispatch.FaultLoaded w e v fs x f) :
    ReapMemory x.cpu.external f.cpu.external :=
  .ofFrame (h.frame.mono fun _ hp => hp.install)

theorem _root_.Kernel.Proofs.Direct.SlotModel.FaultDispatch.FaultLoaded.endpoint (h : SlotModel.FaultDispatch.FaultLoaded w e v fs x f)
    (hb : Booted pin w e b) (actual : traceWith e sig b k = x)
    (path : Span e sig (RunService.GuardedCpu w e sig) k x l f) : ParkEndpoint x f :=
  h.reapMemory.endpoint hb actual path

end Kernel.Proofs.Direct.RunGuardCold
