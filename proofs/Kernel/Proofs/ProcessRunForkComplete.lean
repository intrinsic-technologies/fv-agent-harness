import Kernel.Proofs.ProcessRunRealChild

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.PageTable
open Kernel.Proofs.Direct.ProcessRun
open Direct.LoaderBoundary (PidBound)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {j k l n : Nat}
  {s : TraceStates} {b a d : PlatformState} {p c : Fin 16} {m : Ram} {o : StepObs}

theorem fork_dma (old : FlowCert.DmaBacked b.cpu.external)
    (path : Span e sig (KernelChecked w e sig) k b l d) : FlowCert.DmaBacked d.cpu.external :=
  path.fold (fun _ t => FlowCert.DmaBacked t.cpu.external) old
    fun _ _ _ _ back edge step => RunService.replay_aperture edge step.replays back

end Kernel.Proofs.Direct.SlotModel.ProcessRun
