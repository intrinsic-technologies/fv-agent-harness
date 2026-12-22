import Kernel.Proofs.DwordCompareWriteHistory
import Kernel.Proofs.UserFaultCleanupService
import Kernel.Proofs.RunServiceOrdinary

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.Schedule
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {k l : Nat} {x y : PlatformState}

theorem resourceCleanup (hw : valid w)
    (io : DwordCompare.Write.Resources x.cpu.external) (dma : FlowCert.DmaBacked x.cpu.external)
    (path : Span e sig (FaultDispatch.CleanupStep w e sig) k x l y) :
    DwordCompare.Write.Resources y.cpu.external ∧ FlowCert.DmaBacked y.cpu.external := by
  refine ⟨io.keep ((FaultDispatch.CleanupStep.stable path).mono ?_) ?_,
    FaultDispatch.CleanupStep.aperture path dma⟩
  · intro p hp
    refine ⟨Direct.Inputs.stable hw hp.records.input,?_⟩
    have := hp.bounds
    rintro (busy | ist)
    · have := busy.bounds
      omega
    unfold Trap.Ist at ist
    omega
  · intro p _ present
    exact path.fold (fun _ a => (peek a.cpu.external p).isSome) present
      fun _ _ _ _ old edge step => SlotModel.HighCert.replayPresent edge step.replays p old

theorem resourceKernel (hw : valid w)
    (io : DwordCompare.Write.Resources x.cpu.external) (dma : FlowCert.DmaBacked x.cpu.external)
    (path : Span e sig (KernelChecked w e sig) k x l y) :
    DwordCompare.Write.Resources y.cpu.external ∧ FlowCert.DmaBacked y.cpu.external := by
  exact ⟨io.span hw path,path.fold (fun _ a => FlowCert.DmaBacked a.cpu.external) dma
    (fun _ _ _ _ old edge step => RunService.replay_aperture edge step.replays old)⟩

end Kernel.Proofs.Direct.SlotModel.Schedule
