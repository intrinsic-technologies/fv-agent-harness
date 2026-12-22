import Kernel.Proofs.RunServiceOrdinary

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRun.TxComplete
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i j : Nat}
  {b c : PlatformState}

theorem readyAfter (h : HighCert.Ready w e b) (rc : SlotModel.Ready w e c) (keep : Kept b c)
    (steps : Span e sig (KernelChecked w e sig) i b j c) : HighCert.Ready w e c := by
  refine ⟨rc,?_,?_⟩
  · rw [keep.root]
    exact h.root.frame keep.tables
  · exact steps.fold (fun _ x => FlowCert.DmaBacked x.cpu.external) h.aperture
      (fun _ _ _ _ old edge step => RunService.replay_aperture edge step.replays old)

end Kernel.Proofs.Direct.SlotModel.NetRun.TxComplete
