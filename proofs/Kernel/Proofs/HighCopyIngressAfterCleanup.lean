import Kernel.Proofs.HighCopyIngressAfterReload

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunIngress
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x c : PlatformState} {k : Nat} {o : StepObs}

theorem ReloadSource.ofWrite (wr : UserMap.ReloadWrite w e sig k x c o) :
    ReloadSource w e sig k x c o := by
  obtain ⟨ready,s,arg,root⟩ := wr.source
  exact ⟨s,ready,wr.clear,wr.pc,arg,root⟩

theorem PairedAll.ofCleanup (h : SlotModel.FaultDispatch.CleanupStep w e sig k x c o) :
    PairedAll w e sig b k x c o :=
  PairedAll.cleanup h ReloadSource.ofWrite

end Kernel.Proofs.Direct.RunIngress
