import Kernel.Proofs.PrepMsrKillResult
import Kernel.Proofs.ProcessRunReleaseTicks

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.Kill
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun (lm entryAddr)
open Kernel.Proofs.Direct.SlotModel.ProcessRun (releaseTicks ownsFp)
open Kernel.Proofs.Direct.SlotModel.FaultDispatch (CleanupStep Resources afterOwner)
open Kernel.Proofs.Direct.SlotModel.Schedule (owner)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k j : Nat} {p i : Fin 16} {orig a b : PlatformState}

theorem InactiveExit.fp (out : InactiveExit w e sig k a p i j b) :
    owner b.cpu.external = afterOwner a.cpu.external i := by
  obtain ⟨_,_,_,rel,clean⟩ := out.splitAt
  refine clean.clean.fp.trans ?_
  unfold afterOwner ownsFp
  rw [rel.owner]

end Kernel.Proofs.Direct.SlotModel.Kill
