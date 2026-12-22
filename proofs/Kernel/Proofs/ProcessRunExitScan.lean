import Kernel.Proofs.ProcessRunExitTicks
import Kernel.Proofs.RunGuardAnswerOrphanReturn
import Kernel.Proofs.RunGuardRecurringRejectCode

namespace Kernel.Proofs.Direct.SlotModel.ProcessExit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Assembly.Slice (CheckedTick)
open SlotModel.FaultDispatch (ExitStack CleanupStep)
open SlotModel.ProcessRun (OrphanEntry exitStatus ExitRestored)
open SlotModel.FaultDispatch.OrphanScan
open Kernel.Proofs.Direct.SysTransition (kernelCode)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 340000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b d z u : PlatformState} {j l n t : Nat} {i : Fin 16} {ip : Addr}

theorem exitStackBase : ExitStack 0x123fee0 := ⟨by decide,by decide⟩

variable [Kernel.Proofs.NetworkConfig]

theorem orphanKernel (h : AtExit w e sig b j n i ip l d)
    (path : Span e sig (CleanupStep w e sig) l d t z)
    (out : OrphanEntry w e i 0x123fee0 0x201d6f d z) : KernelState z :=
  ⟨path.fold (fun _ a => kernelCode a.cpu.CS) h.selected.kernel.cs
      (fun _ _ _ _ prev _ step => RunGuardCold.rejectCleanupCode step prev),
    out.caches.ss h.selected.kernel.ss,out.data.segments h.selected.kernel.data⟩

end Kernel.Proofs.Direct.SlotModel.ProcessExit
