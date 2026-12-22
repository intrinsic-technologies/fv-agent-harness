import Kernel.Proofs.SysCallFcntlQuietRun
import Kernel.Proofs.ColdGuardSlotFcntlTrailPlan
import Kernel.Proofs.SlotModelHistoryPid
import Kernel.Proofs.SlotModelDispatchAll
import Kernel.Proofs.SlotModelDispatch
import Kernel.Proofs.SysCallFcntlDispatch
import Kernel.Proofs.ColdGuardSlotFcntlPlan
import Kernel.Proofs.KeyHandoffInteriorScheduler
import Kernel.Proofs.NicBarEventTrace
import Kernel.Proofs.NicExecCommandLayout
import Kernel.Proofs.RunServiceFresh
import Kernel.Proofs.SlotModelOrigin

namespace Kernel.Proofs.Direct.SlotModel.SysTransition.History
slot_history Safe.routeFcntl
slot_history Safe.tail2083e2
end Kernel.Proofs.Direct.SlotModel.SysTransition.History

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl.Quiet
open X86 X86.Helpers X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Layout Kernel.Spec.World Kernel.Spec.Statement Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions Kernel.Proofs.KernelObjects.FdPipe
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert Avoids)
open Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl.History (ProtectedByte)
open Kernel.Proofs.Direct.FsRun (RuntimeTables Records)
open Kernel.Proofs.Direct.SlotModel.SysTransition (Fresh Origin AtDispatchEntry)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

quiet_trace handler from FsRun.Fcntl.handler
quiet_trace fresh from FsRun.Fcntl.fresh

theorem sites {P : Addr → Prop} {S T : Addr → Form → Prop} (f : ∀ pc op, S pc op → T pc op)
    {n : Nat} {x : View} {Q : View → Prop} (h : AvoidCert P S n x Q) : AvoidCert P T n x Q := by
  induction h with
  | done h => exact .done h
  | issue site ip g safe _ ih => exact .issue (f _ _ site) ip g safe ih

variable {w : InitialWorld} {i : Fin 16} {u x y : View} {ret : Addr}

end Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl.Quiet
