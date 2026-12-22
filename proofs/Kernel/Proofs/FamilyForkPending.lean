import Kernel.Proofs.FamilyExecCut
import Kernel.Proofs.FamilyForkStrong
import Kernel.Proofs.NetRunPendingDenial

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun
open SlotModel.SysTransition (IssuedCall PidStep AtDispatchEntry OutsideS OutsideFork)
open SlotModel.ProcessRun.ExecPre (ExecPreCut)
open SlotModel.NetRun.Denial (PendingKept)
open Assembly.Slice (CheckedTick UserResources StrongCosted)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b x d y : PlatformState}
  {k n h l : Nat} {i : Fin 16} {ip : Addr}

theorem exhaustedPending (fa : ForkWithTrapWords w e sig b k i h x) (ex : Exhausted w e i x d) :
    PendingKept i (traceWith e sig b k).cpu.external d.cpu.external := by
  have fr := exhaustedFrame fa ex
  exact PendingKept.ofPeer fun v ne =>
    ⟨OutsideFork.held fr ne,OutsideFork.fx fr v,fun off word => OutsideFork.controlWord fr v off word⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
