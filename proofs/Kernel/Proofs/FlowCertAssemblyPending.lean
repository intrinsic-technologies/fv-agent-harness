import Kernel.Proofs.NetRunPendingDenial
import Kernel.Proofs.FlowCertAssemblyPeerRestore
import Kernel.Proofs.ScheduleRunPeerFrame

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRun.Denial
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Assembly.Slice (PeerFrame)
open Kernel.Proofs.Direct.SlotModel.Schedule (successor PeerChanged)
open Kernel.Proofs.Direct.SlotModel.SysTransition (PidVisit PidFresh FastResult)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {j k l n : Nat} {i v : Fin 16} {ip entry sp ret addr : Addr}

theorem PendingKept.fast (hw : valid w) (out : FastResult w x i ret (view x) y) :
    PendingKept i x.cpu.external y.cpu.external :=
  .ofPeer fun _ ne => PeerFrame.fast hw out ne

end Kernel.Proofs.Direct.SlotModel.NetRun.Denial
