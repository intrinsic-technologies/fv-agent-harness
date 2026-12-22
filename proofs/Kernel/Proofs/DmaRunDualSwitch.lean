import Kernel.Proofs.RunServiceSwitch
import Kernel.Proofs.DmaRunDualPid
import Kernel.Proofs.FlowCertEventControl
import Kernel.Proofs.DmaRunFinish

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.DmaRun.Dual
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open RunService (DriverWord Managed Unused QuietCpu)
open SlotModel.Schedule (Parked)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {k j : Nat} {up : Bool} {i caller : Fin 16}
  {u : Option (Fin 16)} {ret : Addr} {pid : BitVec 32}

theorem change (a : Dual up e sig b k x) (hb : Booted pin w e b)
    (cov : CoveredPrefix e sig b k)
    (path : Span e sig (fun l z t r =>
      Schedule.SaveCheck w e sig i l z t r ∨ Schedule.StartCheck w e sig l z t r) k x j y)
    (fr : Frame DriverWord x.cpu.external y.cpu.external) : Dual up e sig b j y := by
  cases up
  · exact Unused.through a hb path fun s => (QuietCpu.change hb.2.1 s).empty
  · exact Managed.change a hb cov path fr

end Kernel.Proofs.Direct.DmaRun.Dual
