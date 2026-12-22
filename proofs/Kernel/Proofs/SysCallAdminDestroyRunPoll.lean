import Kernel.Proofs.SysCallAdminDestroyRun
import Kernel.Proofs.DmaRunDestroyPoll

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRun.Admin.X.Low
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Checked.Ena
open Kernel.Proofs.Direct.NetRun.DenialVisit (Widen)
open Kernel.Proofs.Direct.NicAdmin.Submit (Start Tail patch_frame)
open Kernel.Proofs.Direct.NanoTime (mhz)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 6400000

def AdminSplitSq (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (bb : PlatformState)
    (c : DestroyCommand) (r : Nat) (live : List RxCompletion) (h k : Nat) (b0 : PlatformState)
    (fin : Nat) (d : PlatformState) : Prop :=
  AdminSplit w e sig bb c r live h k b0 fin d ∧
    ((view d).regs[0].setWidth 32 ≠ 0 → d.nic.dev.adminHead = c.index + 1 ∧
      d.nic.dev.ctrl.failed = false ∧ d.nic.dev.ctrl.adminTail = none)

end Kernel.Proofs.Direct.SlotModel.NetRun.Admin.X.Low
