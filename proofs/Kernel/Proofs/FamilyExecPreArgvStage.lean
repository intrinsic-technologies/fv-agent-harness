import Kernel.Proofs.FamilyExecPreBoot
import Kernel.Proofs.AssemblyExecStable
import Kernel.Proofs.FamilyExecPreStrPlan
import Kernel.Proofs.FamilyPathsResolveRxCheck

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.HighCert
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.SysTransition (WithRx)
open Kernel.Proofs.Direct.SlotModel.StackCopy (PhysKeep)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def ExecTick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k a b o => SysTransition.History.Step w e sig k a b o ∨
    WithRx (NanoTime.Sys.WithControl (KernelCode.Checked (fun _ => False)
      (fun a v => Workspace a ∨ (fun _ _ => False) a v) w e sig
      (TameCheck True PhysKeep w e sig))) k a b o ∨
    FsRun.Resolve.CopyTickX w e sig k a b o ∨ FsRun.Resolve.CallTickX w e sig k a b o

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}

end Kernel.Proofs.Direct.SlotModel.HighCert
