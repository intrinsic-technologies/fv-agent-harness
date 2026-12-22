import Kernel.Proofs.ProcessRingsRelease
import Kernel.Proofs.RunGuardPhysicalScanPlan
import Kernel.Proofs.FsSyscallNoAllocUsed

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold.ScanLog
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open SlotModel.SysTransition (ReleaseRows)
open SlotModel.FsRecovery.Close (UsedAt)
set_option autoImplicit false

structure LiveTrapTick (P : Addr → Prop) (w : InitialWorld) (e : PlatformEnv)
    (sig : SignalSchedule) (k : Nat) (a c : PlatformState) (o : StepObs) : Prop
    extends TrapTick P w e sig k a c o where
  rows : ReleaseRows e sig k a c
  usedRows : ∀ p, UsedAt a.cpu.external p → Frame (BootRow p) a.cpu.external c.cpu.external

end Kernel.Proofs.Direct.RunGuardCold.ScanLog
